(* rederiv.sml

   Implementation of the REDERIV signature.

   Representation. The `re` datatype has the usual constructors plus a `Pred`
   leaf for character classes (a predicate over chars). `Empty` is the empty
   language and `Eps` the empty string.

   Smart constructors. `alt`, `cat`, and `star` apply algebraic identities so
   that, e.g., `cat (Eps, r) = r`, `alt (Empty, r) = r`, `star (star r) =
   star r`, and `alt` keeps its arguments in a canonical (sorted, duplicate-free)
   order. These keep the set of reachable derivatives finite and small, which is
   what makes matching linear in the input length for a fixed pattern. *)

structure Rederiv :> REDERIV =
struct
  datatype re =
      Empty                       (* {} : matches nothing *)
    | Eps                         (* {""} : matches the empty string *)
    | Pred of string * (char -> bool)  (* a label naming the accepted set, and its test *)
    | Alt of re * re
    | Cat of re * re
    | Star of re

  exception Syntax of string

  (* A total order on re, used to canonicalise Alt. Predicates are ordered by
     their label, which depends only on the set of characters they accept, so
     two classes collapse exactly when they are the same set. *)
  fun tag Empty = 0 | tag Eps = 1 | tag (Pred _) = 2
    | tag (Alt _) = 3 | tag (Cat _) = 4 | tag (Star _) = 5

  fun cmp (a, b) =
      case (a, b) of
          (Empty, Empty) => EQUAL
        | (Eps, Eps) => EQUAL
        | (Pred (s1, _), Pred (s2, _)) => String.compare (s1, s2)
        | (Alt (a1, a2), Alt (b1, b2)) =>
            (case cmp (a1, b1) of EQUAL => cmp (a2, b2) | o_ => o_)
        | (Cat (a1, a2), Cat (b1, b2)) =>
            (case cmp (a1, b1) of EQUAL => cmp (a2, b2) | o_ => o_)
        | (Star a1, Star b1) => cmp (a1, b1)
        | _ => Int.compare (tag a, tag b)

  (* ---- smart constructors ---- *)

  val empty = Empty
  val eps = Eps
  val allChars = List.tabulate (Char.maxOrd + 1, Char.chr)

  (* The label of a set: its character if it has just one, otherwise a bitmap of
     8 characters to the byte, short because matching compares labels often. *)
  fun label [c] = String.str c
    | label cs =
        let
          val bits = Array.array ((Char.maxOrd + 8) div 8, 0w0 : Word8.word)
          fun set c =
              let val k = Char.ord c
                  val i = k div 8
              in Array.update (bits, i,
                   Word8.orb (Array.sub (bits, i),
                              Word8.<< (0w1, Word.fromInt (k mod 8))))
              end
          val () = List.app set cs
        in
          CharVector.tabulate (Array.length bits, fn i =>
            Char.chr (Word8.toInt (Array.sub (bits, i))))
        end

  fun charSet pred = Pred (label (List.filter pred allChars), pred)
  fun chr c = Pred (String.str c, fn x => x = c)
  val anychar = charSet (fn _ => true)

  (* alt: keep alternations as a flattened, sorted, duplicate-free right-leaning
     chain. This realises the ACI laws (associativity, commutativity,
     idempotence) of union, which is exactly what bounds the number of distinct
     derivatives (Brzozowski's finiteness result holds only modulo ACI). *)
  fun toAlts Empty = []
    | toAlts (Alt (a, b)) = toAlts a @ toAlts b
    | toAlts r = [r]

  fun insertSorted (x, []) = [x]
    | insertSorted (x, (y :: ys)) =
        (case cmp (x, y) of
             LESS => x :: y :: ys
           | EQUAL => y :: ys                 (* idempotence: drop duplicate *)
           | GREATER => y :: insertSorted (x, ys))

  fun alt (r, s) =
      let val parts = List.foldr insertSorted [] (toAlts r @ toAlts s)
      in case parts of
             [] => Empty
           | _ => foldr1Alt parts
      end
  and foldr1Alt [x] = x
    | foldr1Alt (x :: xs) = Alt (x, foldr1Alt xs)
    | foldr1Alt [] = Empty

  (* cat: identities  {}·r={},  r·{}={},  eps·r=r,  r·eps=r,  right-assoc *)
  fun cat (Empty, _) = Empty
    | cat (_, Empty) = Empty
    | cat (Eps, r) = r
    | cat (r, Eps) = r
    | cat (Cat (a, b), c) = cat (a, cat (b, c))   (* re-associate right *)
    | cat (r, s) = Cat (r, s)

  (* star: identities  empty-star = eps,  eps-star = eps,  (r-star)-star = r-star *)
  fun star Empty = Eps
    | star Eps = Eps
    | star (Star r) = Star r
    | star r = Star r

  fun plus r = cat (r, star r)
  fun opt r = alt (Eps, r)

  (* Bounded-quantifier desugaring, built from the smart constructors so the
     usual normalisation still applies:
       repeatExactly r m  = r·r·...·r           (m copies; 0 -> eps)
       repeatBounded r m n = m copies of r, then (n-m) copies of (opt r)
       repeatAtLeast r m   = m copies of r, then star r                     *)
  fun repeatExactly (_, 0) = Eps
    | repeatExactly (r, m) = cat (r, repeatExactly (r, m - 1))

  fun repeatBounded (r, m, n) =
      (* n >= m guaranteed by caller *)
      let fun opts 0 = Eps
            | opts k = cat (opt r, opts (k - 1))
      in cat (repeatExactly (r, m), opts (n - m)) end

  fun repeatAtLeast (r, m) = cat (repeatExactly (r, m), star r)

  (* Largest count accepted in a quantifier; each count becomes that many
     nodes, so it has to be bounded. *)
  val maxCount = 1000000

  (* ---- nullable & derivative ---- *)

  fun nullable Empty = false
    | nullable Eps = true
    | nullable (Pred _) = false
    | nullable (Alt (a, b)) = nullable a orelse nullable b
    | nullable (Cat (a, b)) = nullable a andalso nullable b
    | nullable (Star _) = true

  fun derivative (c, r) =
      case r of
          Empty => Empty
        | Eps => Empty
        | Pred (_, p) => if p c then Eps else Empty
        | Alt (a, b) => alt (derivative (c, a), derivative (c, b))
        | Cat (a, b) =>
            let val da = cat (derivative (c, a), b)
            in if nullable a then alt (da, derivative (c, b)) else da end
        | Star a => cat (derivative (c, a), Star a)

  fun matches r s =
      let val n = String.size s
          fun loop (i, cur) =
              if i >= n then nullable cur
              else if cmp (cur, Empty) = EQUAL then false   (* stuck: prune early *)
              else loop (i + 1, derivative (String.sub (s, i), cur))
      in loop (0, r) end

  (* ---- surface-syntax compiler ----

     Recursive descent over a char list with a position index.
       regex   := alt
       alt     := cat ('|' cat)*
       cat     := rep+
       rep     := atom ('*' | '+' | '?')*
       atom    := '(' regex ')' | '[' class ']' | '.' | '\\' c | literal *)

  fun compile input =
      let
        val s = input
        val n = String.size s

        fun peek i = if i < n then SOME (String.sub (s, i)) else NONE

        fun parseRegex i = parseAlt i

        and parseAlt i =
            let val (left, i1) = parseCat i
                fun more (acc, j) =
                    case peek j of
                        SOME #"|" => let val (r, k) = parseCat (j + 1)
                                     in more (alt (acc, r), k) end
                      | _ => (acc, j)
            in more (left, i1) end

        and parseCat i =
            let fun more (acc, j) =
                    case peek j of
                        NONE => (acc, j)
                      | SOME #"|" => (acc, j)
                      | SOME #")" => (acc, j)
                      | SOME _ => let val (r, k) = parseRep j
                                  in more (cat (acc, r), k) end
            in case peek i of
                   NONE => (Eps, i)
                 | SOME #"|" => (Eps, i)
                 | SOME #")" => (Eps, i)
                 | SOME _ => let val (r, k) = parseRep i in more (r, k) end
            end

        and parseRep i =
            let val (atom, i1) = parseAtom i
                fun more (acc, j) =
                    case peek j of
                        SOME #"*" => more (star acc, j + 1)
                      | SOME #"+" => more (plus acc, j + 1)
                      | SOME #"?" => more (opt acc, j + 1)
                      | SOME #"{" =>
                          (case parseBrace (j + 1) of
                               SOME (lo, hiOpt, k) =>
                                 let val r =
                                       case hiOpt of
                                           NONE         => repeatAtLeast (acc, lo)
                                         | SOME NONE     => repeatExactly (acc, lo)
                                         | SOME (SOME hi) =>
                                             if hi < lo
                                             then raise Syntax
                                                    "quantifier range {m,n} has m > n"
                                             else repeatBounded (acc, lo, hi)
                                 in more (r, k) end
                             (* not a well-formed quantifier: '{' is literal *)
                             | NONE => (acc, j))
                      | _ => (acc, j)
            in more (atom, i1) end

        (* Try to parse the body of a quantifier just after a '{'. Returns
             SOME (m, NONE,       k)   for "{m,}"   (>= m)
             SOME (m, SOME NONE,  k)   for "{m}"    (exactly m)
             SOME (m, SOME (SOME n), k) for "{m,n}" (between m and n)
           where k is the index just past the closing '}'. Returns NONE when
           the text is not a well-formed quantifier, so the caller can treat
           the '{' as a literal character. Counts stop growing just above
           maxCount, so they cannot overflow; a quantifier with one that large
           raises Syntax. *)
        and parseBrace i =
            let
              fun digits (j, acc, seen) =
                  case peek j of
                      SOME c =>
                        if Char.isDigit c
                        then digits (j + 1,
                                     Int.min (maxCount + 1,
                                              acc * 10 + (Char.ord c - Char.ord #"0")),
                                     true)
                        else (j, acc, seen)
                    | NONE => (j, acc, seen)
              fun bounded k =
                  if k > maxCount then raise Syntax "quantifier count too large"
                  else k
              val (j1, lo, sawLo) = digits (i, 0, false)
            in
              if not sawLo then NONE        (* "{," "{}" "{x" ... -> literal *)
              else case peek j1 of
                       SOME #"}" => SOME (bounded lo, SOME NONE, j1 + 1)   (* {m} *)
                     | SOME #"," =>
                         (case peek (j1 + 1) of
                              SOME #"}" => SOME (bounded lo, NONE, j1 + 2)  (* {m,} *)
                            | _ =>
                                let val (j2, hi, sawHi) = digits (j1 + 1, 0, false)
                                in if sawHi
                                   then (case peek j2 of
                                             SOME #"}" =>
                                               SOME (bounded lo, SOME (SOME (bounded hi)),
                                                     j2 + 1)  (* {m,n} *)
                                           | _ => NONE)
                                   else NONE
                                end)
                     | _ => NONE
            end

        and parseAtom i =
            case peek i of
                NONE => raise Syntax "unexpected end of pattern"
              | SOME #"(" =>
                  let val (r, j) = parseRegex (i + 1)
                  in case peek j of
                         SOME #")" => (r, j + 1)
                       | _ => raise Syntax "missing )"
                  end
              | SOME #"[" => parseClass (i + 1)
              | SOME #"." => (anychar, i + 1)
              | SOME #"\\" =>
                  (case peek (i + 1) of
                       SOME c => (chr c, i + 2)
                     | NONE => raise Syntax "trailing backslash")
              | SOME #")" => raise Syntax "unexpected )"
              | SOME #"*" => raise Syntax "nothing to repeat"
              | SOME #"+" => raise Syntax "nothing to repeat"
              | SOME #"?" => raise Syntax "nothing to repeat"
              | SOME #"|" => raise Syntax "empty alternative"
              | SOME c => (chr c, i + 1)

        and parseClass i =
            let
              val (neg, i0) = case peek i of SOME #"^" => (true, i + 1)
                                           | _ => (false, i)
              (* collect (lo, hi) ranges until ']' *)
              fun collect (ranges, j) =
                  case peek j of
                      NONE => raise Syntax "unterminated character class"
                    | SOME #"]" => (List.rev ranges, j + 1)
                    | SOME c =>
                        (* range a-b ? *)
                        (case (peek (j + 1), peek (j + 2)) of
                             (SOME #"-", SOME c2) =>
                               if c2 = #"]"
                               then collect ((c, c) :: ranges, j + 1)  (* literal '-' next loop *)
                               else collect ((c, c2) :: ranges, j + 3)
                           | _ => collect ((c, c) :: ranges, j + 1))
              val (ranges, j) = collect ([], i0)
              fun inClass ch = List.exists (fn (a, b) => a <= ch andalso ch <= b) ranges
              val pred = if neg then (fn ch => not (inClass ch)) else inClass
            in (charSet pred, j) end

        val (r, j) = parseRegex 0
      in
        if j = n then r
        else raise Syntax ("unexpected trailing input at " ^ Int.toString j)
      end

  fun matchStr pat = matches (compile pat)

  (* ---- in-string search (unanchored) ----

     For a fixed start index i, scan the suffix s[i..) feeding one char at a
     time through `derivative`, recording the largest length whose intermediate
     expression is `nullable` (that prefix matched). This is leftmost-longest:
     we report the longest match starting at i. `find` returns the first i that
     yields any match. *)

  (* Longest match length starting at i, or NONE if nothing matches there. *)
  fun longestFrom (r, s, i) =
      let val n = String.size s
          fun loop (j, cur, best) =
              let val best' = if nullable cur then SOME (j - i) else best
              in if j >= n then best'
                 else if cmp (cur, Empty) = EQUAL then best'  (* stuck: stop *)
                 else loop (j + 1, derivative (String.sub (s, j), cur), best')
              end
      in loop (i, r, NONE) end

  fun find r s =
      let val n = String.size s
          fun scan i =
              if i > n then NONE
              else case longestFrom (r, s, i) of
                       SOME len => SOME {start = i, len = len}
                     | NONE => scan (i + 1)
      in scan 0 end

  fun findAll r s =
      let val n = String.size s
          fun scan (i, acc) =
              if i > n then List.rev acc
              else case longestFrom (r, s, i) of
                       SOME len =>
                         let val span = {start = i, len = len}
                             (* advance past match; zero-length: step by one *)
                             val next = if len = 0 then i + 1 else i + len
                         in scan (next, span :: acc) end
                     | NONE => scan (i + 1, acc)
      in scan (0, []) end

  (* ---- substitution ---- *)

  fun replaceAll r f s =
      let val matches' = findAll r s
          val n = String.size s
          (* stitch unmatched gaps and replaced matches together *)
          fun build (pos, [], acc) =
                String.concat (List.rev (String.extract (s, pos, NONE) :: acc))
            | build (pos, {start, len} :: rest, acc) =
                let val gap = String.substring (s, pos, start - pos)
                    val matched = String.substring (s, start, len)
                    val rep = f matched
                in build (start + len, rest, rep :: gap :: acc) end
      in build (0, matches', []) end

  fun replace r f s =
      case find r s of
          NONE => s
        | SOME {start, len} =>
            let val pre = String.substring (s, 0, start)
                val matched = String.substring (s, start, len)
                val post = String.extract (s, start + len, NONE)
            in pre ^ f matched ^ post end

  fun replaceStr r rep s = replaceAll r (fn _ => rep) s
end
