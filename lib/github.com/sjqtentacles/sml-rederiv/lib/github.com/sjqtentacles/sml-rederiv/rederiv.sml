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

local
structure Impl =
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

  (* ======================================================================
     Additions. Everything above this line is the original engine, unchanged;
     the functions below do not alter what it computes or costs.
     ====================================================================== *)

  fun isEmptyRe Empty = true
    | isEmptyRe _ = false

  (* ---- a small red-black map (Okasaki, "Red-black trees in a functional
     setting", JFP 9(4), 1999), used to remember states already seen ---- *)
  datatype ('k, 'v) rb = RbE | RbT of bool * ('k, 'v) rb * 'k * 'v * ('k, 'v) rb

  fun rbFind cmpK (t, k) =
      case t of
          RbE => NONE
        | RbT (_, l, k', v, r) =>
            (case cmpK (k, k') of
                 LESS => rbFind cmpK (l, k)
               | GREATER => rbFind cmpK (r, k)
               | EQUAL => SOME v)

  fun rbBalance (false, RbT (true, RbT (true, a, xk, xv, b), yk, yv, c), zk, zv, d) =
        RbT (true, RbT (false, a, xk, xv, b), yk, yv, RbT (false, c, zk, zv, d))
    | rbBalance (false, RbT (true, a, xk, xv, RbT (true, b, yk, yv, c)), zk, zv, d) =
        RbT (true, RbT (false, a, xk, xv, b), yk, yv, RbT (false, c, zk, zv, d))
    | rbBalance (false, a, xk, xv, RbT (true, RbT (true, b, yk, yv, c), zk, zv, d)) =
        RbT (true, RbT (false, a, xk, xv, b), yk, yv, RbT (false, c, zk, zv, d))
    | rbBalance (false, a, xk, xv, RbT (true, b, yk, yv, RbT (true, c, zk, zv, d))) =
        RbT (true, RbT (false, a, xk, xv, b), yk, yv, RbT (false, c, zk, zv, d))
    | rbBalance (col, l, k, v, r) = RbT (col, l, k, v, r)

  fun rbInsert cmpK (t, k, v) =
      let fun ins RbE = RbT (true, RbE, k, v, RbE)
            | ins (RbT (col, l, k', v', r)) =
                (case cmpK (k, k') of
                     LESS => rbBalance (col, ins l, k', v', r)
                   | GREATER => rbBalance (col, l, k', v', ins r)
                   | EQUAL => RbT (col, l, k, v, r))
      in case ins t of
             RbT (_, l, k', v', r) => RbT (false, l, k', v', r)
           | RbE => RbE
      end

  (* ---- character sets as 256-bit maps ----

     A class label is either one character (a one-member set) or a 32-byte
     bitmap, bit (k mod 8) of byte (k div 8) standing for character k; see
     `label` above. The functions below work on the bitmap form. *)
  val nBytes = (Char.maxOrd + 8) div 8

  fun bmTest (bm, c) =
      let val k = Char.ord c
      in Word8.andb (Byte.charToByte (String.sub (bm, k div 8)),
                     Word8.<< (0w1, Word.fromInt (k mod 8))) <> 0w0
      end

  fun bmOfPred (f : char -> bool) =
      CharVector.tabulate (nBytes, fn i =>
        let fun bits (b, acc) =
                if b > 7 then acc
                else bits (b + 1,
                           if f (Char.chr (i * 8 + b))
                           then Word8.orb (acc, Word8.<< (0w1, Word.fromInt b))
                           else acc)
        in Byte.byteToChar (bits (0, 0w0)) end)

  fun bmOfLabel l =
      if String.size l = 1
      then let val c = String.sub (l, 0) in bmOfPred (fn x => x = c) end
      else l

  fun bmMembers bm = List.filter (fn c => bmTest (bm, c)) allChars
  fun bmNot bm = bmOfPred (fn c => not (bmTest (bm, c)))

  (* The class for a set: `Empty` for no members, the `chr` form for one. *)
  fun fromBitmap bm =
      case bmMembers bm of
          [] => Empty
        | [c] => chr c
        | _ => Pred (bm, fn c => bmTest (bm, c))

  fun charRange (lo, hi) = fromBitmap (bmOfPred (fn c => lo <= c andalso c <= hi))

  fun charList s =
      let val mem = Array.array (Char.maxOrd + 1, false)
          val () = CharVector.app (fn c => Array.update (mem, Char.ord c, true)) s
      in fromBitmap (bmOfPred (fn c => Array.sub (mem, Char.ord c))) end

  fun notChars (Pred (l, _)) = SOME (fromBitmap (bmNot (bmOfLabel l)))
    | notChars Empty = SOME anychar
    | notChars _ = NONE

  fun classChars (Pred (l, _)) = SOME (String.implode (bmMembers (bmOfLabel l)))
    | classChars Empty = SOME ""
    | classChars _ = NONE

  (* Labels of the classes that can consume the next character. A worklist,
     not recursion, so a long concatenation costs no stack. *)
  fun headLabels r =
      let fun go ([], acc) = acc
            | go (x :: rest, acc) =
                (case x of
                     Empty => go (rest, acc)
                   | Eps => go (rest, acc)
                   | Pred (l, _) => go (rest, l :: acc)
                   | Alt (a, b) => go (a :: b :: rest, acc)
                   | Cat (a, b) =>
                       if nullable a then go (a :: b :: rest, acc)
                       else go (a :: rest, acc)
                   | Star a => go (a :: rest, acc))
      in go ([r], []) end

  fun uniqLabels ls =
      let fun go ([], _, acc) = acc
            | go (l :: rest, seen, acc) =
                (case rbFind String.compare (seen, l) of
                     SOME _ => go (rest, seen, acc)
                   | NONE => go (rest, rbInsert String.compare (seen, l, ()), l :: acc))
      in go (ls, RbE, []) end

  (* Partition the 256 characters so that two characters are in one class
     exactly when every listed set treats them alike (Owens et al., sect. 4.2).
     Returns the class number of each character and the class count; classes
     are numbered in order of their smallest member. *)
  fun partitionBy labels =
      let
        val ids = Array.array (Char.maxOrd + 1, 0)
        fun refine (l, count) =
            if count > Char.maxOrd then count
            else
              let val bm = bmOfLabel l
                  val remap = Array.array (2 * count, ~1)
                  fun loop (k, next) =
                      if k > Char.maxOrd then next
                      else
                        let val key = 2 * Array.sub (ids, k)
                                      + (if bmTest (bm, Char.chr k) then 1 else 0)
                            val cur = Array.sub (remap, key)
                        in if cur >= 0
                           then (Array.update (ids, k, cur); loop (k + 1, next))
                           else (Array.update (remap, key, next);
                                 Array.update (ids, k, next);
                                 loop (k + 1, next + 1))
                        end
              in loop (0, 0) end
      in (ids, List.foldl refine 1 labels) end

  (* Smallest member of each class, in class order. *)
  fun repsOf (ids, k) =
      let fun go (c, next, acc) =
              if next >= k orelse c > Char.maxOrd then List.rev acc
              else if Array.sub (ids, c) = next
              then go (c + 1, next + 1, Char.chr c :: acc)
              else go (c + 1, next, acc)
      in go (0, 0, []) end

  fun classes r =
      let val (ids, k) = partitionBy (uniqLabels (headLabels r))
      in List.tabulate (k, fn i =>
           fromBitmap (bmOfPred (fn c => Array.sub (ids, Char.ord c) = i)))
      end

  (* ---- n-ary builders: one sort instead of repeated insertion ---- *)

  (* Merge two sorted duplicate-free lists into one. *)
  fun mergeUniq cmpK (xs, ys) =
      let fun go ([], ys, acc) = List.revAppend (acc, ys)
            | go (xs, [], acc) = List.revAppend (acc, xs)
            | go (x :: xs', y :: ys', acc) =
                (case cmpK (x, y) of
                     LESS => go (xs', y :: ys', x :: acc)
                   | GREATER => go (x :: xs', ys', y :: acc)
                   | EQUAL => go (xs', y :: ys', acc))
      in go (xs, ys, []) end

  fun sortUniq cmpK xs =
      let fun pairs ([], acc) = acc
            | pairs ([a], acc) = a :: acc
            | pairs (a :: b :: rest, acc) = pairs (rest, mergeUniq cmpK (a, b) :: acc)
          fun loop [] = []
            | loop [a] = a
            | loop ls = loop (pairs (ls, []))
      in loop (List.map (fn x => [x]) xs) end

  (* Members of alternation chains, in order, leaving out `Empty`; a worklist,
     so a long chain costs no stack. *)
  fun altParts rs =
      let fun go ([], acc) = List.rev acc
            | go (Alt (a, b) :: rest, acc) = go (a :: b :: rest, acc)
            | go (Empty :: rest, acc) = go (rest, acc)
            | go (x :: rest, acc) = go (rest, x :: acc)
      in go (rs, []) end

  fun altList rs =
      case List.rev (sortUniq cmp (altParts rs)) of
          [] => Empty
        | last :: others => List.foldl (fn (x, acc) => Alt (x, acc)) last others

  (* Items of a concatenation chain, first to last. *)
  fun catItems r =
      let fun go (Cat (a, b), acc) = go (b, a :: acc)
            | go (x, acc) = List.rev (x :: acc)
      in go (r, []) end

  (* Concatenate a list given LAST item first. *)
  fun catRev items = List.foldl (fn (x, acc) => cat (x, acc)) Eps items

  (* ---- structure-directed transformations ---- *)
  fun reverse r =
      case r of
          Empty => r
        | Eps => r
        | Pred _ => r
        | Alt _ => altList (List.map reverse (altParts [r]))
        | Cat _ => catRev (List.map reverse (catItems r))
        | Star a => star (reverse a)

  fun foldCaseBm bm =
      let fun other c =      (* ASCII letters only, spelled out *)
              let val k = Char.ord c
              in if k >= 65 andalso k <= 90 then Char.chr (k + 32)
                 else if k >= 97 andalso k <= 122 then Char.chr (k - 32)
                 else c
              end
      in bmOfPred (fn c => bmTest (bm, c) orelse bmTest (bm, other c)) end

  fun caseFold r =
      case r of
          Empty => r
        | Eps => r
        | Pred (l, _) => fromBitmap (foldCaseBm (bmOfLabel l))
        | Alt _ => altList (List.map caseFold (altParts [r]))
        | Cat _ => catRev (List.rev (List.map caseFold (catItems r)))
        | Star a => star (caseFold a)

  fun nodeCount r =
      let fun go ([], n) = n
            | go (x :: rest, n) =
                (case x of
                     Alt (a, b) => go (a :: b :: rest, n + 1)
                   | Cat (a, b) => go (a :: b :: rest, n + 1)
                   | Star a => go (a :: rest, n + 1)
                   | _ => go (rest, n + 1))
      in go ([r], 0) end

  (* ======================================================================
     Expressions with intersection and complement.

     A separate type with its own derivative, so that the engine above keeps
     the representation and the cost it has without them. Three differences
     in the representation: alternations and intersections are lists (sorted,
     duplicate-free, at least two members); every inner node carries its size
     and whether it is nullable, and `lcmp` looks at the sizes first, which
     settles most comparisons of large expressions at once; and a class is
     only its label.

     Every function that can be slow takes `fuel`, a count of the steps it
     may still make, and raises `Limit` when that runs out. A step is one
     node or list member visited, so the count bounds both time and memory,
     and it is the same with every compiler. A negative count means no limit.
     ====================================================================== *)
  exception Limit

  fun tick (fuel, n) =
      if !fuel < 0 then ()
      else if !fuel < n then raise Limit
      else fuel := !fuel - n

  fun unlimited () = ref ~1
  fun fuelOf maxWork = ref (Int.max (maxWork, 0))

  type info = {size : int, null : bool}

  datatype lang =
      LEmpty
    | LEps
    | LPred of string
    | LAlt of info * lang list
    | LCat of info * lang * lang        (* right-leaning *)
    | LStar of info * lang
    | LAnd of info * lang list
    | LNot of info * lang

  fun lsize r =
      case r of
          LEmpty => 1
        | LEps => 1
        | LPred _ => 1
        | LAlt (i, _) => #size i
        | LCat (i, _, _) => #size i
        | LStar (i, _) => #size i
        | LAnd (i, _) => #size i
        | LNot (i, _) => #size i

  fun lnullable r =
      case r of
          LEmpty => false
        | LEps => true
        | LPred _ => false
        | LAlt (i, _) => #null i
        | LCat (i, _, _) => #null i
        | LStar _ => true
        | LAnd (i, _) => #null i
        | LNot (i, _) => #null i

  (* Sizes count a shared subexpression each time it occurs, so they can grow
     without bound; they stop here. *)
  val sizeCap = 268435456
  fun addSize (a, b) = Int.min (sizeCap, a + b)

  fun ltag r =
      case r of
          LEmpty => 0 | LEps => 1 | LPred _ => 2 | LAlt _ => 3
        | LCat _ => 4 | LStar _ => 5 | LAnd _ => 6 | LNot _ => 7

  (* A total order: by size, then by shape. EQUAL means identical. *)
  fun lcmp fuel (a, b) =
      (tick (fuel, 1);
       case Int.compare (lsize a, lsize b) of
           EQUAL =>
             (case (a, b) of
                  (LPred x, LPred y) => String.compare (x, y)
                | (LAlt (_, xs), LAlt (_, ys)) => lcmpList fuel (xs, ys)
                | (LAnd (_, xs), LAnd (_, ys)) => lcmpList fuel (xs, ys)
                | (LCat (_, a1, a2), LCat (_, b1, b2)) =>
                    (case lcmp fuel (a1, b1) of
                         EQUAL => lcmp fuel (a2, b2)
                       | other => other)
                | (LStar (_, x), LStar (_, y)) => lcmp fuel (x, y)
                | (LNot (_, x), LNot (_, y)) => lcmp fuel (x, y)
                | _ => Int.compare (ltag a, ltag b))
         | other => other)

  and lcmpList _ ([], []) = EQUAL
    | lcmpList _ ([], _) = LESS
    | lcmpList _ (_, []) = GREATER
    | lcmpList fuel (x :: xs, y :: ys) =
        (case lcmp fuel (x, y) of
             EQUAL => lcmpList fuel (xs, ys)
           | other => other)

  (* The label of the class of all characters, 32 bytes. Written out: a program
     that uses none of these additions then computes nothing for them. *)
  val fullLabel =
      "\255\255\255\255\255\255\255\255\255\255\255\255\255\255\255\255\
      \\255\255\255\255\255\255\255\255\255\255\255\255\255\255\255\255"
  val lall = LStar ({size = 2, null = true}, LPred fullLabel)   (* every string *)

  fun isAll (LStar (_, LPred l)) = l = fullLabel
    | isAll _ = false

  fun isEmptyLit LEmpty = true
    | isEmptyLit _ = false

  fun sumSizes xs = List.foldl (fn (x, n) => addSize (n, lsize x + 1)) ~1 xs

  (* Union of any expressions: flattened, sorted, without duplicates and
     without the empty language; everything as soon as one member is. *)
  fun lalts fuel rs =
      let
        fun flat ([], acc) = acc
          | flat (r :: rest, acc) =
              (tick (fuel, 1);
               case r of
                   LAlt (_, xs) => (tick (fuel, List.length xs);
                                    flat (rest, List.revAppend (xs, acc)))
                 | LEmpty => flat (rest, acc)
                 | _ => flat (rest, r :: acc))
        val parts = flat (rs, [])
      in
        if List.exists isAll parts then lall
        else case sortUniq (lcmp fuel) parts of
                 [] => LEmpty
               | [x] => x
               | xs => LAlt ({size = sumSizes xs, null = List.exists lnullable xs}, xs)
      end

  (* Intersection, likewise: everything is left out, the empty language wins. *)
  fun lands fuel rs =
      let
        fun flat ([], acc) = acc
          | flat (r :: rest, acc) =
              (tick (fuel, 1);
               case r of
                   LAnd (_, xs) => (tick (fuel, List.length xs);
                                    flat (rest, List.revAppend (xs, acc)))
                 | _ => if isAll r then flat (rest, acc) else flat (rest, r :: acc))
        val parts = flat (rs, [])
      in
        if List.exists isEmptyLit parts then LEmpty
        else case sortUniq (lcmp fuel) parts of
                 [] => lall
               | [x] => x
               | xs => LAnd ({size = sumSizes xs, null = List.all lnullable xs}, xs)
      end

  (* Items of a concatenation, last to first. *)
  fun lcatItemsRev r =
      let fun go (LCat (_, a, b), acc) = go (b, a :: acc)
            | go (x, acc) = x :: acc
      in go (r, []) end

  fun lcat fuel (a, b) =
      case (a, b) of
          (LEmpty, _) => LEmpty
        | (_, LEmpty) => LEmpty
        | (LEps, _) => b
        | (_, LEps) => a
        | _ =>
            let fun link (x, tail) =
                    (tick (fuel, 1);
                     LCat ({size = addSize (addSize (lsize x, lsize tail), 1),
                            null = lnullable x andalso lnullable tail}, x, tail))
            in case a of
                   LCat _ => List.foldl link b (lcatItemsRev a)
                 | _ => link (a, b)
            end

  fun lstar r =
      case r of
          LEmpty => LEps
        | LEps => LEps
        | LStar _ => r
        | _ => LStar ({size = addSize (lsize r, 1), null = true}, r)

  fun lcompl r =
      case r of
          LNot (_, x) => x
        | LEmpty => lall
        | _ => if isAll r then LEmpty
               else LNot ({size = addSize (lsize r, 1), null = not (lnullable r)}, r)

  fun lclass bm =
      case bmMembers bm of
          [] => LEmpty
        | [c] => LPred (String.str c)
        | _ => LPred bm

  fun labelHas (l, c) =
      if String.size l = 1 then String.sub (l, 0) = c else bmTest (l, c)

  fun lderiv fuel (c, r) =
      (tick (fuel, 1);
       case r of
           LEmpty => LEmpty
         | LEps => LEmpty
         | LPred l => if labelHas (l, c) then LEps else LEmpty
         | LAlt (_, xs) => lalts fuel (List.map (fn x => lderiv fuel (c, x)) xs)
         | LAnd (_, xs) => lands fuel (List.map (fn x => lderiv fuel (c, x)) xs)
         | LStar (_, a) => lcat fuel (lderiv fuel (c, a), r)
         | LNot (_, a) => lcompl (lderiv fuel (c, a))
         | LCat _ =>
             (* one term for each item that everything before it can skip *)
             let fun terms (LCat (_, a, b), acc) =
                       let val acc = lcat fuel (lderiv fuel (c, a), b) :: acc
                       in if lnullable a then terms (b, acc) else acc end
                   | terms (x, acc) = lderiv fuel (c, x) :: acc
             in lalts fuel (terms (r, [])) end)

  fun langOf fuel r =
      case r of
          Empty => (tick (fuel, 1); LEmpty)
        | Eps => (tick (fuel, 1); LEps)
        | Pred (l, _) => (tick (fuel, 1); LPred l)
        | Star a => (tick (fuel, 1); lstar (langOf fuel a))
        | Alt _ =>
            let val parts = altParts [r]
            in tick (fuel, List.length parts);
               lalts fuel (List.map (langOf fuel) parts)
            end
        | Cat _ =>
            let val items = catItems r
            in tick (fuel, List.length items);
               List.foldl (fn (x, acc) => lcat fuel (x, acc)) LEps
                          (List.revAppend (List.map (langOf fuel) items, []))
            end

  (* Rebuild with every class label passed through `onLabel`, and with
     concatenations turned round when `flip`. *)
  fun lrebuild {flip, onLabel} r =
      let
        val fuel = unlimited ()
        fun go r =
            case r of
                LEmpty => r
              | LEps => r
              | LPred l => onLabel l
              | LAlt (_, xs) => lalts fuel (List.map go xs)
              | LAnd (_, xs) => lands fuel (List.map go xs)
              | LStar (_, a) => lstar (go a)
              | LNot (_, a) => lcompl (go a)
              | LCat _ =>
                  let val lastFirst = List.map go (lcatItemsRev r)
                  in List.foldl (fn (x, acc) => lcat fuel (x, acc)) LEps
                                (if flip then List.rev lastFirst else lastFirst)
                  end
      in go r end

  fun lreverse r = lrebuild {flip = true, onLabel = LPred} r
  fun lcaseFold r =
      lrebuild {flip = false, onLabel = fn l => lclass (foldCaseBm (bmOfLabel l))} r

  (* ---- printing ---- *)
  val hexDigits = "0123456789abcdef"
  fun hexEsc c =
      let val k = Char.ord c
      in String.implode [#"\\", #"x", String.sub (hexDigits, k div 16),
                         String.sub (hexDigits, k mod 16)]
      end

  fun isPlain c = Char.ord c >= 32 andalso Char.ord c <= 126

  fun unprintable c =
      case c of
          #"\n" => "\\n"
        | #"\t" => "\\t"
        | #"\r" => "\\r"
        | _ => hexEsc c

  val metaChars = "\\.*+?|()[]{}&~^$"
  fun isMeta c = CharVector.exists (fn m => m = c) metaChars

  fun escape s =
      String.translate (fn c => if isMeta c then String.implode [#"\\", c]
                                else String.str c) s

  fun atomChar c =
      if isMeta c then String.implode [#"\\", c]
      else if isPlain c then String.str c
      else unprintable c

  fun classChar c =
      if c = #"\\" orelse c = #"]" orelse c = #"[" orelse c = #"^" orelse c = #"-"
      then String.implode [#"\\", c]
      else if isPlain c then String.str c
      else unprintable c

  (* Maximal runs of consecutive members, as (lo, hi) ordinals, ascending. *)
  fun runsOf bm =
      let fun go (k, cur, acc) =
              if k > Char.maxOrd
              then List.rev (case cur of NONE => acc | SOME r => r :: acc)
              else if bmTest (bm, Char.chr k)
              then (case cur of
                        NONE => go (k + 1, SOME (k, k), acc)
                      | SOME (lo, _) => go (k + 1, SOME (lo, k), acc))
              else (case cur of
                        NONE => go (k + 1, NONE, acc)
                      | SOME r => go (k + 1, NONE, r :: acc))
      in go (0, NONE, []) end

  val emptyClassText = "[^\\x00-\\xff]"

  fun classText bm =
      let
        fun run (lo, hi) =
            if lo = hi then classChar (Char.chr lo)
            else if hi = lo + 1 then classChar (Char.chr lo) ^ classChar (Char.chr hi)
            else classChar (Char.chr lo) ^ "-" ^ classChar (Char.chr hi)
        val pos = runsOf bm
      in
        case pos of
            [] => emptyClassText
          | [(0, 255)] => "."
          | [(lo, hi)] =>
              if lo = hi then atomChar (Char.chr lo)
              else "[" ^ run (lo, hi) ^ "]"
          | _ =>
              let val neg = runsOf (bmNot bm)
              in if List.length neg < List.length pos
                 then "[^" ^ String.concat (List.map run neg) ^ "]"
                 else "[" ^ String.concat (List.map run pos) ^ "]"
              end
      end

  (* Precedence: 0 alternation, 1 intersection, 2 concatenation, 3 complement,
     4 postfix operator, 5 atom. Output is accumulated in reverse. An
     alternation with an empty member (always its first, being smallest) is
     written with `?`. *)
  fun prec r =
      case r of
          LAlt (_, LEps :: _) => 4
        | LAlt _ => 0
        | LAnd _ => 1
        | LCat _ => 2
        | LNot _ => 3
        | LStar _ => 4
        | _ => 5

  fun emit (r, level, acc) =
      if prec r < level then ")" :: emitBody (r, "(" :: acc)
      else emitBody (r, acc)

  and emitBody (r, acc) =
      case r of
          LEmpty => emptyClassText :: acc
        | LEps => "()" :: acc
        | LPred l =>
            (if String.size l = 1 then atomChar (String.sub (l, 0))
             else classText l) :: acc
        | LAlt (_, [LEps, x]) => "?" :: emit (x, 4, acc)
        | LAlt (_, LEps :: xs) => ")?" :: emitSep ("|", 1, xs, "(" :: acc)
        | LAlt (_, xs) => emitSep ("|", 1, xs, acc)
        | LAnd (_, xs) => emitSep ("&", 2, xs, acc)
        | LCat _ => List.foldr (fn (x, acc) => emit (x, 3, acc)) acc (lcatItemsRev r)
        | LNot (_, a) => emit (a, 3, "~" :: acc)
        | LStar (_, a) => "*" :: emit (a, 4, acc)

  and emitSep (_, _, [], acc) = acc
    | emitSep (sep, level, x :: xs, acc) =
        List.foldl (fn (y, acc) => emit (y, level, sep :: acc))
                   (emit (x, level, acc)) xs

  fun ltoString r = String.concat (List.rev (emit (r, 0, [])))
  fun toString r = ltoString (langOf (unlimited ()) r)

  (* ---- exploring the derivative automaton ---- *)
  exception TooBig

  type auto = {n : int, k : int, classOf : int vector,
               trans : int vector, accept : bool vector}

  (* One character for each class of the partition induced by every set in the
     listed expressions, and the class of every character. *)
  fun alphabetOf fuel rs =
      let
        fun labels ([], acc) = acc
          | labels (x :: rest, acc) =
              (tick (fuel, 1);
               case x of
                   LEmpty => labels (rest, acc)
                 | LEps => labels (rest, acc)
                 | LPred l => labels (rest, l :: acc)
                 | LAlt (_, xs) => labels (List.revAppend (xs, rest), acc)
                 | LAnd (_, xs) => labels (List.revAppend (xs, rest), acc)
                 | LCat (_, a, b) => labels (a :: b :: rest, acc)
                 | LStar (_, a) => labels (a :: rest, acc)
                 | LNot (_, a) => labels (a :: rest, acc))
        val sets = uniqLabels (labels (rs, []))
        val () = tick (fuel, 64 * List.length sets)   (* a pass over 256 characters *)
        val (ids, k) = partitionBy sets
      in (ids, k, repsOf (ids, k)) end

  (* Breadth-first over derivatives, one per class of characters. State 0 is
     `r`. Below 0, `maxStates` and `maxDepth` mean no limit; a state first met at depth
     `maxDepth` is not expanded and its row holds ~1. Raises Limit past
     `maxStates` or when the fuel is gone. *)
  fun explore {maxStates, maxDepth, fuel} r : auto =
      let
        val (ids, k, reps) = alphabetOf fuel [r]
        val cmp = lcmp fuel
        fun add (m, cnt, back, x, d) =
            case rbFind cmp (m, x) of
                SOME i => (i, m, cnt, back)
              | NONE =>
                  if maxStates >= 0 andalso cnt >= maxStates then raise Limit
                  else (cnt, rbInsert cmp (m, x, cnt), cnt + 1, (x, d) :: back)
        fun loop (front, back, m, cnt, rows, accs) =
            case front of
                [] => (case back of
                           [] => (cnt, rows, accs)
                         | _ => loop (List.rev back, [], m, cnt, rows, accs))
              | (x, d) :: front' =>
                  if maxDepth >= 0 andalso d >= maxDepth
                  then loop (front', back, m, cnt, [] :: rows, lnullable x :: accs)
                  else
                    let fun each ([], m, cnt, back, row) = (m, cnt, back, row)
                          | each (c :: cs, m, cnt, back, row) =
                              let val (i, m, cnt, back) =
                                      add (m, cnt, back, lderiv fuel (c, x), d + 1)
                              in each (cs, m, cnt, back, i :: row) end
                        val (m, cnt, back, row) = each (reps, m, cnt, back, [])
                    in loop (front', back, m, cnt, row :: rows, lnullable x :: accs) end
        val (_, m0, cnt0, back0) = add (RbE, 0, [], r, 0)
        val (n, rows, accs) = loop ([], back0, m0, cnt0, [], [])
        (* the table below, which may have rows for states never expanded *)
        val () = List.app (fn _ => tick (fuel, k)) accs
        val trans = Array.array (n * k, ~1)
        (* rows: last state first, each row last class first *)
        fun fillRow (_, _, []) = ()
          | fillRow (q, c, t :: ts) =
              (Array.update (trans, q * k + c, t); fillRow (q, c - 1, ts))
        fun fill (_, []) = ()
          | fill (q, row :: rest) = (fillRow (q, k - 1, row); fill (q - 1, rest))
        val () = fill (n - 1, rows)
      in
        {n = n, k = k, classOf = Array.vector ids,
         trans = Array.vector trans, accept = Vector.fromList (List.rev accs)}
      end

  (* ---- language queries ---- *)
  datatype 'a outcome = Answer of 'a | LimitReached

  fun bounded {maxWork} f = Answer (f (fuelOf maxWork)) handle Limit => LimitReached

  (* Shortest accepted string, the least in character order among those. *)
  fun witnessF r fuel =
      let
        val (_, _, reps) = alphabetOf fuel [r]
        val cmp = lcmp fuel
        fun loop (front, back, seen) =
            case front of
                [] => (case back of
                           [] => NONE
                         | _ => loop (List.rev back, [], seen))
              | (x, path) :: front' =>
                  let fun each ([], back, seen) = loop (front', back, seen)
                        | each (c :: cs, back, seen) =
                            let val t = lderiv fuel (c, x)
                            in if isEmptyLit t then each (cs, back, seen)
                               else case rbFind cmp (seen, t) of
                                        SOME _ => each (cs, back, seen)
                                      | NONE =>
                                          if lnullable t
                                          then SOME (String.implode (List.rev (c :: path)))
                                          else each (cs, (t, c :: path) :: back,
                                                     rbInsert cmp (seen, t, ()))
                            end
                  in each (reps, back, seen) end
      in
        if lnullable r then SOME ""
        else loop ([(r, [])], [], rbInsert cmp (RbE, r, ()))
      end

  fun witness limit r = bounded limit (witnessF r)
  fun isEmptyLang limit r =
      bounded limit (fn fuel => not (Option.isSome (witnessF r fuel)))

  (* True when no pair of simultaneous derivatives of (a, b) is `bad`;
     pairs for which `prune` holds are not expanded. *)
  fun pairsOk {bad, prune} (a, b) fuel =
      let
        val (_, _, reps) = alphabetOf fuel [a, b]
        val cmp = lcmp fuel
        fun pairCmp ((a1, b1), (a2, b2)) =
            case cmp (a1, a2) of EQUAL => cmp (b1, b2) | other => other
        fun loop ([], _) = true
          | loop ((x, y) :: rest, seen) =
              if bad (lnullable x, lnullable y) then false
              else if prune cmp (x, y) then loop (rest, seen)
              else
                let fun each ([], rest, seen) = loop (rest, seen)
                      | each (c :: cs, rest, seen) =
                          let val p = (lderiv fuel (c, x), lderiv fuel (c, y))
                          in case rbFind pairCmp (seen, p) of
                                 SOME _ => each (cs, rest, seen)
                               | NONE => each (cs, p :: rest, rbInsert pairCmp (seen, p, ()))
                          end
                in each (reps, rest, seen) end
      in loop ([(a, b)], rbInsert pairCmp (RbE, (a, b), ())) end

  fun equiv limit pair =
      bounded limit
        (pairsOk {bad = fn (x, y) => x <> y,
                  prune = fn cmp => fn (x, y) => cmp (x, y) = EQUAL} pair)

  fun subset limit pair =
      bounded limit
        (pairsOk {bad = fn (x, y) => x andalso not y,
                  prune = fn cmp => fn (x, y) => isEmptyLit x orelse isAll y
                                                 orelse cmp (x, y) = EQUAL} pair)

  fun enumerateF r maxLen fuel =
      if maxLen < 0 then []
      else
        let
          val {n = ns, k, classOf, trans, accept} =
              explore {maxStates = ~1, maxDepth = maxLen, fuel = fuel} r
          (* can[j][q]: some string of length exactly j leads from q to
             acceptance. Once a row is all false every later row is too, so the
             table stops there however large maxLen is. *)
          fun step prev =
              (tick (fuel, ns * k);
               Array.tabulate (ns, fn q =>
                let fun any c =
                        c < k andalso
                        (let val t = Vector.sub (trans, q * k + c)
                         in (t >= 0 andalso Array.sub (prev, t)) orelse any (c + 1) end)
                in any 0 end))
          fun rows (j, prev, acc) =
              if j > maxLen then List.rev acc
              else let val cur = step prev
                   in if Array.exists (fn b => b) cur then rows (j + 1, cur, cur :: acc)
                      else List.rev acc
                   end
          val can0 = Array.tabulate (ns, fn q => Vector.sub (accept, q))
          val can = Array.fromList (can0 :: rows (1, can0, []))
          val top = Array.length can - 1
          fun gen (q, j, path, acc) =
              if j = 0
              then (tick (fuel, List.length path + 1); String.implode (List.rev path) :: acc)
              else
                let val () = tick (fuel, 64)      (* a pass over 256 characters *)
                    val canJ = Array.sub (can, j - 1)
                    fun chars (c, acc) =
                        if c > Char.maxOrd then acc
                        else
                          let val t = Vector.sub (trans, q * k + Vector.sub (classOf, c))
                          in chars (c + 1,
                                    if t >= 0 andalso Array.sub (canJ, t)
                                    then gen (t, j - 1, Char.chr c :: path, acc)
                                    else acc)
                          end
                in chars (0, acc) end
          fun lens (l, acc) =
              if l > top then List.rev acc
              else lens (l + 1, if Array.sub (Array.sub (can, l), 0)
                                then gen (0, l, [], acc) else acc)
        in lens (0, []) end

  fun enumerate limit r maxLen = bounded limit (enumerateF r maxLen)

  (* ---- whole-string matching on `lang` ---- *)
  fun lmatchesF r s fuel =
      let val n = String.size s
          fun loop (i, cur) =
              if i >= n then lnullable cur
              else if isEmptyLit cur then false
              else loop (i + 1, lderiv fuel (String.sub (s, i), cur))
      in loop (0, r) end

  fun lmatches r s = lmatchesF r s (unlimited ())
  fun lmatchesWithin limit r s = bounded limit (lmatchesF r s)

  (* ---- one-pass search ----

     Threads are (start, state) pairs in order of start. At each position the
     first thread whose state is nullable becomes the best match so far and
     every later thread is dropped (it starts further right); threads are
     then advanced by one derivative, dead ones dropped, and a thread whose
     state equals that of an earlier thread dropped too, since the earlier
     one will match whenever it does. Until a match is seen a new thread is
     started at every position. The engine is passed in, since `re` and `lang`
     both use this. *)
  fun findFromWith {cmp, nullable, derivative, isEmpty} r (s, i0) =
      let
        val n = String.size s
        fun accept (threads, j, best) =
            let fun go ([], _) = (threads, best)
                  | go ((st, x) :: rest, acc) =
                      if nullable x
                      then (List.rev ((st, x) :: acc), SOME {start = st, len = j - st})
                      else go (rest, (st, x) :: acc)
            in go (threads, []) end
        fun step (threads, c, fresh, j) =
            let fun go ([], seen, acc) =
                      List.rev
                        (if fresh
                         then (case rbFind cmp (seen, r) of
                                   SOME _ => acc
                                 | NONE => (j, r) :: acc)
                         else acc)
                  | go ((st, x) :: rest, seen, acc) =
                      let val y = derivative (c, x)
                      in if isEmpty y then go (rest, seen, acc)
                         else case rbFind cmp (seen, y) of
                                  SOME _ => go (rest, seen, acc)
                                | NONE => go (rest, rbInsert cmp (seen, y, ()), (st, y) :: acc)
                      end
            in go (threads, RbE, []) end
        fun loop (j, threads, best) =
            let val (threads, best) = accept (threads, j, best)
            in if j >= n then best
               else case (threads, best) of
                        ([], SOME _) => best
                      | _ => loop (j + 1,
                                   step (threads, String.sub (s, j),
                                         not (Option.isSome best), j + 1),
                                   best)
            end
      in
        if i0 < 0 orelse i0 > n then NONE else loop (i0, [(i0, r)], NONE)
      end

  fun findAllWith ops r (s, i0) =
      let fun scan (i, acc) =
              case findFromWith ops r (s, i) of
                  NONE => List.rev acc
                | SOME (span as {start, len}) =>
                    scan (if len = 0 then start + 1 else start + len, span :: acc)
      in scan (i0, []) end

  val reOps = {cmp = cmp, nullable = nullable, derivative = derivative,
               isEmpty = isEmptyRe}
  fun findFrom r = findFromWith reOps r
  fun findAllFrom r = findAllWith reOps r

  fun langOps () =
      let val fuel = unlimited ()
      in {cmp = lcmp fuel, nullable = lnullable, derivative = lderiv fuel,
          isEmpty = isEmptyLit} end
  fun lfindFrom r = findFromWith (langOps ()) r
  fun lfindAllFrom r = findAllWith (langOps ()) r

  fun matchPrefix r s = longestFrom (r, s, 0)

  fun count r s = List.length (findAllFrom r (s, 0))

  fun split r s =
      let fun go (pos, [], acc) = List.rev (String.extract (s, pos, NONE) :: acc)
            | go (pos, {start, len} :: rest, acc) =
                go (start + len, rest, String.substring (s, pos, start - pos) :: acc)
      in go (0, findAllFrom r (s, 0), []) end

  (* ---- the second parser: positions, a size limit, the extended syntax ----

     One parser for both types: it is given the functions that build the
     result. Beside each expression it keeps an upper bound of its size, and
     `spend` counts the nodes built so far, copies included; going past
     `maxNodes` is an error reported before the nodes are built. *)
  datatype 'a compiled = Ok of 'a | Bad of {pos : int, msg : string}

  exception ParseFail of int * string

  datatype esc = EChar of char | ESet of string

  (* Sets of characters as ranges of ordinals. *)
  fun inRanges ranges c =
      let val k = Char.ord c
      in List.exists (fn (lo, hi) => lo <= k andalso k <= hi) ranges end
  fun bmOfRanges ranges = bmOfPred (inRanges ranges)

  val digitRanges = [(48, 57)]
  val lowerRanges = [(97, 122)]
  val alnumRanges = [(48, 57), (65, 90), (97, 122)]
  val wordRanges = [(48, 57), (65, 90), (95, 95), (97, 122)]
  val spaceRanges = [(9, 13), (32, 32)]

  (* The twelve POSIX character classes in the POSIX locale (POSIX.1-2017,
     Base Definitions 7.3.1), written out as ASCII ranges. *)
  val posixClasses =
      [("alpha", [(65, 90), (97, 122)]), ("digit", digitRanges), ("alnum", alnumRanges),
       ("upper", [(65, 90)]), ("lower", lowerRanges), ("space", spaceRanges),
       ("blank", [(9, 9), (32, 32)]),
       ("punct", [(33, 47), (58, 64), (91, 96), (123, 126)]),
       ("print", [(32, 126)]), ("graph", [(33, 126)]),
       ("cntrl", [(0, 31), (127, 127)]),
       ("xdigit", [(48, 57), (65, 70), (97, 102)])]

  fun hexVal c =
      let val k = Char.ord c
      in if k >= 48 andalso k <= 57 then SOME (k - 48)
         else if k >= 65 andalso k <= 70 then SOME (k - 55)
         else if k >= 97 andalso k <= 102 then SOME (k - 87)
         else NONE
      end

  val isAsciiAlnum = inRanges alnumRanges

  type 'e builder =
      {class : string -> 'e,              (* from a bitmap *)
       chr : char -> 'e,
       eps : 'e,
       cat : 'e * 'e -> 'e,
       star : 'e -> 'e,
       alts : 'e list -> 'e,
       ands : 'e list -> 'e,              (* these two only when `bools` *)
       compl : 'e -> 'e}

  (* Above this, counts could overflow where int has 31 or 32 bits. *)
  val nodesCap = 268435456

  fun parseWith (b : 'e builder) {ext, bools, maxNodes} s =
      let
        val n = String.size s
        val {cat, star, eps, ...} = b
        fun peek i = if i < n then SOME (String.sub (s, i)) else NONE
        fun fail (pos, msg) = raise ParseFail (pos, msg)

        val left = ref (Int.min (nodesCap, maxNodes))
        fun tooLarge pos = fail (pos, "pattern too large")
        fun spend (pos, k) =
            if k > !left then tooLarge pos else left := !left - k
        (* m * k, for k >= 1, failing if that is more than is left *)
        fun times (pos, m, k) =
            if k > nodesCap orelse m > !left div k then tooLarge pos else m * k

        fun opt r = #alts b [eps, r]

        (* r repeated m times, then tail. *)
        fun repeatCat (r, m, tail) =
            if m <= 0 then tail else repeatCat (r, m - 1, cat (r, tail))

        (* (r(r(...)?)?)? with k levels: at most k copies of r. Each
           derivative of this form is the next smaller one, so it adds k
           states, not k*k. *)
        fun nestedOpt (r, k) =
            let fun go (0, acc) = acc
                  | go (i, acc) = go (i - 1, opt (cat (r, acc)))
            in go (k, eps) end

        (* a list of (expression, size) as one chain built by `mk` *)
        fun chain mk (items, pos) =
            let val w = List.foldl (fn ((_, w), acc) => (spend (pos, w + 1); acc + w + 1)) 0 items
            in (mk (List.map #1 items), w) end

        fun parseAlt i =
            let val (r0, i1) = parseAnd i
                fun more (acc, j) =
                    case peek j of
                        SOME #"|" => let val (r, k) = parseAnd (j + 1)
                                     in more (r :: acc, k) end
                      | _ => (acc, j)
            in case more ([r0], i1) of
                   ([x], j) => (x, j)
                 | (items, j) => (chain (#alts b) (items, i), j)
            end

        and parseAnd i =
            if not bools then parseCat i
            else
              let val (r0, i1) = parseCat i
                  fun more (acc, j) =
                      case peek j of
                          SOME #"&" => let val (r, k) = parseCat (j + 1)
                                       in more (r :: acc, k) end
                        | _ => (acc, j)
              in case more ([r0], i1) of
                     ([x], j) => (x, j)
                   | (items, j) => (chain (#ands b) (items, i), j)
              end

        and parseCat i =
            let (* items last first; linking one in copies its own chain *)
                fun finish ([], j) = ((eps, 1), j)
                  | finish ([x], j) = (x, j)
                  | finish (items, j) =
                      (chain (List.foldl (fn (x, acc) => cat (x, acc)) eps) (items, i), j)
                fun more (acc, j) =
                    case peek j of
                        NONE => finish (acc, j)
                      | SOME #"|" => finish (acc, j)
                      | SOME #")" => finish (acc, j)
                      | SOME c =>
                          if bools andalso c = #"&" then finish (acc, j)
                          else let val (r, k) = parseUnary j
                               in more (r :: acc, k) end
            in more ([], i) end

        and parseUnary i =
            if bools andalso peek i = SOME #"~"
            then
              let fun tildes (j, odd) =
                      if peek j = SOME #"~" then tildes (j + 1, not odd) else (j, odd)
                  val (j, odd) = tildes (i, false)
                  val () =
                      case peek j of
                          NONE => fail (j - 1, "nothing to complement")
                        | SOME c =>
                            if c = #"|" orelse c = #")" orelse c = #"&"
                            then fail (j - 1, "nothing to complement")
                            else ()
                  val ((r, w), k) = parseRep j
              in (if odd then (spend (i, 1); (#compl b r, w + 1)) else (r, w), k) end
            else parseRep i

        and parseRep i =
            let val (atom, i1) = parseAtom i
                (* `+` writes its operand twice, so its size doubles *)
                fun more ((acc, w), j) =
                    case peek j of
                        SOME #"*" => (spend (j, 1); more ((star acc, w + 1), j + 1))
                      | SOME #"+" => (spend (j, 2 * w + 2);
                                      more ((cat (acc, star acc), 2 * w + 2), j + 1))
                      | SOME #"?" => (spend (j, w + 2); more ((opt acc, w + 2), j + 1))
                      | SOME #"{" =>
                          (case parseBrace (j + 1) of
                               SOME (lo, hiOpt, k) =>
                                 let
                                   val () = case hiOpt of
                                                SOME (SOME hi) =>
                                                  if hi < lo
                                                  then fail (j, "quantifier range {m,n} has m > n")
                                                  else ()
                                              | _ => ()
                                   val copies = times (j, lo, w + 1)
                                   val rest =
                                       case hiOpt of
                                           NONE => w + 1
                                         | SOME NONE => 1
                                         | SOME (SOME hi) => times (j, hi - lo, w + 3) + 1
                                   val () = spend (j, copies + rest)
                                   val tail =
                                       case hiOpt of
                                           NONE => star acc
                                         | SOME NONE => eps
                                         | SOME (SOME hi) => nestedOpt (acc, hi - lo)
                                 in more ((repeatCat (acc, lo, tail), copies + rest), k) end
                             | NONE => ((acc, w), j))
                      | _ => ((acc, w), j)
            in more (atom, i1) end

        (* Same rules as `compile`: see the comment on its parseBrace. *)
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
                  if k > maxCount then fail (i - 1, "quantifier count too large")
                  else k
              val (j1, lo, sawLo) = digits (i, 0, false)
            in
              if not sawLo then NONE
              else case peek j1 of
                       SOME #"}" => SOME (bounded lo, SOME NONE, j1 + 1)
                     | SOME #"," =>
                         (case peek (j1 + 1) of
                              SOME #"}" => SOME (bounded lo, NONE, j1 + 2)
                            | _ =>
                                let val (j2, hi, sawHi) = digits (j1 + 1, 0, false)
                                in if sawHi
                                   then (case peek j2 of
                                             SOME #"}" =>
                                               let val lo' = bounded lo
                                               in SOME (lo', SOME (SOME (bounded hi)), j2 + 1) end
                                           | _ => NONE)
                                   else NONE
                                end)
                     | _ => NONE
            end

        and parseAtom i =
            case peek i of
                NONE => fail (i, "unexpected end of pattern")
              | SOME #"(" =>
                  let val (r, j) = parseAlt (i + 1)
                  in case peek j of
                         SOME #")" => (r, j + 1)
                       | _ => fail (j, "missing )")
                  end
              | SOME #"[" => leaf (i, if ext then parseClassExt (i + 1) else parseClass (i + 1))
              | SOME #"." => leaf (i, (#class b fullLabel, i + 1))
              | SOME #"\\" =>
                  if ext
                  then (case parseEscape (i + 1) of
                            (EChar c, j) => leaf (i, (#chr b c, j))
                          | (ESet bm, j) => leaf (i, (#class b bm, j)))
                  else (case peek (i + 1) of
                            SOME c => leaf (i, (#chr b c, i + 2))
                          | NONE => fail (i, "trailing backslash"))
              | SOME #")" => fail (i, "unexpected )")
              | SOME #"*" => fail (i, "nothing to repeat")
              | SOME #"+" => fail (i, "nothing to repeat")
              | SOME #"?" => fail (i, "nothing to repeat")
              | SOME #"|" => fail (i, "empty alternative")
              | SOME c =>
                  if ext andalso (c = #"^" orelse c = #"$")
                  then fail (i, "anchors are not supported; write \\^ or \\$")
                  else if ext andalso (c = #"&" orelse c = #"~")
                  then fail (i, "& and ~ need RederivLang; write \\& or \\~")
                  else leaf (i, (#chr b c, i + 1))

        and leaf (pos, (r, j)) = (spend (pos, 1); ((r, 1), j))

        (* i is just past a backslash (extended syntax only). *)
        and parseEscape i =
            case peek i of
                NONE => fail (i - 1, "trailing backslash")
              | SOME c =>
                  (case c of
                       #"d" => (ESet (bmOfRanges digitRanges), i + 1)
                     | #"D" => (ESet (bmNot (bmOfRanges digitRanges)), i + 1)
                     | #"w" => (ESet (bmOfRanges wordRanges), i + 1)
                     | #"W" => (ESet (bmNot (bmOfRanges wordRanges)), i + 1)
                     | #"s" => (ESet (bmOfRanges spaceRanges), i + 1)
                     | #"S" => (ESet (bmNot (bmOfRanges spaceRanges)), i + 1)
                     | #"n" => (EChar #"\n", i + 1)
                     | #"t" => (EChar #"\t", i + 1)
                     | #"r" => (EChar #"\r", i + 1)
                     | #"f" => (EChar #"\f", i + 1)
                     | #"v" => (EChar #"\v", i + 1)
                     | #"0" => (EChar (Char.chr 0), i + 1)
                     | #"x" =>
                         (case (Option.mapPartial hexVal (peek (i + 1)),
                                Option.mapPartial hexVal (peek (i + 2))) of
                              (SOME hi, SOME lo) => (EChar (Char.chr (hi * 16 + lo)), i + 3)
                            | _ => fail (i - 1, "\\x needs two hexadecimal digits"))
                     | _ =>
                         if isAsciiAlnum c then fail (i - 1, "unknown escape")
                         else (EChar c, i + 1))

        (* The original class syntax: no escapes, a reversed range is empty. *)
        and parseClass i =
            let
              val (neg, i0) = case peek i of SOME #"^" => (true, i + 1)
                                           | _ => (false, i)
              fun collect (ranges, j) =
                  case peek j of
                      NONE => fail (i - 1, "unterminated character class")
                    | SOME #"]" => (ranges, j + 1)
                    | SOME c =>
                        (case (peek (j + 1), peek (j + 2)) of
                             (SOME #"-", SOME c2) =>
                               if c2 = #"]"
                               then collect ((c, c) :: ranges, j + 1)
                               else collect ((c, c2) :: ranges, j + 3)
                           | _ => collect ((c, c) :: ranges, j + 1))
              val (ranges, j) = collect ([], i0)
              val mem = Array.array (Char.maxOrd + 1, false)
              fun mark (a, b) =
                  let fun go k = if k > Char.ord b then ()
                                 else (Array.update (mem, k, true); go (k + 1))
                  in go (Char.ord a) end
              val () = List.app mark ranges
              val bm = bmOfPred (fn ch => Array.sub (mem, Char.ord ch) <> neg)
            in (#class b bm, j) end

        (* POSIX bracket expressions (POSIX.1-2017, Base Definitions 9.3.5)
           without collating elements, plus the backslash escapes. *)
        and parseClassExt i =
            let
              val (neg, i0) = case peek i of SOME #"^" => (true, i + 1)
                                           | _ => (false, i)
              val mem = Array.array (Char.maxOrd + 1, false)
              fun addRange (lo, hi) =
                  let fun go k = if k > hi then ()
                                 else (Array.update (mem, k, true); go (k + 1))
                  in go lo end
              fun addSet bm =
                  let fun go k = if k > Char.maxOrd then ()
                                 else (if bmTest (bm, Char.chr k)
                                       then Array.update (mem, k, true) else ();
                                       go (k + 1))
                  in go 0 end
              fun unterminated () = fail (i - 1, "unterminated character class")
              (* [:name:] starting at j, which holds the '[' *)
              fun posix j =
                  let fun nameEnd k =
                          case peek k of
                              SOME c => if inRanges lowerRanges c then nameEnd (k + 1) else k
                            | NONE => k
                      val e = nameEnd (j + 2)
                  in if peek e = SOME #":" andalso peek (e + 1) = SOME #"]"
                     then let val name = String.substring (s, j + 2, e - (j + 2))
                          in case List.find (fn (nm, _) => nm = name) posixClasses of
                                 SOME (_, ranges) => (bmOfRanges ranges, e + 2)
                               | NONE => fail (j, "unknown POSIX class")
                          end
                     else fail (j, "malformed POSIX class")
                  end
              (* one item at j: a set, or a single character *)
              fun item j =
                  case peek j of
                      NONE => unterminated ()
                    | SOME #"[" =>
                        (case peek (j + 1) of
                             SOME #":" => let val (bm, k) = posix j in (ESet bm, k) end
                           | SOME #"." => fail (j, "collating elements are not supported")
                           | SOME #"=" => fail (j, "collating elements are not supported")
                           | _ => (EChar #"[", j + 1))
                    | SOME #"\\" => parseEscape (j + 1)
                    | SOME c => (EChar c, j + 1)
              fun isRangeDash j =
                  peek j = SOME #"-" andalso
                  (case peek (j + 1) of SOME c => c <> #"]" | NONE => false)
              fun collect j =
                  case peek j of
                      NONE => unterminated ()
                    | SOME #"]" => j + 1
                    | SOME _ =>
                        (case item j of
                             (ESet bm, k) =>
                               if isRangeDash k
                               then fail (k, "a class cannot be a range endpoint")
                               else (addSet bm; collect k)
                           | (EChar lo, k) =>
                               if isRangeDash k
                               then (case item (k + 1) of
                                         (EChar hi, k2) =>
                                           if hi < lo then fail (j, "reversed range")
                                           else (addRange (Char.ord lo, Char.ord hi); collect k2)
                                       | (ESet _, _) =>
                                           fail (k + 1, "a class cannot be a range endpoint"))
                               else (addRange (Char.ord lo, Char.ord lo); collect k))
              (* a ']' straight after '[' or '[^' is a member *)
              val j =
                  case peek i0 of
                      SOME #"]" =>
                        if isRangeDash (i0 + 1)
                        then (case item (i0 + 2) of
                                  (EChar hi, k2) =>
                                    if hi < #"]" then fail (i0, "reversed range")
                                    else (addRange (Char.ord #"]", Char.ord hi); collect k2)
                                | (ESet _, _) =>
                                    fail (i0 + 2, "a class cannot be a range endpoint"))
                        else (addRange (Char.ord #"]", Char.ord #"]"); collect (i0 + 1))
                    | _ => collect i0
              val bm = bmOfPred (fn ch => Array.sub (mem, Char.ord ch) <> neg)
            in (#class b bm, j) end

        val ((r, _), j) = parseAlt 0
      in
        if j = n then Ok r
        else Bad {pos = j, msg = "unexpected trailing input at " ^ Int.toString j}
      end
      handle ParseFail (pos, msg) => Bad {pos = pos, msg = msg}

  val reBuilder : re builder =
      {class = fromBitmap, chr = chr, eps = Eps, cat = cat, star = star,
       alts = altList,
       ands = fn _ => raise Fail "Rederiv: no intersection",
       compl = fn _ => raise Fail "Rederiv: no complement"}

  fun langBuilder () : lang builder =
      let val fuel = unlimited ()
      in {class = lclass, chr = LPred o String.str, eps = LEps, cat = lcat fuel,
          star = lstar, alts = lalts fuel, ands = lands fuel, compl = lcompl}
      end

  val standardNodes = 5000000

  fun compileWithin {maxNodes, extended} s =
      parseWith reBuilder {ext = extended, bools = false, maxNodes = maxNodes} s
  fun compileResult s = compileWithin {maxNodes = standardNodes, extended = false} s
  fun compileExtResult s = compileWithin {maxNodes = standardNodes, extended = true} s
  fun compileExt s =
      case compileExtResult s of
          Ok r => r
        | Bad {msg, ...} => raise Syntax msg

  fun lcompileWithin {maxNodes} s =
      parseWith (langBuilder ()) {ext = true, bools = true, maxNodes = maxNodes} s

  (* ---- names that would clash above, defined last ---- *)
  val isEmpty = isEmptyRe
  val compare = cmp

  (* ---- structure RederivLang ---- *)
  structure Lang =
  struct
    type re = re
    type 'a compiled = 'a compiled
    type lang = lang
    datatype outcome = datatype outcome

    fun ofRe r = langOf (unlimited ()) r
    val empty = LEmpty
    val eps = LEps
    val all = lall
    fun alt (a, b) = lalts (unlimited ()) [a, b]
    fun inter (a, b) = lands (unlimited ()) [a, b]
    fun cat (a, b) = lcat (unlimited ()) (a, b)
    val star = lstar
    val compl = lcompl
    val reverse = lreverse
    val caseFold = lcaseFold

    val nullable = lnullable
    fun derivative (c, r) = lderiv (unlimited ()) (c, r)
    val isEmpty = isEmptyLit
    fun compare (a, b) = lcmp (unlimited ()) (a, b)
    val nodeCount = lsize

    val compileWithin = lcompileWithin
    fun compile s = lcompileWithin {maxNodes = standardNodes} s
    val toString = ltoString

    val matches = lmatches
    val matchesWithin = lmatchesWithin
    val findFrom = lfindFrom
    val findAllFrom = lfindAllFrom

    val standard = {maxWork = 10000000}
    val isEmptyLang = isEmptyLang
    val equiv = equiv
    val subset = subset
    val witness = witness
    val enumerate = enumerate
  end

  (* ---- explicit DFA ---- *)
  structure Dfa =
  struct
    type re = re
    type lang = lang
    exception TooBig = TooBig

    (* State 0 is the start. `trans` has n*k entries, row q at q*k; `dead`
       marks states from which no accepting state can be reached. *)
    type dfa = {n : int, k : int, classOf : int vector, trans : int vector,
                accept : bool vector, dead : bool vector}

    fun deadOf (n, k, trans, accept) =
        let
          (* reverse edges, grouped by target with a counting sort *)
          val head = Array.array (n + 1, 0)
          val () = Vector.app (fn t => Array.update (head, t + 1, Array.sub (head, t + 1) + 1)) trans
          fun prefix i = if i > n then ()
                         else (Array.update (head, i, Array.sub (head, i) + Array.sub (head, i - 1));
                               prefix (i + 1))
          val () = prefix 1
          val fillAt = Array.tabulate (n, fn t => Array.sub (head, t))
          val src = Array.array (n * k, 0)
          val () = Vector.appi (fn (e, t) =>
                     let val p = Array.sub (fillAt, t)
                     in Array.update (src, p, e div k); Array.update (fillAt, t, p + 1) end) trans
          val live = Array.tabulate (n, fn q => Vector.sub (accept, q))
          fun visit [] = ()
            | visit (t :: stack) =
                let fun edges (p, stack) =
                        if p >= Array.sub (head, t + 1) then stack
                        else let val q = Array.sub (src, p)
                             in if Array.sub (live, q) then edges (p + 1, stack)
                                else (Array.update (live, q, true); edges (p + 1, q :: stack))
                             end
                in visit (edges (Array.sub (head, t), stack)) end
          val () = visit (List.filter (fn q => Vector.sub (accept, q)) (List.tabulate (n, fn q => q)))
        in Vector.tabulate (n, fn q => not (Array.sub (live, q))) end

    fun make (n, k, classOf, trans, accept) : dfa =
        {n = n, k = k, classOf = classOf, trans = trans, accept = accept,
         dead = deadOf (n, k, trans, accept)}

    val standard = {maxStates = 100000, maxWork = 10000000}

    fun buildWith toLang {maxStates, maxWork} r =
        let val fuel = fuelOf maxWork
            val {n, k, classOf, trans, accept} =
                explore {maxStates = Int.max (maxStates, 0), maxDepth = ~1, fuel = fuel} (toLang fuel r)
        in make (n, k, classOf, trans, accept) end
        handle Limit => raise TooBig

    fun build limits r = buildWith langOf limits r
    fun buildLang limits r = buildWith (fn _ => fn r => r) limits r

    fun numStates (d : dfa) = #n d
    fun numClasses (d : dfa) = #k d

    fun next ({k, classOf, trans, ...} : dfa, q, c) =
        Vector.sub (trans, q * k + Vector.sub (classOf, Char.ord c))

    fun matches (d : dfa) s =
        let val n = String.size s
            val dead = #dead d
            fun loop (i, q) =
                if Vector.sub (dead, q) then false
                else if i >= n then Vector.sub (#accept d, q)
                else loop (i + 1, next (d, q, String.sub (s, i)))
        in loop (0, 0) end

    fun longestPrefix (d : dfa) (s, i) =
        let val n = String.size s
            val dead = #dead d
            val accept = #accept d
            fun loop (j, q, best) =
                let val best = if Vector.sub (accept, q) then SOME (j - i) else best
                in if j >= n orelse Vector.sub (dead, q) then best
                   else loop (j + 1, next (d, q, String.sub (s, j)), best)
                end
        in if i < 0 orelse i > n then NONE else loop (i, 0, NONE) end

    fun find d s =
        let val n = String.size s
            fun scan i =
                if i > n then NONE
                else case longestPrefix d (s, i) of
                         SOME len => SOME {start = i, len = len}
                       | NONE => scan (i + 1)
        in scan 0 end

    fun findAll d s =
        let val n = String.size s
            fun scan (i, acc) =
                if i > n then List.rev acc
                else case longestPrefix d (s, i) of
                         SOME len => scan (if len = 0 then i + 1 else i + len,
                                           {start = i, len = len} :: acc)
                       | NONE => scan (i + 1, acc)
        in scan (0, []) end

    (* Minimisation by partition refinement, always splitting on the smaller
       half (Hopcroft, "An n log n algorithm for minimizing states in a finite
       automaton", 1971). Then states are renumbered breadth-first from the
       start and classes with identical columns merged, so the result is the
       same for every DFA of one language. *)
    fun minimize ({n, k, classOf, trans, accept, ...} : dfa) : dfa =
        let
          (* inverse transitions per class: sources of (c, t) are
             inv[invHead[c*(n+1)+t] .. invHead[c*(n+1)+t+1]) *)
          val invHead = Array.array (k * (n + 1), 0)
          val () = Vector.appi (fn (e, t) =>
                     let val i = (e mod k) * (n + 1) + t + 1
                     in Array.update (invHead, i, Array.sub (invHead, i) + 1) end) trans
          fun prefixC (c, t, base) =
              if c >= k then ()
              else if t > n then prefixC (c + 1, 0, base)
              else
                let val i = c * (n + 1) + t
                    val cnt = Array.sub (invHead, i)
                    (* slot i holds the count of target t-1; turn into offsets *)
                in if t = 0 then (Array.update (invHead, i, c * n); prefixC (c, 1, c * n))
                   else (Array.update (invHead, i, base + cnt); prefixC (c, t + 1, base + cnt))
                end
          val () = prefixC (0, 0, 0)
          val fillAt = Array.tabulate (k * n, fn i =>
                         Array.sub (invHead, (i div n) * (n + 1) + (i mod n)))
          val inv = Array.array (k * n, 0)
          val () = Vector.appi (fn (e, t) =>
                     let val slot = (e mod k) * n + t
                         val p = Array.sub (fillAt, slot)
                     in Array.update (inv, p, e div k); Array.update (fillAt, slot, p + 1) end) trans

          (* the partition: each block is a contiguous run of `elems` *)
          val elems = Array.array (n, 0)
          val loc = Array.array (n, 0)
          val blk = Array.array (n, 0)
          val first = Array.array (n + 1, 0)
          val size = Array.array (n + 1, 0)
          val marked = Array.array (n + 1, 0)
          val nblocks = ref 0
          val nAcc = Vector.foldl (fn (b, c) => if b then c + 1 else c) 0 accept
          (* accepting states first *)
          val () =
              let fun place (q, a, r) =
                      if q >= n then ()
                      else if Vector.sub (accept, q)
                      then (Array.update (elems, a, q); Array.update (loc, q, a);
                            place (q + 1, a + 1, r))
                      else (Array.update (elems, r, q); Array.update (loc, q, r);
                            place (q + 1, a, r + 1))
              in place (0, 0, nAcc) end
          fun newBlock (start, len) =
              let val b = !nblocks
                  fun tag i = if i >= start + len then ()
                              else (Array.update (blk, Array.sub (elems, i), b); tag (i + 1))
              in Array.update (first, b, start); Array.update (size, b, len);
                 Array.update (marked, b, 0); tag start; nblocks := b + 1; b
              end
          val work = ref ([] : int list)
          val () = if nAcc > 0 then work := newBlock (0, nAcc) :: !work else ()
          val () = if nAcc < n then work := newBlock (nAcc, n - nAcc) :: !work else ()

          fun mark s =
              let val b = Array.sub (blk, s)
                  val m = Array.sub (marked, b)
                  val target = Array.sub (first, b) + m
                  val p = Array.sub (loc, s)
              in if p < target then false          (* already marked *)
                 else
                   let val other = Array.sub (elems, target)
                   in Array.update (elems, target, s); Array.update (loc, s, target);
                      Array.update (elems, p, other); Array.update (loc, other, p);
                      Array.update (marked, b, m + 1);
                      m = 0                          (* first mark in this block *)
                   end
              end

          fun splitBlock b =
              let val m = Array.sub (marked, b)
                  val sz = Array.sub (size, b)
                  val f = Array.sub (first, b)
                  val () = Array.update (marked, b, 0)
              in if m = sz then ()
                 else if m <= sz - m
                 then (* the marked part becomes the new block *)
                   (Array.update (first, b, f + m); Array.update (size, b, sz - m);
                    work := newBlock (f, m) :: !work)
                 else
                   (Array.update (size, b, m);
                    work := newBlock (f + m, sz - m) :: !work)
              end

          fun refine () =
              case !work of
                  [] => ()
                | b :: rest =>
                    let
                      val () = work := rest
                      val f = Array.sub (first, b)
                      val members = List.tabulate (Array.sub (size, b), fn i => Array.sub (elems, f + i))
                      fun perClass c =
                          if c >= k then ()
                          else
                            let
                              fun sources (p, stop, touched) =
                                  if p >= stop then touched
                                  else
                                    let val s = Array.sub (inv, p)
                                    in sources (p + 1, stop,
                                                if mark s then Array.sub (blk, s) :: touched
                                                else touched)
                                    end
                              fun each ([], touched) = touched
                                | each (t :: ts, touched) =
                                    let val i = c * (n + 1) + t
                                    in each (ts, sources (Array.sub (invHead, i),
                                                          Array.sub (invHead, i + 1), touched))
                                    end
                            in List.app splitBlock (each (members, [])); perClass (c + 1) end
                    in perClass 0; refine () end
          val () = refine ()

          (* quotient, numbered breadth-first from the start state's block *)
          val nb = !nblocks
          val newId = Array.array (nb, ~1)
          fun rep b = Array.sub (elems, Array.sub (first, b))
          fun bfs (front, back, cnt, order) =
              case front of
                  [] => (case back of
                             [] => (cnt, List.rev order)
                           | _ => bfs (List.rev back, [], cnt, order))
                | b :: front' =>
                    let val q = rep b
                        fun each (c, back, cnt) =
                            if c >= k then (back, cnt)
                            else
                              let val tb = Array.sub (blk, Vector.sub (trans, q * k + c))
                              in if Array.sub (newId, tb) >= 0 then each (c + 1, back, cnt)
                                 else (Array.update (newId, tb, cnt);
                                       each (c + 1, tb :: back, cnt + 1))
                              end
                        val (back, cnt) = each (0, back, cnt)
                    in bfs (front', back, cnt, b :: order) end
          val b0 = Array.sub (blk, 0)
          val () = Array.update (newId, b0, 0)
          val (n', order) = bfs ([b0], [], 1, [])
          val orderV = Vector.fromList order
          fun target (i, c) =
              Array.sub (newId, Array.sub (blk, Vector.sub (trans, rep (Vector.sub (orderV, i)) * k + c)))

          (* merge classes whose columns agree; number by smallest member *)
          fun column c = List.tabulate (n', fn i => target (i, c))
          fun listCmp ([], []) = EQUAL
            | listCmp ([], _) = LESS
            | listCmp (_, []) = GREATER
            | listCmp (x :: xs, y :: ys) =
                (case Int.compare (x, y) of EQUAL => listCmp (xs, ys) | o_ => o_)
          val classId = Array.array (k, ~1)
          fun assign (c, seen, cnt, keep) =
              if c >= k then (cnt, List.rev keep)
              else
                let val col = column c
                in case rbFind listCmp (seen, col) of
                       SOME i => (Array.update (classId, c, i); assign (c + 1, seen, cnt, keep))
                     | NONE => (Array.update (classId, c, cnt);
                                assign (c + 1, rbInsert listCmp (seen, col, cnt), cnt + 1, c :: keep))
                end
          val (k', keep) = assign (0, RbE, 0, [])
          val keepV = Vector.fromList keep
          val classOf' = Vector.map (fn c => Array.sub (classId, c)) classOf
          val trans' = Vector.tabulate (n' * k', fn e => target (e div k', Vector.sub (keepV, e mod k')))
          val accept' = Vector.tabulate (n', fn i => Vector.sub (accept, rep (Vector.sub (orderV, i))))
        in make (n', k', classOf', trans', accept') end

    fun equal (a : dfa, b : dfa) =
        #n a = #n b andalso #k a = #k b andalso #classOf a = #classOf b
        andalso #trans a = #trans b andalso #accept a = #accept b

    (* Graphviz text. States that cannot reach acceptance, and the edges into
       them, are left out (the start state is always drawn). *)
    fun toDot ({n, k, classOf, trans, accept, dead} : dfa) =
        let
          fun quote s = String.translate (fn #"\\" => "\\\\" | #"\"" => "\\\"" | c => String.str c) s
          val byTarget = Array.array (n, [] : int list)
          fun edges (q, acc) =
              let
                fun gather c =
                    if c < 0 then ()
                    else
                      let val t = Vector.sub (trans, q * k + c)
                      in Array.update (byTarget, t, c :: Array.sub (byTarget, t));
                         gather (c - 1)
                      end
                val () = gather (k - 1)
                (* targets in order of their smallest class *)
                fun firsts (c, acc) =
                    if c < 0 then acc
                    else
                      let val t = Vector.sub (trans, q * k + c)
                      in firsts (c - 1, if List.hd (Array.sub (byTarget, t)) = c
                                        then t :: acc else acc)
                      end
                val ordered = firsts (k - 1, [])
                fun one (t, acc) =
                    let val cs = Array.sub (byTarget, t)
                        val () = Array.update (byTarget, t, [])
                        val inSet = Array.array (k, false)
                        val () = List.app (fn c => Array.update (inSet, c, true)) cs
                        val bm = bmOfPred (fn ch => Array.sub (inSet, Vector.sub (classOf, Char.ord ch)))
                    in if Vector.sub (dead, t) then acc
                       else ("  " ^ Int.toString q ^ " -> " ^ Int.toString t
                             ^ " [label=\"" ^ quote (classText bm) ^ "\"];\n") :: acc
                    end
              in List.foldl one acc ordered end
          fun states (q, acc) =
              if q >= n then acc
              else if Vector.sub (dead, q) andalso q <> 0 then states (q + 1, acc)
              else
                let val acc = if Vector.sub (accept, q)
                              then ("  " ^ Int.toString q ^ " [shape=doublecircle];\n") :: acc
                              else acc
                in states (q + 1, if Vector.sub (dead, q) then acc else edges (q, acc)) end
        in
          String.concat
            (List.rev (states (0, ["  start -> 0;\n", "  start [shape=point];\n",
                                  "  node [shape=circle];\n", "  rankdir=LR;\n",
                                  "digraph dfa {\n"]))
             @ ["}\n"])
        end
  end
end

(* One opaque ascription over the three structures, so that they agree on
   `re` and `lang` while both representations stay hidden. *)
structure Both :>
sig
  structure R : REDERIV
  structure L : REDERIV_LANG where type re = R.re
                             where type 'a compiled = 'a R.compiled
  structure D : REDERIV_DFA where type re = R.re where type lang = L.lang
end =
struct
  structure R = Impl
  structure L = Impl.Lang
  structure D = Impl.Dfa
end
in
structure Rederiv = Both.R
structure RederivLang = Both.L
structure RederivDfa = Both.D
end
