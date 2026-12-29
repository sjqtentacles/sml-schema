(* schema.sml

   JSON Schema (draft 2020-12) parser and validator. Built on the vendored
   sml-json (for the JSON AST) and sml-rederiv (for `pattern` matching). *)

structure Schema :> SCHEMA =
struct
  datatype schema =
      SObject of { properties : (string * schema) list
                 , required : string list
                 , additionalProperties : schema option
                 }
    | SArray of { items : schema option
                , prefixItems : schema list
                , minItems : int
                , maxItems : int
                }
    | SString of { minLength : int
                 , maxLength : int
                 , pattern : string option
                 }
    | SNumber of { minimum : real option
                 , maximum : real option
                 , exclusiveMinimum : real option
                 , exclusiveMaximum : real option
                 , integerOnly : bool
                 }
    | SBool
    | SNull
    | SRef of string
    | SAllOf of schema list
    | SAnyOf of schema list
    | SOneOf of schema list
    | SNot of schema
    | SDefs of (string * schema) list
    | STrue
    | SConst of Json.json
    | SEnum of Json.json list

  type error = {path : string, message : string}

  exception Schema of string

  datatype 'a result = Ok of 'a | Err of string

  open Json

  (* ======================================================================
   * Helpers for reading JSON values
   * ====================================================================== *)

  fun lookup (kvs : (string * json) list, key) : json option =
      case List.find (fn (k, _) => k = key) kvs of
          SOME (_, v) => SOME v
        | NONE => NONE

  (* Round-free conversion of an integral real. (TO_ZERO: under TO_NEAREST,
     Poly/ML 5.9.2 is off by one on odd integers from 2^52 to 2^53.) *)
  val integralToLarge = Real.toLargeInt IEEEReal.TO_ZERO

  fun isIntegral r = Real.isFinite r andalso Real.== (r, Real.realTrunc r)

  (* Read a count (minItems, maxLength, ...): a non-negative integer, which
     may be written as a real with no fractional part. Counts past 2^31 - 1
     are larger than any instance, so they are clamped to it; that keeps the
     result the same whatever the width of this compiler's Int. *)
  fun asCount (key, v) =
      let
        fun bad () = raise Fail (key ^ ": expected a non-negative integer")
        val n = case v of
                    JInt n => n
                  | JReal r => if isIntegral r then integralToLarge r else bad ()
                  | _ => bad ()
      in
        if n < 0 then bad ()
        else IntInf.toInt (IntInf.min (n, 2147483647))
      end

  (* Equality of JSON numbers: an integer is never rounded to a real. *)
  fun numEq (a, b) =
      case (a, b) of
          (JInt x, JInt y) => x = y
        | (JReal x, JReal y) => Real.== (x, y)
        | (JInt x, JReal y) => isIntegral y andalso integralToLarge y = x
        | (JReal _, JInt _) => numEq (b, a)
        | _ => false

  (* Coerce a JSON value to a real, or raise Fail. JInt is an arbitrary-
     precision IntInf.int, so convert with Real.fromLargeInt. *)
  fun asReal v =
      case v of
          JInt n => Real.fromLargeInt n
        | JReal r => r
        | _ => raise Fail "expected a number"

  (* Coerce a JSON value to a string, or raise Fail. *)
  fun asString v =
      case v of
          JStr s => s
        | _ => raise Fail "expected a string"

  (* Coerce a JSON value to a boolean, or raise Fail. *)
  fun asBool v =
      case v of
          JBool b => b
        | _ => raise Fail "expected a boolean"

  (* Coerce a JSON value to a JSON array, or raise Fail. *)
  fun asArray v =
      case v of
          JArr xs => xs
        | _ => raise Fail "expected an array"

  (* Coerce a JSON value to a JSON object, or raise Fail. *)
  fun asObject v =
      case v of
          JObj kvs => kvs
        | _ => raise Fail "expected an object"

  (* ======================================================================
   * Patterns
   * ====================================================================== *)

  (* `pattern` holds an ECMA-262 regular expression that may match anywhere in
     the string. This translates that syntax to the Rederiv algebra, which
     works on bytes and matches whole strings:
       - a character class is a list of code-point ranges, expanded to the
         byte sequences of their UTF-8 encodings;
       - `^` and `$` are the bytes 254 and 255, which UTF-8 never uses; the
         subject is wrapped in several of each before matching, because an
         anchor may be repeated, as in `^(^a|b)`;
       - the result is padded with "any bytes" on both sides.
     Lookaround, backreferences, \b, \B and \p are not regular or not
     supported by Rederiv, and are reported rather than misread. *)
  structure Pattern =
  struct
    structure R = Rederiv

    fun bad msg = raise Fail ("pattern: " ^ msg)

    val maxCode = 0x10FFFF
    val maxRepeat = 65535
    val startMark = Char.chr 254
    val endMark = Char.chr 255

    (* Code points of a UTF-8 string. *)
    fun decode s =
        let
          val n = String.size s
          fun at i = Char.ord (String.sub (s, i))
          fun cont (_, 0, acc) = acc
            | cont (i, k, acc) =
                if i < n andalso at i div 64 = 2
                then cont (i + 1, k - 1, acc * 64 + at i mod 64)
                else bad "invalid UTF-8"
          fun go (i, acc) =
              if i >= n then List.rev acc
              else
                let
                  val b = at i
                  val (k, lead) =
                      if b < 0x80 then (0, b)
                      else if b div 32 = 6 then (1, b mod 32)
                      else if b div 16 = 14 then (2, b mod 16)
                      else if b div 8 = 30 then (3, b mod 8)
                      else bad "invalid UTF-8"
                in go (i + 1 + k, cont (i + 1, k, lead) :: acc) end
        in Vector.fromList (go (0, [])) end

    (* ---- sets of code points, as lists of (low, high) ranges ---- *)

    (* Sorted, disjoint and non-adjacent. *)
    fun normalize ranges =
        let
          fun insert (r, []) = [r]
            | insert ((a, b), (c, d) :: rest) =
                if a <= c then (a, b) :: (c, d) :: rest
                else (c, d) :: insert ((a, b), rest)
          fun merge ((a, b) :: (c, d) :: rest) =
                if c <= b + 1 then merge ((a, Int.max (b, d)) :: rest)
                else (a, b) :: merge ((c, d) :: rest)
            | merge rs = rs
        in merge (List.foldl insert [] ranges) end

    fun complement ranges =
        let
          fun go (from, []) =
                if from <= maxCode then [(from, maxCode)] else []
            | go (from, (a, b) :: rest) =
                if from < a then (from, a - 1) :: go (b + 1, rest)
                else go (b + 1, rest)
        in go (0, normalize ranges) end

    val digit = [(48, 57)]
    val word = [(48, 57), (65, 90), (95, 95), (97, 122)]
    val space = [(9, 13), (32, 32), (0xA0, 0xA0), (0x1680, 0x1680),
                 (0x2000, 0x200A), (0x2028, 0x2029), (0x202F, 0x202F),
                 (0x205F, 0x205F), (0x3000, 0x3000), (0xFEFF, 0xFEFF)]
    val dot = complement [(10, 10), (13, 13), (0x2028, 0x2029)]

    (* One byte in lo..hi. Each range gets its own Rederiv class, because
       Rederiv tells predicates apart by their source text. ']' and '^' are
       special in a class, so they are matched on their own. *)
    fun byteRe (lo, hi) =
        if lo > hi then R.empty
        else if lo <= 94 andalso hi >= 93 then
          R.alt (byteRe (lo, 92),
                 R.alt (if lo <= 93 then R.chr #"]" else R.empty,
                        R.alt (if hi >= 94 then R.chr #"^" else R.empty,
                               byteRe (95, hi))))
        else R.compile (String.implode [#"[", Char.chr lo, #"-", Char.chr hi, #"]"])

    (* UTF-8 sequences for the values lo..hi whose first byte is `base` plus
       the top bits and is followed by k continuation bytes. *)
    fun seqRe (base, 0, lo, hi) = byteRe (base + lo, base + hi)
      | seqRe (base, k, lo, hi) =
          let
            fun pow 0 = 1 | pow j = 64 * pow (j - 1)
            val s = pow k
            val a = lo div s and b = hi div s
          in
            if a = b then
              R.cat (byteRe (base + a, base + a),
                     seqRe (0x80, k - 1, lo mod s, hi mod s))
            else if lo mod s <> 0 then
              R.alt (seqRe (base, k, lo, (a + 1) * s - 1),
                     seqRe (base, k, (a + 1) * s, hi))
            else if hi mod s <> s - 1 then
              R.alt (seqRe (base, k, lo, b * s - 1),
                     seqRe (base, k, b * s, hi))
            else R.cat (byteRe (base + a, base + b), seqRe (0x80, k - 1, 0, s - 1))
          end

    fun setRe ranges =
        let
          fun band (lo, hi, base, k) =
              List.foldl
                (fn ((a, b), acc) =>
                    let val a = Int.max (a, lo) and b = Int.min (b, hi)
                    in if a > b then acc else R.alt (acc, seqRe (base, k, a, b)) end)
                R.empty (normalize ranges)
        in
          R.alt (band (0, 0x7F, 0, 0),
                 R.alt (band (0x80, 0x7FF, 0xC0, 1),
                        R.alt (band (0x800, 0xFFFF, 0xE0, 2),
                               band (0x10000, maxCode, 0xF0, 3))))
        end

    (* r{m,n}; NONE = no upper bound. The optional copies nest, so that each
       step of a match leaves one residual instead of n. *)
    fun repeat (r, m, upper) =
        let
          fun opts 0 = R.eps
            | opts k = R.opt (R.cat (r, opts (k - 1)))
          fun copies (0, rest) = rest
            | copies (k, rest) = copies (k - 1, R.cat (r, rest))
        in
          copies (m, case upper of
                         NONE => R.star r
                       | SOME n => opts (n - m))
        end

    (* ---- parser ---- *)
    fun compile pat =
        let
          val cs = decode pat
          val n = Vector.length cs
          (* The character at i; a non-ASCII one reads as #"\128", which has
             no meaning in the syntax. *)
          fun peek i =
              if i >= n then NONE
              else SOME (Char.chr (Int.min (Vector.sub (cs, i), 128)))
          fun isAt (i, s) =
              let
                fun go j = j >= String.size s orelse
                           (peek (i + j) = SOME (String.sub (s, j)) andalso go (j + 1))
              in go 0 end

          fun hex (i, 0, acc) = (acc, i)
            | hex (i, k, acc) =
                (case peek i of
                     SOME c =>
                       if Char.isHexDigit c
                       then hex (i + 1, k - 1, acc * 16 + hexVal c)
                       else bad "malformed hexadecimal escape"
                   | NONE => bad "malformed hexadecimal escape")
          and hexVal c =
              if Char.isDigit c then Char.ord c - 48
              else Char.ord (Char.toLower c) - 87

          (* \u{H...}, with i just past the brace *)
          fun braced (i, acc) =
              if isAt (i, "}") then (acc, i + 1)
              else
                let val (v, j) = hex (i, 1, acc)
                in if v > maxCode then bad "code point out of range"
                   else braced (j, v) end

          fun unicode i =
              if isAt (i, "{") then
                if isAt (i + 1, "}") then bad "malformed hexadecimal escape"
                else braced (i + 1, 0)
              else
                let val (u, j) = hex (i, 4, 0)
                in
                  if u >= 0xD800 andalso u <= 0xDBFF andalso isAt (j, "\\u")
                     andalso not (isAt (j + 2, "{")) then
                    let val (v, k) = hex (j + 2, 4, 0)
                    in if v >= 0xDC00 andalso v <= 0xDFFF
                       then (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00), k)
                       else (u, j)
                    end
                  else (u, j)
                end

          (* An escape, with i just past the backslash: the set it stands for
             and the index after it. *)
          fun escape (i, inClass) =
              let
                fun one c = ([(c, c)], i + 1)
                fun code (c, j) = ([(c, c)], j)
              in
                case peek i of
                    NONE => bad "trailing backslash"
                  | SOME #"d" => (digit, i + 1)
                  | SOME #"D" => (complement digit, i + 1)
                  | SOME #"w" => (word, i + 1)
                  | SOME #"W" => (complement word, i + 1)
                  | SOME #"s" => (space, i + 1)
                  | SOME #"S" => (complement space, i + 1)
                  | SOME #"t" => one 9
                  | SOME #"n" => one 10
                  | SOME #"v" => one 11
                  | SOME #"f" => one 12
                  | SOME #"r" => one 13
                  | SOME #"x" => code (hex (i + 1, 2, 0))
                  | SOME #"u" => code (unicode (i + 1))
                  | SOME #"c" =>
                      (case peek (i + 1) of
                           SOME c => if Char.isAlpha c
                                     then code (Char.ord c mod 32, i + 2)
                                     else bad "malformed control escape"
                         | NONE => bad "malformed control escape")
                  | SOME #"0" =>
                      (case peek (i + 1) of
                           SOME c => if Char.isDigit c then bad "octal escape"
                                     else one 0
                         | NONE => one 0)
                  | SOME c =>
                      if c = #"b" andalso inClass then one 8
                      else if Char.isAlphaNum c
                      then bad ("unsupported escape \\" ^ String.str c)
                      else one (Vector.sub (cs, i))
              end

          (* A class, with i just past the '['. *)
          fun class i =
              let
                fun item j =
                    if isAt (j, "\\") then escape (j + 1, true)
                    else ([(Vector.sub (cs, j), Vector.sub (cs, j))], j + 1)
                fun go (j, acc) =
                    if j >= n then bad "unterminated character class"
                    else if isAt (j, "]") then (acc, j + 1)
                    else
                      let val (lo, k) = item j
                      in
                        if isAt (k, "-") andalso k + 1 < n
                           andalso not (isAt (k + 1, "]")) then
                          let val (hi, k') = item (k + 1)
                          in
                            case (lo, hi) of
                                ([(a, a')], [(b, b')]) =>
                                  if a <> a' orelse b <> b'
                                  then bad "character class range"
                                  else if a > b
                                  then bad "character class range out of order"
                                  else go (k', (a, b) :: acc)
                              | _ => bad "character class range"
                          end
                        else go (k, lo @ acc)
                      end
              in
                if isAt (i, "^")
                then let val (set, j) = go (i + 1, []) in (complement set, j) end
                else go (i, [])
              end

          (* {m}, {m,} or {m,n}, with i at the '{'; NONE if it is not one of
             these, when the brace is an ordinary character. *)
          fun braces i =
              let
                fun number (j, acc, seen) =
                    case peek j of
                        SOME c =>
                          if Char.isDigit c
                          then number (j + 1,
                                       Int.min (maxRepeat + 1,
                                                acc * 10 + Char.ord c - 48), true)
                          else (acc, seen, j)
                      | NONE => (acc, seen, j)
                val (m, seenM, j) = number (i + 1, 0, false)
              in
                if not (isAt (i, "{")) orelse not seenM then NONE
                else if isAt (j, "}") then SOME (m, SOME m, j + 1)
                else if isAt (j, ",}") then SOME (m, NONE, j + 2)
                else if isAt (j, ",") then
                  let val (hi, seenHi, k) = number (j + 1, 0, false)
                  in if seenHi andalso isAt (k, "}")
                     then SOME (m, SOME hi, k + 1) else NONE end
                else NONE
              end

          fun quantifier i =
              case peek i of
                  SOME #"*" => SOME (0, NONE, i + 1)
                | SOME #"+" => SOME (1, NONE, i + 1)
                | SOME #"?" => SOME (0, SOME 1, i + 1)
                | _ => braces i

          fun parseAlt i =
              let
                fun more (acc, j) =
                    if isAt (j, "|")
                    then let val (r, k) = parseSeq (j + 1, [])
                         in more (R.alt (acc, r), k) end
                    else (acc, j)
              in more (parseSeq (i, [])) end

          (* `acc` holds the terms so far, last first. *)
          and parseSeq (i, acc) =
              if i >= n orelse isAt (i, "|") orelse isAt (i, ")")
              then (List.foldl R.cat R.eps acc, i)
              else if isAt (i, "^") then parseSeq (i + 1, R.chr startMark :: acc)
              else if isAt (i, "$") then parseSeq (i + 1, R.chr endMark :: acc)
              else if Option.isSome (quantifier i) then bad "nothing to repeat"
              else
                let val (r, j) = parseAtom i
                in
                  case quantifier j of
                      NONE => parseSeq (j, r :: acc)
                    | SOME (m, upper, k) =>
                        let
                          val hi = Option.getOpt (upper, m)
                          (* a lazy quantifier accepts the same strings *)
                          val k = if isAt (k, "?") then k + 1 else k
                        in
                          if m > maxRepeat orelse hi > maxRepeat
                          then bad "quantifier too large"
                          else if hi < m then bad "quantifier range out of order"
                          else parseSeq (k, repeat (r, m, upper) :: acc)
                        end
                end

          and parseAtom i =
              case peek i of
                  SOME #"(" => parseGroup (i + 1)
                | SOME #"[" =>
                    let val (set, j) = class (i + 1) in (setRe set, j) end
                | SOME #"." => (setRe dot, i + 1)
                | SOME #"\\" =>
                    let val (set, j) = escape (i + 1, false) in (setRe set, j) end
                | _ => (setRe [(Vector.sub (cs, i), Vector.sub (cs, i))], i + 1)

          and parseGroup i =
              let
                fun name j =
                    if j >= n then bad "malformed group name"
                    else if isAt (j, ">") then j + 1 else name (j + 1)
                val body =
                    if isAt (i, "?:") then i + 2
                    else if isAt (i, "?<") andalso not (isAt (i, "?<="))
                            andalso not (isAt (i, "?<!")) then name (i + 2)
                    else if isAt (i, "?") then bad "unsupported group (?"
                    else i
                val (r, j) = parseAlt body
              in
                if isAt (j, ")") then (r, j + 1) else bad "missing )"
              end

          val (r, j) = parseAlt 0
          val any = R.star R.anychar
        in
          if j < n then bad "unexpected )" else R.cat (any, R.cat (r, any))
        end

    fun search re s =
        let fun marks c = CharVector.tabulate (8, fn _ => c)
        in R.matches re (marks startMark ^ s ^ marks endMark) end
  end

  (* ======================================================================
   * Parser
   * ====================================================================== *)

  (* The schemas that apply to the same instance as `s` through a reference. *)
  fun inPlaceRefs s =
      case s of
          SRef r => [r]
        | SAllOf ss => List.concat (List.map inPlaceRefs ss)
        | SAnyOf ss => List.concat (List.map inPlaceRefs ss)
        | SOneOf ss => List.concat (List.map inPlaceRefs ss)
        | SNot s' => inPlaceRefs s'
        | _ => []

  (* Every reference anywhere in `s`. *)
  fun allRefs s =
      let
        fun many ss = List.concat (List.map allRefs ss)
        fun opt NONE = []
          | opt (SOME s') = allRefs s'
      in
        case s of
            SRef r => [r]
          | SObject {properties, additionalProperties, ...} =>
              many (List.map #2 properties) @ opt additionalProperties
          | SArray {items, prefixItems, ...} => opt items @ many prefixItems
          | SAllOf ss => many ss
          | SAnyOf ss => many ss
          | SOneOf ss => many ss
          | SNot s' => allRefs s'
          | SDefs kvs => many (List.map #2 kvs)
          | _ => []
      end

  (* Undo percent-encoding; NONE if malformed. *)
  fun percentDecode s =
      let
        fun hexVal c = if Char.isDigit c then Char.ord c - 48
                       else Char.ord (Char.toLower c) - 87
        fun go (#"%" :: a :: b :: rest, acc) =
              if Char.isHexDigit a andalso Char.isHexDigit b
              then go (rest, Char.chr (hexVal a * 16 + hexVal b) :: acc)
              else NONE
          | go (#"%" :: _, _) = NONE
          | go (c :: rest, acc) = go (rest, c :: acc)
          | go ([], acc) = SOME (String.implode (List.rev acc))
      in go (String.explode s, []) end

  (* Undo the RFC 6901 escapes ~0 and ~1 in a pointer token. *)
  fun unescapeToken s =
      let
        fun go (#"~" :: #"0" :: rest, acc) = go (rest, #"~" :: acc)
          | go (#"~" :: #"1" :: rest, acc) = go (rest, #"/" :: acc)
          | go (#"~" :: _, _) = NONE
          | go (c :: rest, acc) = go (rest, c :: acc)
          | go ([], acc) = SOME (String.implode (List.rev acc))
      in go (String.explode s, []) end

  (* The part of `doc` that a `$ref` names: `#`, or `#` and a JSON Pointer. *)
  fun resolvePointer (doc, refStr) =
      let
        fun step (JObj kvs, tok) = lookup (kvs, tok)
          | step (JArr xs, tok) =
              if tok = "" orelse String.size tok > 9
                 orelse not (List.all Char.isDigit (String.explode tok))
                 orelse (String.size tok > 1 andalso String.sub (tok, 0) = #"0")
              then NONE
              else
                (case Int.fromString tok of
                     SOME i => if i < List.length xs then SOME (List.nth (xs, i))
                               else NONE
                   | NONE => NONE)
          | step _ = NONE
        fun walk (v, []) = SOME v
          | walk (v, raw :: rest) =
              (case unescapeToken raw of
                   NONE => NONE
                 | SOME tok =>
                     (case step (v, tok) of
                          SOME v' => walk (v', rest)
                        | NONE => NONE))
      in
        if refStr = "#" then SOME doc
        else if String.isPrefix "#" refStr then
          (case percentDecode (String.extract (refStr, 1, NONE)) of
               NONE => NONE
             | SOME p =>
                 (case String.fields (fn c => c = #"/") p of
                      "" :: toks => walk (doc, toks)
                    | _ => NONE))
        else NONE
      end

  (* Raise Fail if following references can come back to the same reference
     without moving into the instance, since validation would never end. *)
  fun checkCycles table =
      let
        fun visit path (r, finished) =
            if List.exists (fn r' => r' = r) finished then finished
            else if List.exists (fn r' => r' = r) path
            then raise Fail ("cyclic $ref: " ^ r)
            else
              case lookup' (table, r) of
                  NONE => finished
                | SOME s => r :: List.foldl (visit (r :: path)) finished
                                            (inPlaceRefs s)
      in ignore (List.foldl (visit []) [] (List.map #1 table)) end

  and lookup' (table, r) =
      case List.find (fn (k, _) => k = r) table of
          SOME (_, s) => SOME s
        | NONE => NONE

  (* The schema for `{"type": name}` alone. *)
  fun bareType name =
      let
        fun number integerOnly =
            SNumber {minimum = NONE, maximum = NONE, exclusiveMinimum = NONE,
                     exclusiveMaximum = NONE, integerOnly = integerOnly}
      in
        case name of
            "object" => SObject {properties = [], required = [],
                                 additionalProperties = NONE}
          | "array" => SArray {items = NONE, prefixItems = [], minItems = 0,
                               maxItems = ~1}
          | "string" => SString {minLength = 0, maxLength = ~1, pattern = NONE}
          | "number" => number false
          | "integer" => number true
          | "boolean" => SBool
          | "null" => SNull
          | _ => raise Fail ("type: unknown type " ^ name)
      end

  (* Parse a schema from a JSON value. Each `$ref` in it is resolved against
     the whole document here, while that is at hand: if there are any, the
     result is `SAllOf [SDefs table, s]`, where `table` maps the text of every
     reference to its target. *)
  fun fromJson v =
      let
        fun resolve ([], table) = List.rev table
          | resolve (r :: rest, table) =
              if Option.isSome (lookup' (table, r)) then resolve (rest, table)
              else
                case resolvePointer (v, r) of
                    NONE => raise Fail ("unresolved $ref: " ^ r)
                  | SOME target =>
                      let val s = parseSchema target
                      in resolve (allRefs s @ rest, (r, s) :: table) end
        val s = parseSchema v
        val table = resolve (allRefs s, [])
      in
        checkCycles table;
        Ok (if null table then s else SAllOf [SDefs table, s])
      end
      handle Fail msg => Err msg

  (* Parse a single schema. A JSON boolean is a schema (true = accept all,
     false = accept nothing -- we model false as SNot STrue). A JSON object
     is the normal keyword form. *)
  and parseSchema v =
      case v of
          JBool true => STrue
        | JBool false => SNot STrue
        | JObj kvs => parseObjectSchema kvs
        | _ => raise Fail "schema must be an object or boolean"

  (* Parse an object schema. Its keywords all apply, so each group of them
     becomes one node, conjoined by SAllOf if there are several. If $defs is
     present, wrap the result in SAllOf [SDefs ..., result]. *)
  and parseObjectSchema kvs =
      let
        fun present (key, f) =
            case lookup (kvs, key) of
                SOME v => [f v]
              | NONE => []
        fun schemas v = List.map parseSchema (asArray v)
        val nodes =
            present ("$ref", SRef o asString)
            @ parseTyped kvs
            @ present ("enum", SEnum o asArray)
            @ present ("const", SConst)
            @ present ("allOf", SAllOf o schemas)
            @ present ("anyOf", SAnyOf o schemas)
            @ present ("oneOf", SOneOf o schemas)
            @ present ("not", SNot o parseSchema)
        val s = case nodes of
                    [] => STrue
                  | [s] => s
                  | _ => SAllOf nodes
      in
        case lookup (kvs, "$defs") of
            SOME dv =>
              SAllOf [SDefs (List.map (fn (k, v) => (k, parseSchema v))
                                      (asObject dv)),
                      s]
          | NONE => s
      end

  (* Parse `type` and the keywords that constrain one type of instance.
     SObject, SArray, SString and SNumber also check the type, so the group
     that belongs to `type` needs no other node; any other group applies only
     to instances of its own type, so it becomes "not that type, or s". *)
  and parseTyped kvs =
      let
        fun group (ty, keys, parse) =
            if List.exists (fn k => Option.isSome (lookup (kvs, k))) keys
            then [SAnyOf [SNot (bareType ty), parse kvs]]
            else []
        fun groups except =
            List.concat
              (List.map (fn g => if #1 g = except then [] else group g)
                 [("number", ["minimum", "maximum", "exclusiveMinimum",
                              "exclusiveMaximum"],
                   fn kvs => parseNumberSchema (kvs, false)),
                  ("string", ["minLength", "maxLength", "pattern"],
                   parseStringSchema),
                  ("array", ["items", "prefixItems", "minItems", "maxItems"],
                   parseArraySchema),
                  ("object", ["properties", "required", "additionalProperties"],
                   parseObjectSchema')])
        fun typeArray ([], []) = raise Fail "type: empty array"
          | typeArray ([], acc) = List.rev (List.map bareType acc)
          | typeArray (JStr name :: rest, acc) =
              if List.exists (fn n => n = name) acc
              then raise Fail ("type: repeated type " ^ name)
              else typeArray (rest, name :: acc)
          | typeArray _ = raise Fail "type: expected a string"
      in
        case lookup (kvs, "type") of
            NONE => groups ""
          | SOME (JStr name) =>
              (case name of
                   "object" => parseObjectSchema' kvs :: groups "object"
                 | "array" => parseArraySchema kvs :: groups "array"
                 | "string" => parseStringSchema kvs :: groups "string"
                 | "number" => parseNumberSchema (kvs, false) :: groups "number"
                 | "integer" => parseNumberSchema (kvs, true) :: groups "number"
                 | _ => bareType name :: groups "")
          | SOME (JArr names) =>
              (case typeArray (names, []) of
                   [s] => s
                 | ss => SAnyOf ss) :: groups ""
          | SOME _ => raise Fail "type: expected a string or an array"
      end

  and parseObjectSchema' kvs =
      let
        val properties =
            case lookup (kvs, "properties") of
                SOME (JObj pkvs) =>
                  List.map (fn (k, v) => (k, parseSchema v)) pkvs
              | _ => []
        val required =
            case lookup (kvs, "required") of
                SOME (JArr xs) => List.map asString xs
              | _ => []
        val additionalProperties =
            case lookup (kvs, "additionalProperties") of
                SOME (JBool true) => NONE   (* no restriction *)
              | SOME (JBool false) => SOME (SNot STrue)  (* reject all *)
              | SOME v => SOME (parseSchema v)
              | NONE => NONE
      in
        SObject { properties = properties
                , required = required
                , additionalProperties = additionalProperties
                }
      end

  and parseArraySchema kvs =
      let
        val items =
            case lookup (kvs, "items") of
                SOME v => SOME (parseSchema v)
              | NONE => NONE
        val prefixItems =
            case lookup (kvs, "prefixItems") of
                SOME (JArr xs) => List.map parseSchema xs
              | _ => []
        val minItems =
            case lookup (kvs, "minItems") of
                SOME v => asCount ("minItems", v)
              | NONE => 0
        val maxItems =
            case lookup (kvs, "maxItems") of
                SOME v => asCount ("maxItems", v)
              | NONE => ~1
      in
        SArray { items = items
               , prefixItems = prefixItems
               , minItems = minItems
               , maxItems = maxItems
               }
      end

  and parseStringSchema kvs =
      let
        val minLength =
            case lookup (kvs, "minLength") of
                SOME v => asCount ("minLength", v)
              | NONE => 0
        val maxLength =
            case lookup (kvs, "maxLength") of
                SOME v => asCount ("maxLength", v)
              | NONE => ~1
        val pattern =
            case lookup (kvs, "pattern") of
                SOME v => (ignore (Pattern.compile (asString v));
                           SOME (asString v))
              | NONE => NONE
      in
        SString { minLength = minLength
                , maxLength = maxLength
                , pattern = pattern
                }
      end

  (* An SNumber. An integer bound that no real equals is rounded in it, and
     kept exactly in a table beside it: SAllOf [SNumber ..., SDefs exact],
     where `exact` maps the keyword to SConst of the integer. *)
  and parseNumberSchema (kvs, integerOnly) =
      let
        fun bound key = Option.map asReal (lookup (kvs, key))
        fun inexact key =
            case lookup (kvs, key) of
                SOME (v as JInt n) =>
                  if numEq (v, JReal (Real.fromLargeInt n)) then NONE
                  else SOME (key, SConst v)
              | _ => NONE
        val number =
            SNumber { minimum = bound "minimum"
                    , maximum = bound "maximum"
                    , exclusiveMinimum = bound "exclusiveMinimum"
                    , exclusiveMaximum = bound "exclusiveMaximum"
                    , integerOnly = integerOnly
                    }
      in
        case List.mapPartial inexact ["minimum", "maximum", "exclusiveMinimum",
                                      "exclusiveMaximum"] of
            [] => number
          | exact => SAllOf [number, SDefs exact]
      end

  (* ======================================================================
   * Validator
   * ====================================================================== *)

  (* Exact order of JSON numbers: an integer is never rounded to a real.
     Infinite reals (possible only in a hand-built value) sort at the ends. *)
  fun numLess (a, b) =
      case (a, b) of
          (JInt x, JInt y) => x < y
        | (JReal x, JReal y) => Real.< (x, y)
        | (JInt x, JReal y) =>
            if Real.isFinite y then x < integralToLarge (Real.realCeil y)
            else Real.< (0.0, y)
        | (JReal x, JInt y) =>
            if Real.isFinite x then integralToLarge (Real.realFloor x) < y
            else Real.< (x, 0.0)
        | _ => false

  (* JSON equality (for const/enum): numbers by value, objects without regard
     to member order. If a key is repeated, its first member counts. *)
  fun jsonEq (a, b) =
      case (a, b) of
          (JNull, JNull) => true
        | (JBool x, JBool y) => x = y
        | (JStr x, JStr y) => x = y
        | (JArr xs, JArr ys) =>
            length xs = length ys andalso ListPair.all jsonEq (xs, ys)
        | (JObj xs, JObj ys) =>
            List.all (fn (k, _) =>
                        case (lookup (xs, k), lookup (ys, k)) of
                            (SOME v, SOME w) => jsonEq (v, w)
                          | _ => false) xs
            andalso List.all (fn (k, _) => Option.isSome (lookup (xs, k))) ys
        | _ => numEq (a, b)

  (* Is this one of the schemas `bareType` makes? *)
  fun isBareType s =
      case s of
          SObject {properties = [], required = [], additionalProperties = NONE} => true
        | SArray {items = NONE, prefixItems = [], minItems = 0, maxItems = ~1} => true
        | SString {minLength = 0, maxLength = ~1, pattern = NONE} => true
        | SNumber {minimum = NONE, maximum = NONE, exclusiveMinimum = NONE,
                   exclusiveMaximum = NONE, ...} => true
        | _ => false

  (* Is a JSON number an integer? 2020-12 counts any number with a zero
     fractional part, however it is written. *)
  fun isInteger v =
      case v of
          JInt _ => true
        | JReal r => isIntegral r
        | _ => false

  fun isNumber v =
      case v of
          JInt _ => true
        | JReal _ => true
        | _ => false

  (* Real.fromString, but right on Poly/ML 5.9.2 for arm64 too: that returns
     half the value of many decimals that round to a power of two, such as
     2.220446049250313E~16 or 9223372036854775808.0. Text cut to 3 significant
     digits is not misread and is at most 1% low, which is enough to tell. Where
     Real.fromString is right this changes nothing. *)
  fun realFromString s =
    case Real.fromString s of
      NONE => NONE
    | SOME r =>
        if not (Real.== (Real.abs (#man (Real.toManExp r)), 0.5)) then SOME r
        else
          let
            fun cut (_, []) = []
              | cut (n, c :: cs) =
                  if c = #"e" orelse c = #"E" then c :: cs
                  else if not (Char.isDigit c) orelse (n = 0 andalso c = #"0")
                  then c :: cut (n, cs)
                  else (if n < 3 then c else #"0") :: cut (n + 1, cs)
          in
            case Real.fromString (String.implode (cut (0, String.explode s))) of
              SOME low => if Real.abs low > 1.5 * Real.abs r then SOME (2.0 * r) else SOME r
            | NONE => SOME r
          end

  (* Format a bound value (from `minimum`/`maximum`/etc) for an error
     message. `Real.toString` is deliberately NOT used here: its output
     differs between MLton and Poly/ML (e.g. "150" vs "150.0"), which would
     make validation error messages non-deterministic across compilers.
     Instead: print a whole number exactly, and any other in the fewest
     digits that read back as the same value, so 150.0 prints as "150", 0.1
     as "0.1" and 1e~7 as "1e-7" on both compilers. *)
  fun jsonSign s = String.map (fn #"~" => #"-" | #"E" => #"e" | c => c) s

  fun fmtBound m =
      if isIntegral m then jsonSign (IntInf.toString (integralToLarge m))
      else if not (Real.isFinite m) then jsonSign (Real.toString m)
      else
        let
          val style = if Real.abs m < 1E~6 then StringCvt.SCI else StringCvt.FIX
          fun try digits =
              let val s = Real.fmt (style (SOME digits)) m
              in
                if digits >= 24 then s
                else case realFromString s of
                         SOME r => if Real.== (r, m) then s else try (digits + 1)
                       | NONE => try (digits + 1)
              end
        in jsonSign (try 0) end

  (* Length of a UTF-8 string in code points: all bytes but continuations. *)
  fun codePoints s =
      CharVector.foldl
        (fn (c, n) => if Char.ord c div 64 = 2 then n else n + 1) 0 s

  (* Validate an instance against a schema, returning a list of errors.
     `defs` is the accumulated $defs table from enclosing schemas. *)
  fun validate schema instance =
      let
        (* Collect $defs from the schema tree for $ref resolution. We do a
           shallow scan: only top-level SDefs and SObject/SArray that carry
           their own $defs. For simplicity, we pass defs down and let $ref
           look them up. *)
        fun collectDefs (s, acc) =
            case s of
                SDefs kvs => kvs @ acc
              | SObject {properties, ...} =>
                  List.foldl (fn ((_, s'), a) => collectDefs (s', a)) acc properties
              | SArray {items, prefixItems, ...} =>
                  let
                    val a1 = case items of
                                 SOME s' => collectDefs (s', acc)
                               | NONE => acc
                    val a2 = List.foldl (fn (s', a) => collectDefs (s', a)) a1 prefixItems
                  in a2 end
              | SAllOf ss => List.foldl (fn (s', a) => collectDefs (s', a)) acc ss
              | SAnyOf ss => List.foldl (fn (s', a) => collectDefs (s', a)) acc ss
              | SOneOf ss => List.foldl (fn (s', a) => collectDefs (s', a)) acc ss
              | SNot s' => collectDefs (s', acc)
              | _ => acc

        val defs = collectDefs (schema, [])

        (* fromJson has already checked the pattern; one in a hand-built
           schema may still be malformed. *)
        fun matchPattern (pat, s) =
            Pattern.search
              (Pattern.compile pat handle Fail msg => raise Schema msg) s

        (* Resolve a $ref: first in the tables that fromJson made, outermost
           first (a $def may have a name that looks like a reference), then,
           in a hand-built schema, `#/$defs/Foo` or `Foo` by name. *)
        fun resolveRef (tables, refStr) =
            case tables of
                table :: rest =>
                  (case lookup' (table, refStr) of
                       NONE => resolveRef (rest, refStr)
                     | found => found)
              | [] =>
                  lookup' (defs, if String.isPrefix "#/$defs/" refStr
                                 then String.extract (refStr, 8, NONE)
                                 else refStr)

        (* The reference table among the members of an SAllOf, if any. *)
        fun refTable ss =
            List.find (fn kvs => List.exists (String.isPrefix "#" o #1) kvs)
                      (List.mapPartial (fn SDefs kvs => SOME kvs | _ => NONE) ss)

        (* Main validation loop. `path` is the JSON Pointer prefix. `tables`
           are the reference tables in scope, and `seen` the references
           followed since the last step into the instance. *)
        fun go (env as (tables, seen)) (path, s, instance) : error list =
            case s of
                STrue => []
              | SConst expected =>
                  if jsonEq (instance, expected) then []
                  else [{path = path,
                         message = "const mismatch"}]
              | SEnum allowed =>
                  if List.exists (fn v => jsonEq (instance, v)) allowed
                  then []
                  else [{path = path,
                         message = "enum mismatch"}]
              | SBool =>
                  (case instance of
                       JBool _ => []
                     | _ => [{path = path,
                              message = "expected boolean"}])
              | SNull =>
                  (case instance of
                       JNull => []
                     | _ => [{path = path,
                              message = "expected null"}])
              | SRef refStr =>
                  if List.exists (fn r => r = refStr) seen
                  then [{path = path, message = "cyclic $ref: " ^ refStr}]
                  else
                    (case resolveRef (tables, refStr) of
                         SOME s' => go (tables, refStr :: seen) (path, s', instance)
                       | NONE => [{path = path,
                                   message = "unresolved $ref: " ^ refStr}])
              | SAllOf [SNumber bounds, SDefs exact] =>
                  validateNumber (path, bounds, exact, instance)
              | SAllOf ss =>
                  let
                    val env = case refTable ss of
                                  SOME table => (tables @ [table], [])
                                | NONE => env
                  in
                    List.concat (List.map (fn s' => go env (path, s', instance)) ss)
                  end
              | SAnyOf [SNot t, s'] =>
                  (* how fromJson writes "if t then s'": report what s' says *)
                  if isBareType t
                  then if null (go env (path, t, instance))
                       then go env (path, s', instance) else []
                  else anyOf env (path, [SNot t, s'], instance)
              | SAnyOf ss => anyOf env (path, ss, instance)
              | SOneOf ss =>
                  let
                    val matches = List.filter (fn s' => null (go env (path, s', instance))) ss
                  in
                    case List.length matches of
                        1 => []
                      | 0 => [{path = path,
                               message = "oneOf: no sub-schema matched"}]
                      | _ => [{path = path,
                               message = "oneOf: multiple sub-schemas matched"}]
                  end
              | SNot s' =>
                  if null (go env (path, s', instance)) then
                    (* inner schema passed -> not fails *)
                    [{path = path, message = "not: sub-schema matched"}]
                  else
                    []  (* inner schema failed -> not passes *)
              | SDefs _ => []  (* $defs alone imposes no constraints *)
              | SObject {properties, required, additionalProperties} =>
                  validateObject tables (path, properties, required,
                                  additionalProperties, instance)
              | SArray {items, prefixItems, minItems, maxItems} =>
                  validateArray tables (path, items, prefixItems, minItems, maxItems,
                                 instance)
              | SString {minLength, maxLength, pattern} =>
                  validateString (path, minLength, maxLength, pattern, instance)
              | SNumber bounds => validateNumber (path, bounds, [], instance)

        and anyOf env (path, ss, instance) =
            if List.exists (fn s' => null (go env (path, s', instance))) ss
            then []
            else [{path = path, message = "anyOf: no sub-schema matched"}]

        and validateObject tables (path, properties, required, additionalProperties, instance) =
          let val env = (tables, []) in
            case instance of
                JObj kvs =>
                  let
                    (* Check required keys. *)
                    val reqErrors =
                        List.filter (fn r => not (Option.isSome (lookup (kvs, r))))
                                    required
                    val reqErrs = List.map
                      (fn r => {path = path,
                                message = "missing required property: " ^ r})
                      reqErrors
                    (* Validate each property that has a schema. *)
                    val propErrors =
                        List.concat
                          (List.map
                             (fn (key, sch) =>
                                 case lookup (kvs, key) of
                                     SOME v => go env (path ^ "/" ^ key, sch, v)
                                   | NONE => [])
                             properties)
                    (* Check additionalProperties. *)
                    val propNames = List.map #1 properties
                    val isKnown = fn key => List.exists (fn n => n = key) propNames
                    val additionalErrors =
                        case additionalProperties of
                            NONE => []  (* no restriction *)
                          | SOME sch =>
                              List.concat
                                (List.map
                                   (fn (key, v) =>
                                       if isKnown key then []
                                       else go env (path ^ "/" ^ key, sch, v))
                                   kvs)
                  in
                    reqErrs @ propErrors @ additionalErrors
                  end
              | _ => [{path = path, message = "expected object"}]
          end

        and validateArray tables (path, items, prefixItems, minItems, maxItems, instance) =
          let val env = (tables, []) in
            case instance of
                JArr xs =>
                  let
                    val n = List.length xs
                    (* minItems / maxItems *)
                    val sizeErrors =
                        (if n < minItems
                         then [{path = path,
                                message = "minItems: " ^ Int.toString minItems ^
                                          " but got " ^ Int.toString n}]
                         else []) @
                        (if maxItems >= 0 andalso n > maxItems
                         then [{path = path,
                                message = "maxItems: " ^ Int.toString maxItems ^
                                          " but got " ^ Int.toString n}]
                         else [])
                    (* prefixItems: validate positionally. *)
                    val prefixErrors =
                        let
                          fun goPrefix (i, [], _) = []
                            | goPrefix (i, _, []) = []
                            | goPrefix (i, sch :: ss, v :: vs) =
                                go env (path ^ "/" ^ Int.toString i, sch, v)
                                @ goPrefix (i + 1, ss, vs)
                        in
                          goPrefix (0, prefixItems, xs)
                        end
                    (* items: validate remaining elements beyond prefixItems. *)
                    val itemsErrors =
                        case items of
                            NONE => []
                          | SOME sch =>
                              let
                                val prefixLen = List.length prefixItems
                                val remaining =
                                    List.drop (xs, prefixLen)
                                  handle Subscript => []
                                fun goRest (i, v) =
                                    go env (path ^ "/" ^
                                        Int.toString (i + prefixLen),
                                        sch, v)
                                val idxs =
                                    List.tabulate (List.length remaining, fn i => i)
                              in
                                List.concat
                                  (ListPair.mapEq goRest (idxs, remaining)
                                   handle ListPair.UnequalLengths => [])
                              end
                  in
                    sizeErrors @ prefixErrors @ itemsErrors
                  end
              | _ => [{path = path, message = "expected array"}]
          end

        and validateString (path, minLength, maxLength, pattern, instance) =
            case instance of
                JStr s =>
                  let
                    val len = codePoints s
                    val minErr =
                        if len < minLength
                        then [{path = path,
                               message = "minLength: " ^ Int.toString minLength ^
                                         " but got " ^ Int.toString len}]
                        else []
                    val maxErr =
                        if maxLength >= 0 andalso len > maxLength
                        then [{path = path,
                               message = "maxLength: " ^ Int.toString maxLength ^
                                         " but got " ^ Int.toString len}]
                        else []
                    val patErr =
                        case pattern of
                            NONE => []
                          | SOME pat =>
                              if matchPattern (pat, s)
                              then []
                              else [{path = path,
                                     message = "pattern: \"" ^ pat ^
                                               "\" did not match"}]
                  in
                    minErr @ maxErr @ patErr
                  end
              | _ => [{path = path, message = "expected string"}]

        (* `exact` holds the bounds that are rounded in the SNumber. *)
        and validateNumber (path, {minimum, maximum, exclusiveMinimum,
                                   exclusiveMaximum, integerOnly},
                            exact, instance) =
            if not (isNumber instance)
            then [{path = path, message = "expected number"}]
            else if integerOnly andalso not (isInteger instance)
            then [{path = path, message = "expected integer"}]
            else
              let
                (* A bound as a JSON number and its text. *)
                fun bound (_, NONE) = NONE
                  | bound (keyword, SOME m) =
                      case lookup' (exact, keyword) of
                          SOME (SConst (JInt n)) =>
                            if Real.== (Real.fromLargeInt n, m)
                            then SOME (JInt n, jsonSign (IntInf.toString n))
                            else SOME (JReal m, fmtBound m)
                        | _ => SOME (JReal m, fmtBound m)
              in
                checkNumBounds (path, bound ("minimum", minimum),
                                bound ("maximum", maximum),
                                bound ("exclusiveMinimum", exclusiveMinimum),
                                bound ("exclusiveMaximum", exclusiveMaximum),
                                instance)
              end

        and checkNumBounds (path, minimum, maximum, exclusiveMinimum,
                            exclusiveMaximum, instance) =
          let
            fun check (_, NONE, _) = []
              | check (keyword, SOME (m, text), fails) =
                  if fails m
                  then [{path = path, message = keyword ^ ": " ^ text}]
                  else []
          in
            check ("minimum", minimum, fn m => numLess (instance, m))
            @ check ("maximum", maximum, fn m => numLess (m, instance))
            @ check ("exclusiveMinimum", exclusiveMinimum,
                     fn m => not (numLess (m, instance)))
            @ check ("exclusiveMaximum", exclusiveMaximum,
                     fn m => not (numLess (instance, m)))
          end
      in
        go ([], []) ("", schema, instance)
      end
end
