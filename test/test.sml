(* Tests for sml-schema.

   Exercises the JSON Schema parser and validator against the keyword
   categories of draft 2020-12: type validation, properties + required,
   additionalProperties, array constraints, numeric constraints, pattern
   (via sml-rederiv), enum/const, combinators (allOf/anyOf/oneOf/not),
   and $ref + $defs local resolution. *)

structure SchemaTests =
struct
  open Harness
  open Schema
  open Json

  (* Parse a JSON string, raising on error. *)
  fun parseJsonStr s =
      case Json.parseJson s of
          CharParsec.Ok v => v
        | CharParsec.Err e =>
            raise Fail ("JSON parse error: " ^ CharParsec.errorToString e)

  (* Parse a schema from a JSON string. *)
  fun parseSchema s =
      case Schema.fromJson (parseJsonStr s) of
          Ok sch => sch
        | Err e => raise Fail ("schema parse error: " ^ e)

  (* Validate `inst` (a JSON string) against `sch` (a schema string).
     Returns the error list. *)
  fun validate (schStr, instStr) =
      Schema.validate (parseSchema schStr) (parseJsonStr instStr)

  (* Check that validation produces no errors. *)
  fun checkValid (name, schStr, instStr) =
      check name (null (validate (schStr, instStr)))

  (* Check that validation produces at least one error. *)
  fun checkInvalid (name, schStr, instStr) =
      check name (not (null (validate (schStr, instStr))))

  (* Check that validation produces exactly n errors. *)
  fun checkErrorCount (name, n, schStr, instStr) =
      checkInt name (n, List.length (validate (schStr, instStr)))

  fun run () =
    let
      val () = section "type validation"

      val () = checkValid ("string type accepts string",
                           "{\"type\":\"string\"}", "\"hello\"")
      val () = checkInvalid ("string type rejects number",
                             "{\"type\":\"string\"}", "42")
      val () = checkInvalid ("string type rejects array",
                             "{\"type\":\"string\"}", "[1,2]")

      val () = checkValid ("number type accepts integer",
                           "{\"type\":\"number\"}", "42")
      val () = checkValid ("number type accepts real",
                           "{\"type\":\"number\"}", "3.14")
      val () = checkInvalid ("number type rejects string",
                             "{\"type\":\"number\"}", "\"42\"")

      val () = checkValid ("integer type accepts integer",
                           "{\"type\":\"integer\"}", "42")
      val () = checkInvalid ("integer type rejects real",
                             "{\"type\":\"integer\"}", "3.14")

      val () = checkValid ("boolean type accepts true",
                           "{\"type\":\"boolean\"}", "true")
      val () = checkInvalid ("boolean type rejects string",
                             "{\"type\":\"boolean\"}", "\"true\"")

      val () = checkValid ("null type accepts null",
                           "{\"type\":\"null\"}", "null")
      val () = checkInvalid ("null type rejects false",
                             "{\"type\":\"null\"}", "false")

      val () = checkValid ("array type accepts array",
                           "{\"type\":\"array\"}", "[1,2,3]")
      val () = checkInvalid ("array type rejects object",
                             "{\"type\":\"array\"}", "{\"a\":1}")

      val () = checkValid ("object type accepts object",
                           "{\"type\":\"object\"}", "{\"a\":1}")
      val () = checkInvalid ("object type rejects array",
                             "{\"type\":\"object\"}", "[1,2]")

      val () = section "properties + required"

      val objSch =
          "{\"type\":\"object\",\"properties\":{\"name\":{\"type\":\"string\"},\"age\":{\"type\":\"integer\"}},\"required\":[\"name\"]}"
      val () = checkValid ("object with required name present",
                           objSch, "{\"name\":\"Alice\",\"age\":30}")
      val () = checkValid ("object with only required field",
                           objSch, "{\"name\":\"Bob\"}")
      val () = checkInvalid ("object missing required field",
                             objSch, "{\"age\":30}")
      val () = checkInvalid ("object with wrong property type",
                             objSch, "{\"name\":42}")
      val () = checkValid ("object with extra unlisted property",
                           objSch, "{\"name\":\"A\",\"extra\":true}")

      val () = section "additionalProperties: false"

      val noAddSch =
          "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"additionalProperties\":false}"
      val () = checkValid ("additionalProperties false accepts known",
                           noAddSch, "{\"a\":\"x\"}")
      val () = checkInvalid ("additionalProperties false rejects unknown",
                             noAddSch, "{\"a\":\"x\",\"b\":1}")

      val addSch =
          "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"additionalProperties\":{\"type\":\"integer\"}}"
      val () = checkValid ("additionalProperties schema accepts int",
                           addSch, "{\"a\":\"x\",\"b\":1}")
      val () = checkInvalid ("additionalProperties schema rejects string",
                             addSch, "{\"a\":\"x\",\"b\":\"no\"}")

      val () = section "array constraints"

      val arrSch =
          "{\"type\":\"array\",\"items\":{\"type\":\"integer\"},\"minItems\":2,\"maxItems\":4}"
      val () = checkValid ("array minItems/maxItems in range",
                           arrSch, "[1,2,3]")
      val () = checkInvalid ("array below minItems",
                             arrSch, "[1]")
      val () = checkInvalid ("array above maxItems",
                             arrSch, "[1,2,3,4,5]")
      val () = checkInvalid ("array items type wrong",
                             arrSch, "[1,\"x\",3]")
      val () = checkValid ("array items all valid",
                           arrSch, "[1,2]")

      (* prefixItems: positional validation. *)
      val prefixSch =
          "{\"type\":\"array\",\"prefixItems\":[{\"type\":\"string\"},{\"type\":\"integer\"}],\"items\":false}"
      val () = checkValid ("prefixItems match",
                           prefixSch, "[\"a\",1]")
      val () = checkInvalid ("prefixItems wrong type",
                             prefixSch, "[1,\"a\"]")
      val () = checkInvalid ("items false rejects extra",
                             prefixSch, "[\"a\",1,2]")

      val () = section "numeric constraints"

      val numSch =
          "{\"type\":\"number\",\"minimum\":0,\"maximum\":100}"
      val () = checkValid ("minimum/maximum in range",
                           numSch, "50")
      val () = checkInvalid ("below minimum",
                             numSch, "-1")
      val () = checkInvalid ("above maximum",
                             numSch, "101")

      val exSch =
          "{\"type\":\"number\",\"exclusiveMinimum\":0,\"exclusiveMaximum\":10}"
      val () = checkValid ("exclusive bounds in range",
                           exSch, "5")
      val () = checkInvalid ("at exclusive minimum",
                             exSch, "0")
      val () = checkInvalid ("at exclusive maximum",
                             exSch, "10")

      val () = section "pattern (via sml-rederiv)"

      val patSch =
          "{\"type\":\"string\",\"pattern\":\"[a-z]+\"}"
      val () = checkValid ("pattern matches lowercase",
                           patSch, "\"abc\"")
      (* Patterns are not implicitly anchored (Validation 6.3.3). *)
      val () = checkValid ("pattern matches part of the string",
                           patSch, "\"ab1\"")
      val () = checkInvalid ("pattern rejects uppercase",
                             patSch, "\"ABC\"")

      val () = section "enum / const"

      val enumSch =
          "{\"enum\":[1,\"two\",true,null]}"
      val () = checkValid ("enum accepts member",
                           enumSch, "\"two\"")
      val () = checkValid ("enum accepts null member",
                           enumSch, "null")
      val () = checkInvalid ("enum rejects non-member",
                             enumSch, "3")

      val constSch =
          "{\"const\":42}"
      val () = checkValid ("const matches",
                           constSch, "42")
      val () = checkInvalid ("const mismatch",
                             constSch, "43")

      val () = section "combinators"

      val allOfSch =
          "{\"allOf\":[{\"type\":\"integer\"},{\"minimum\":0}]}"
      val () = checkValid ("allOf both pass",
                           allOfSch, "5")
      val () = checkInvalid ("allOf first fails",
                             allOfSch, "\"x\"")
      val () = checkInvalid ("allOf second fails",
                             allOfSch, "-1")

      val anyOfSch =
          "{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"integer\"}]}"
      val () = checkValid ("anyOf string branch",
                           anyOfSch, "\"x\"")
      val () = checkValid ("anyOf integer branch",
                           anyOfSch, "1")
      val () = checkInvalid ("anyOf no branch",
                             anyOfSch, "true")

      val oneOfSch =
          "{\"oneOf\":[{\"type\":\"integer\",\"minimum\":0},{\"type\":\"integer\",\"maximum\":10}]}"
      (* 5 matches both (>=0 and <=10) -> oneOf fails *)
      val () = checkInvalid ("oneOf multiple match",
                             oneOfSch, "5")
      (* -5 matches the second (integer <= 10) -> oneOf fails (1 match) ...
         actually -5 matches the second, so oneOf passes. Use a string to
         match neither. *)
      val () = checkInvalid ("oneOf none match",
                             oneOfSch, "\"x\"")
      (* 100 matches only the first (>=0 but >10) -> passes *)
      val () = checkValid ("oneOf exactly one",
                           oneOfSch, "100")

      val notSch =
          "{\"not\":{\"type\":\"string\"}}"
      val () = checkValid ("not: non-string passes",
                           notSch, "42")
      val () = checkInvalid ("not: string fails",
                             notSch, "\"x\"")

      val () = section "$ref + $defs"

      val refSch =
          "{\"$defs\":{\"pos\":{\"type\":\"integer\",\"minimum\":0}},\"$ref\":\"#/$defs/pos\"}"
      val () = checkValid ("$ref valid",
                           refSch, "5")
      val () = checkInvalid ("$ref invalid",
                             refSch, "-1")

      (* $ref inside a property. *)
      val refPropSch =
          "{\"$defs\":{\"Pos\":{\"type\":\"integer\",\"minimum\":0}},\"type\":\"object\",\"properties\":{\"x\":{\"$ref\":\"#/$defs/Pos\"}}}"
      val () = checkValid ("$ref in property valid",
                           refPropSch, "{\"x\":1}")
      val () = checkInvalid ("$ref in property invalid",
                             refPropSch, "{\"x\":-1}")

      val () = section "large integers (IntInf)"

      (* 1700000000000 (> 2^31) parses to a JInt carrying an IntInf.int, so it
         must validate without overflowing. MLton's default `int` is 32-bit and
         Poly/ML's is 63-bit -- both fixed-width -- so only the arbitrary-
         precision IntInf keeps this lossless and identical across compilers. *)
      val () = checkValid ("integer type accepts value past 2^31",
                           "{\"type\":\"integer\"}", "1700000000000")
      val () = checkValid ("number type accepts value past 2^31",
                           "{\"type\":\"number\"}", "1700000000000")

      (* Numeric bounds must still compare correctly for large integers: the
         value converts to a real for the bound check without raising. *)
      val bigRangeSch =
          "{\"type\":\"integer\",\"minimum\":1000000000000,\"maximum\":2000000000000}"
      val () = checkValid ("large integer within large bounds",
                           bigRangeSch, "1700000000000")
      val () = checkInvalid ("large integer below large minimum",
                             bigRangeSch, "500000000000")
      val () = checkInvalid ("large integer above large maximum",
                             bigRangeSch, "3000000000000")

      (* const/enum equality on a large integer exercises the IntInf eqtype
         comparison in jsonEq (no conversion to a fixed-width int). *)
      val () = checkValid ("const matches large integer",
                           "{\"const\":1700000000000}", "1700000000000")
      val () = checkInvalid ("const rejects near-miss large integer",
                             "{\"const\":1700000000000}", "1700000000001")
      val () = checkValid ("enum accepts large integer member",
                           "{\"enum\":[1700000000000,\"x\"]}", "1700000000000")

      (* Regression tests. `messagesOf` gives each error as "path|message". *)
      fun messagesOf (schStr, inst) =
          List.map (fn {path, message} => path ^ "|" ^ message)
                   (Schema.validate (parseSchema schStr) inst)
      fun checkErrors (name, expected, schStr, instStr) =
          checkStringList name (expected, messagesOf (schStr, parseJsonStr instStr))
      fun checkRejected (name, expected, schStr) =
          checkString name
            (expected, case Schema.fromJson (parseJsonStr schStr) of
                           Ok _ => "Ok"
                         | Err e => e)

      val () = section "keywords apply together"

      val () = checkErrors ("type beside not", ["|expected number"],
                            "{\"type\":\"integer\",\"not\":{\"const\":0}}", "\"x\"")
      val () = checkErrors ("not beside type", ["|not: sub-schema matched"],
                            "{\"type\":\"integer\",\"not\":{\"const\":0}}", "0")
      val () = checkErrors ("both hold", [],
                            "{\"type\":\"integer\",\"not\":{\"const\":0}}", "1")
      val () = checkErrors ("type beside enum", ["|expected string"],
                            "{\"enum\":[1,\"a\"],\"type\":\"string\"}", "1")
      val () = checkErrors ("allOf beside anyOf",
                            ["|minimum: 3", "|anyOf: no sub-schema matched"],
                            "{\"anyOf\":[{\"const\":5}],\"allOf\":[{\"minimum\":3}]}", "2")
      val refSiblings =
          "{\"$defs\":{\"a\":{\"type\":\"integer\"}},\"$ref\":\"#/$defs/a\",\"minimum\":5}"
      val () = checkErrors ("$ref siblings apply", ["|minimum: 5"], refSiblings, "1")
      val () = checkErrors ("$ref applies too", ["|expected number"], refSiblings, "\"x\"")

      val () = section "type arrays and type-less keywords"

      val nullable = "{\"type\":[\"string\",\"null\"],\"minLength\":2}"
      val () = checkErrors ("type array rejects", ["|anyOf: no sub-schema matched"],
                            nullable, "42")
      val () = checkErrors ("type array of one", ["|expected string"],
                            "{\"type\":[\"string\"]}", "42")
      val () = checkErrors ("type array accepts null", [], nullable, "null")
      val () = checkErrors ("type array keeps siblings", ["|minLength: 2 but got 1"],
                            nullable, "\"a\"")
      val () = checkRejected ("unknown type", "type: unknown type strng",
                              "{\"type\":\"strng\"}")
      val () = checkRejected ("type of the wrong kind",
                              "type: expected a string or an array", "{\"type\":5}")
      val () = checkRejected ("empty type array", "type: empty array", "{\"type\":[]}")
      val () = checkErrors ("minimum ignores a string", [], "{\"minimum\":5}", "\"abc\"")
      val () = checkErrors ("minimum still applies to numbers", ["|minimum: 5"],
                            "{\"minimum\":5}", "4")
      val () = checkErrors ("maxLength ignores a number", [], "{\"maxLength\":0}", "7")
      val () = checkErrors ("maxItems ignores an object", [], "{\"maxItems\":0}", "{\"a\":1}")
      val () = checkErrors ("properties ignores a number", [], "{\"properties\":{}}", "5")
      val () = checkErrors ("two type-less groups", ["|maxLength: 1 but got 2"],
                            "{\"minimum\":5,\"maxLength\":1}", "\"ab\"")
      val () = checkErrors ("type-less keywords report the inner error",
                            ["/a/b|minimum: 5"],
                            "{\"properties\":{\"a\":{\"properties\":{\"b\":{\"minimum\":5}}}}}",
                            "{\"a\":{\"b\":4}}")

      val () = section "pattern: ECMA-262 search"

      fun checkPattern (name, expected, pat, s) =
          checkBool name
            (expected, case Schema.fromJson (JObj [("pattern", JStr pat)]) of
                           Ok sch => null (Schema.validate sch (JStr s))
                         | Err e => raise Fail e)
      val () = checkPattern ("anchored match", true, "^[a-z]+$", "abc")
      val () = checkPattern ("anchored mismatch", false, "^[a-z]+$", "ab1")
      val () = checkPattern ("anchors in alternatives", true, "^x|c$", "abc")
      val () = checkPattern ("anchors in alternatives, neither", false, "^x|c$", "axcb")
      val () = checkPattern ("repeated anchor", true, "^(^a|b)", "ab")
      val () = checkPattern ("class escapes", true, "^\\d{2}-\\w+\\s?$", "07-a_9 ")
      val () = checkPattern ("\\d is not the letter d", false, "\\d", "d")
      val () = checkPattern ("escape inside a class", true, "^[\\d\\-\\]^]+$", "1-]^")
      val () = checkPattern ("negated class", false, "[^\\w]", "a_1")
      val () = checkPattern ("escaped dot", false, "^a\\.b$", "axb")
      val () = checkPattern ("dot is one code point", true, "^.$", "\195\169")
      val () = checkPattern ("class of non-ASCII letters", true,
                             "^[\195\160-\195\191]$", "\195\169")
      val () = checkPattern ("\\u escape", true, "^\\u00e9$", "\195\169")
      val () = checkPattern ("group and lazy quantifier", true, "^(?:ab)+?$", "abab")
      val () = checkPattern ("bounded quantifier", false, "^a{2,3}$", "aaaa")
      fun checkBadPattern (name, expected, pat) =
          checkString name
            (expected, case Schema.fromJson (JObj [("pattern", JStr pat)]) of
                           Ok _ => "Ok"
                         | Err e => e)
      val () = checkBadPattern ("malformed pattern", "pattern: missing )", "(")
      val () = checkBadPattern ("lookahead is reported",
                                "pattern: unsupported group (?", "(?=a)")
      val () = checkBadPattern ("word boundary is reported",
                                "pattern: unsupported escape \\b", "\\bfoo")

      val () = section "$ref resolution"

      val tree =
          "{\"required\":[\"v\"],\"properties\":{\"kids\":{\"items\":{\"$ref\":\"#\"}}}}"
      val () = checkErrors ("recursive # valid", [], tree,
                            "{\"v\":1,\"kids\":[{\"v\":2,\"kids\":[]}]}")
      val () = checkErrors ("recursive # invalid",
                            ["/kids/1/kids/0|missing required property: v"], tree,
                            "{\"v\":1,\"kids\":[{\"v\":2},{\"v\":3,\"kids\":[{}]}]}")
      val () = checkErrors ("pointer to a property", ["/y|expected string"],
                            "{\"properties\":{\"x\":{\"type\":\"string\"},\"y\":{\"$ref\":\"#/properties/x\"}}}",
                            "{\"y\":1}")
      val () = checkErrors ("pointer escapes", ["|expected string"],
                            "{\"$defs\":{\"a/b~c d\":{\"type\":\"string\"}},\"$ref\":\"#/$defs/a~1b~0c%20d\"}",
                            "1")
      val () = checkErrors ("pointer into an array", ["/a|expected string"],
                            "{\"allOf\":[true,{\"properties\":{\"b\":{\"type\":\"string\"}}}],\"properties\":{\"a\":{\"$ref\":\"#/allOf/1/properties/b\"}}}",
                            "{\"a\":1}")
      val () = checkErrors ("same name in nested $defs", ["|expected string"],
                            "{\"$defs\":{\"A\":{\"type\":\"string\"},\"B\":{\"$defs\":{\"A\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/A\"}},\"$ref\":\"#/$defs/B\"}",
                            "1")
      val () = checkRejected ("bare name is not a reference", "unresolved $ref: Foo",
                              "{\"$defs\":{\"Foo\":{\"type\":\"string\"}},\"$ref\":\"Foo\"}")
      val () = checkRejected ("unresolved $ref under not",
                              "unresolved $ref: #/$defs/missing",
                              "{\"not\":{\"$ref\":\"#/$defs/missing\"}}")
      val () = checkErrors ("$ref inside const is data", [],
                            "{\"const\":{\"$ref\":\"nope\"}}", "{\"$ref\":\"nope\"}")
      val () = checkRejected ("self-reference", "cyclic $ref: #/$defs/a",
                              "{\"$defs\":{\"a\":{\"$ref\":\"#/$defs/a\"}},\"$ref\":\"#/$defs/a\"}")
      val () = checkRejected ("cycle through a combinator", "cyclic $ref: #",
                              "{\"allOf\":[{\"$ref\":\"#\"}]}")
      val () = checkErrors ("$def named like a reference", ["|expected string"],
                            "{\"$defs\":{\"a\":{\"type\":\"string\"},\"#/$defs/a\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/a\"}",
                            "null")
      val () = checkInt "hand-built reference by bare name"
                 (0, List.length
                       (Schema.validate
                          (SAllOf [SDefs [("a", SNull)], SRef "a"]) JNull))
      val () = checkInt "hand-built cycle ends"
                 (1, List.length
                       (Schema.validate
                          (SAllOf [SDefs [("a", SRef "#/$defs/a")],
                                   SRef "#/$defs/a"]) JNull))

      val () = section "equality and numbers"

      val () = checkErrors ("const ignores member order", [],
                            "{\"const\":{\"a\":1,\"b\":[{\"c\":2,\"d\":3}]}}",
                            "{\"b\":[{\"d\":3,\"c\":2}],\"a\":1}")
      val () = checkErrors ("enum ignores member order", [],
                            "{\"enum\":[{\"a\":1,\"b\":2}]}", "{\"b\":2,\"a\":1}")
      val () = checkErrors ("const with a missing member", ["|const mismatch"],
                            "{\"const\":{\"a\":1,\"b\":2}}", "{\"a\":1}")
      val () = checkErrors ("const with an extra member", ["|const mismatch"],
                            "{\"const\":{\"a\":1}}", "{\"a\":1,\"b\":2}")
      val () = checkErrors ("array order still matters", ["|const mismatch"],
                            "{\"const\":[1,2]}", "[2,1]")
      val () = checkErrors ("1.0 is an integer", [], "{\"type\":\"integer\"}", "1.0")
      val () = checkErrors ("1e2 is an integer", [], "{\"type\":\"integer\"}", "1e2")
      val () = checkErrors ("1e300 is an integer", [], "{\"type\":\"integer\"}", "1e300")
      val () = checkErrors ("1.5 is not", ["|expected integer"],
                            "{\"type\":\"integer\"}", "1.5")
      val () = checkErrors ("bound above 2^53", ["|maximum: 9007199254740992"],
                            "{\"type\":\"integer\",\"maximum\":9007199254740992}",
                            "9007199254740993")
      val odd = "{\"maximum\":9007199254740993}"   (* 2^53 + 1: no such real *)
      val () = checkErrors ("bound no real equals, at it", [], odd, "9007199254740993")
      val () = checkErrors ("bound no real equals, past it",
                            ["|maximum: 9007199254740993"], odd, "9007199254740994")
      val () = checkErrors ("type beside a bound no real equals", ["|expected integer"],
                            "{\"type\":\"integer\",\"maximum\":9007199254740993}", "0.5")
      val int64 =
          "{\"type\":\"integer\",\"minimum\":-9223372036854775808,\"maximum\":9223372036854775807}"
      val () = checkErrors ("int64 maximum", [], int64, "9223372036854775807")
      val () = checkErrors ("past the int64 maximum", ["|maximum: 9223372036854775807"],
                            int64, "9223372036854775808")
      val () = checkErrors ("int64 minimum", [], int64, "-9223372036854775808")
      val () = checkErrors ("past the int64 minimum", ["|minimum: -9223372036854775808"],
                            int64, "-9223372036854775809")
      val () = checkErrors ("exclusive bound no real equals",
                            ["|exclusiveMinimum: 9007199254740993"],
                            "{\"exclusiveMinimum\":9007199254740993}", "9007199254740993")
      val () = checkBool "a bound no real equals stays in the SNumber"
                 (true, case Schema.fromJson (parseJsonStr int64) of
                            Ok (SAllOf [SNumber {maximum = SOME m, ...}, SDefs _]) =>
                              Real.abs (m / 9.223372036854E18 - 1.0) < 1E~6
                          | _ => false)
      val () = checkErrors ("integer const is not the nearest real", ["|const mismatch"],
                            "{\"const\":9007199254740993}", "9007199254740992.0")
      val () = checkErrors ("integer const equals a real", [], "{\"const\":2}", "2.0")
      val () = checkErrors ("negative bound", ["|minimum: -1"],
                            "{\"type\":\"number\",\"minimum\":-1}", "-2")
      val () = checkErrors ("small bound", ["|minimum: 1e-7"],
                            "{\"type\":\"number\",\"minimum\":0.0000001}", "0")
      val () = checkErrors ("fractional bound", ["|maximum: -0.1"],
                            "{\"maximum\":-0.1}", "0")

      (* Poly/ML 5.9.2 converts odd integers from 2^52 to 2^53 off by one, and
         reads some decimals of powers of two as half their value. *)
      val () = checkErrors ("largest safe integer as a bound", ["|maximum: 9007199254740991"],
                            "{\"maximum\":9007199254740991.0}", "9007199254740993")
      val () = checkErrors ("integer equal to a large real", [],
                            "{\"const\":9007199254740991.0}", "9007199254740991")
      val () = checkStringList "bound that is a power of two"
                 (["|minimum: 2.220446049250313e-16"],
                  case Schema.fromJson (JObj [("minimum", JReal (Math.pow (2.0, ~52.0)))]) of
                      Ok sch => List.map (fn {path, message} => path ^ "|" ^ message)
                                         (Schema.validate sch (JInt 0))
                    | Err e => [e])

      val () = section "lengths and counts"

      val () = checkStringList "maxLength counts code points"
                 ([], messagesOf ("{\"type\":\"string\",\"maxLength\":1}", JStr "\195\169"))
      val () = checkStringList "minLength counts code points"
                 (["|minLength: 2 but got 1"],
                  messagesOf ("{\"type\":\"string\",\"minLength\":2}",
                              JStr "\240\159\152\128"))
      val () = checkErrors ("huge real count", ["|minItems: 2147483647 but got 0"],
                            "{\"type\":\"array\",\"minItems\":1e30}", "[]")
      val () = checkErrors ("count past 2^31", ["|minItems: 2147483647 but got 0"],
                            "{\"type\":\"array\",\"minItems\":3000000000}", "[]")
      val () = checkErrors ("count past 2^63", [],
                            "{\"type\":\"array\",\"maxItems\":30000000000000000000}", "[1]")
      val () = checkRejected ("negative count",
                              "maxItems: expected a non-negative integer",
                              "{\"type\":\"array\",\"maxItems\":-1}")
      val () = checkRejected ("fractional count",
                              "minLength: expected a non-negative integer",
                              "{\"type\":\"string\",\"minLength\":1.5}")
    in
      ()
    end
end
