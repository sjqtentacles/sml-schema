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
      val () = checkInvalid ("pattern rejects digits",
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
    in
      ()
    end
end
