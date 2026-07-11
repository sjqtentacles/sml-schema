(* demo.sml - parses a JSON Schema (draft 2020-12) describing a "person"
   object, then validates several JSON instances against it, exercising
   fromJson, validate, required/properties, additionalProperties, numeric
   minimum/maximum, and pattern (via sml-rederiv). Deterministic: every
   schema/instance below is a literal string. *)

structure J = Json
structure Sch = Schema

fun parseJsonStr s =
    case J.parseJson s of
        CharParsec.Ok v => v
      | CharParsec.Err e => raise Fail ("JSON parse error: " ^ CharParsec.errorToString e)

fun parseSchema s =
    case Sch.fromJson (parseJsonStr s) of
        Sch.Ok sch => sch
      | Sch.Err e => raise Fail ("schema parse error: " ^ e)

(* A "person" schema: name (non-empty string), age (integer 0..150), an
   email-shaped string, "name" and "age" required, no extra properties. *)
val personSchema =
    parseSchema
      ("{\"type\":\"object\"," ^
       "\"properties\":{" ^
         "\"name\":{\"type\":\"string\",\"minLength\":1}," ^
         "\"age\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":150}," ^
         "\"email\":{\"type\":\"string\",\"pattern\":\"[a-z]+@[a-z]+\"}" ^
       "}," ^
       "\"required\":[\"name\",\"age\"]," ^
       "\"additionalProperties\":false}")

fun report (label, instText) =
    let
      val errs = Sch.validate personSchema (parseJsonStr instText)
    in
      case errs of
          [] => print ("  " ^ label ^ ": OK\n")
        | _ =>
            print ("  " ^ label ^ ": FAIL - "
                   ^ String.concatWith "; "
                       (List.map (fn {path, message} => path ^ " " ^ message) errs)
                   ^ "\n")
    end

val () = print "schema: validating instances against a \"person\" object schema\n"
val () = report ("valid person", "{\"name\":\"alice\",\"age\":30,\"email\":\"alice@example\"}")
val () = report ("missing required \"age\"", "{\"name\":\"bob\"}")
val () = report ("age above maximum", "{\"name\":\"carol\",\"age\":200}")
val () = report ("empty name (minLength)", "{\"name\":\"\",\"age\":10}")
val () = report ("unlisted property", "{\"name\":\"dave\",\"age\":25,\"extra\":true}")
val () = report ("malformed email (pattern)", "{\"name\":\"eve\",\"age\":22,\"email\":\"not-an-email\"}")

val () = print "\nschema: a numeric-only schema (0 <= x <= 100), validated standalone\n"
val boundedNum = parseSchema "{\"type\":\"number\",\"minimum\":0,\"maximum\":100}"
val () =
    List.app
      (fn (label, s) =>
          print ("  " ^ label ^ ": "
                 ^ (if null (Sch.validate boundedNum (parseJsonStr s)) then "OK" else "FAIL")
                 ^ "\n"))
      [("50 in range", "50"), ("-1 below minimum", "-1"), ("101 above maximum", "101")]
