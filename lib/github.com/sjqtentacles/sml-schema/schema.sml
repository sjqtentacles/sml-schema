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

  (* Coerce a JSON value to an int, or raise Fail. A JInt now carries an
     arbitrary-precision IntInf.int (any size), so narrow it to a machine int
     for the count/length fields it feeds (minItems, maxLength, ...); a value
     past this compiler's Int range is out of range for such a constraint and
     raises, matching the local "raise Fail on bad input" style. *)
  fun asInt v =
      case v of
          JInt n =>
            (IntInf.toInt n
             handle Overflow => raise Fail "integer out of range")
        | JReal r =>
            if Real.== (r, Real.fromInt (Real.round r))
            then Real.round r
            else raise Fail "expected an integer"
        | _ => raise Fail "expected a number"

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
   * Parser
   * ====================================================================== *)

  (* Parse a schema from a JSON value. The `defs` parameter accumulates any
     `$defs` table found at the current level so callers can resolve `$ref`
     pointers during validation. Here we just parse the schema tree; $ref
     resolution happens at validation time. *)
  fun fromJson v =
      Ok (parseSchema v)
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

  (* Parse an object schema by inspecting keywords. If $defs is present
     alongside other keywords, wrap the result in SAllOf [SDefs ..., result]
     so the defs are available for $ref resolution during validation. *)
  and parseObjectSchema kvs =
      let
        val defsOpt = lookup (kvs, "$defs")
        fun wrap s =
            case defsOpt of
                SOME dv =>
                  let val defKvs = asObject dv
                  in SAllOf [SDefs (List.map (fn (k, v') =>
                                                (k, parseSchema v')) defKvs),
                             s]
                  end
              | NONE => s
        val refOpt = lookup (kvs, "$ref")
      in
        case refOpt of
            SOME v => wrap (SRef (asString v))
          | NONE => wrap (parseKeywords kvs)
      end

  (* Parse the non-$ref keywords of an object schema. *)
  and parseKeywords kvs =
      let
        val typeOpt = lookup (kvs, "type")
        fun has key = Option.isSome (lookup (kvs, key))
      in
        if has "enum" then
          SEnum (asArray (valOf (lookup (kvs, "enum"))))
        else if has "const" then
          SConst (valOf (lookup (kvs, "const")))
        else if has "allOf" then
          SAllOf (List.map parseSchema (asArray (valOf (lookup (kvs, "allOf")))))
        else if has "anyOf" then
          SAnyOf (List.map parseSchema (asArray (valOf (lookup (kvs, "anyOf")))))
        else if has "oneOf" then
          SOneOf (List.map parseSchema (asArray (valOf (lookup (kvs, "oneOf")))))
        else if has "not" then
          SNot (parseSchema (valOf (lookup (kvs, "not"))))
        else
          (case typeOpt of
               SOME (JStr "object") => parseObjectSchema' kvs
             | SOME (JStr "array") => parseArraySchema kvs
             | SOME (JStr "string") => parseStringSchema kvs
             | SOME (JStr "number") => parseNumberSchema (kvs, false)
             | SOME (JStr "integer") => parseNumberSchema (kvs, true)
             | SOME (JStr "boolean") => SBool
             | SOME (JStr "null") => SNull
             | SOME _ => STrue   (* unknown type: lenient *)
             | NONE =>
                 if has "minimum" orelse has "maximum"
                    orelse has "exclusiveMinimum" orelse has "exclusiveMaximum"
                 then parseNumberSchema (kvs, false)
                 else if has "minLength" orelse has "maxLength" orelse has "pattern"
                 then parseStringSchema kvs
                 else if has "items" orelse has "prefixItems"
                    orelse has "minItems" orelse has "maxItems"
                 then parseArraySchema kvs
                 else if has "properties" orelse has "required"
                    orelse has "additionalProperties"
                 then parseObjectSchema' kvs
                 else STrue)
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
                SOME v => asInt v
              | NONE => 0
        val maxItems =
            case lookup (kvs, "maxItems") of
                SOME v => asInt v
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
                SOME v => asInt v
              | NONE => 0
        val maxLength =
            case lookup (kvs, "maxLength") of
                SOME v => asInt v
              | NONE => ~1
        val pattern =
            case lookup (kvs, "pattern") of
                SOME v => SOME (asString v)
              | NONE => NONE
      in
        SString { minLength = minLength
                , maxLength = maxLength
                , pattern = pattern
                }
      end

  and parseNumberSchema (kvs, integerOnly) =
      let
        val minimum =
            case lookup (kvs, "minimum") of
                SOME v => SOME (asReal v)
              | NONE => NONE
        val maximum =
            case lookup (kvs, "maximum") of
                SOME v => SOME (asReal v)
              | NONE => NONE
        val exclusiveMinimum =
            case lookup (kvs, "exclusiveMinimum") of
                SOME v => SOME (asReal v)
              | NONE => NONE
        val exclusiveMaximum =
            case lookup (kvs, "exclusiveMaximum") of
                SOME v => SOME (asReal v)
              | NONE => NONE
      in
        SNumber { minimum = minimum
                , maximum = maximum
                , exclusiveMinimum = exclusiveMinimum
                , exclusiveMaximum = exclusiveMaximum
                , integerOnly = integerOnly
                }
      end

  (* ======================================================================
   * Validator
   * ====================================================================== *)

  (* Structural JSON equality (for const/enum). JReal compared with tolerance. *)
  fun jsonEq (a, b) =
      case (a, b) of
          (JNull, JNull) => true
        | (JBool x, JBool y) => x = y
        | (JInt x, JInt y) => x = y   (* IntInf eqtype: exact, any size *)
        | (JReal x, JReal y) => Real.== (x, y)
        | (JInt x, JReal y) => Real.== (Real.fromLargeInt x, y)
        | (JReal x, JInt y) => Real.== (x, Real.fromLargeInt y)
        | (JStr x, JStr y) => x = y
        | (JArr xs, JArr ys) =>
            length xs = length ys andalso ListPair.all jsonEq (xs, ys)
        | (JObj xs, JObj ys) =>
            length xs = length ys andalso
            ListPair.all (fn ((k1, v1), (k2, v2)) =>
                            k1 = k2 andalso jsonEq (v1, v2)) (xs, ys)
        | _ => false

  (* JSON type name of a value. *)
  fun typeName v =
      case v of
          JNull => "null"
        | JBool _ => "boolean"
        | JInt _ => "integer"
        | JReal _ => "number"
        | JStr _ => "string"
        | JArr _ => "array"
        | JObj _ => "object"

  (* Is a JSON number an integer? *)
  fun isInteger v =
      case v of
          JInt _ => true
        | JReal r => Real.== (r, Real.fromInt (Real.round r))
        | _ => false

  (* Format a bound value (from `minimum`/`maximum`/etc) for an error
     message. `Real.toString` is deliberately NOT used here: its output
     differs between MLton and Poly/ML (e.g. "150" vs "150.0"), which would
     make validation error messages non-deterministic across compilers.
     Instead: fix six fractional digits, then trim trailing fractional
     zeros (and a bare trailing '.') so whole numbers print as "150" and
     e.g. 0.1 prints as "0.1" on both compilers. Negative zero is folded to
     zero first so it never prints as "-0". *)
  fun fmtBound m =
      let
        val m = if Real.== (m, 0.0) then 0.0 else m
        val s = Real.fmt (StringCvt.FIX (SOME 6)) m
        val n = String.size s
        fun lastKeep i =
            if i <= 0 then 0
            else if String.sub (s, i) = #"0" then lastKeep (i - 1)
            else if String.sub (s, i) = #"." then i - 1
            else i
      in String.substring (s, 0, lastKeep (n - 1) + 1) end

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

        (* Resolve a $ref pointer like "#/$defs/Foo" to a schema from defs. *)
        fun resolveRef refStr =
            let
              (* Strip the leading "#/$defs/" prefix. *)
              val name =
                  if String.size refStr >= 8 andalso
                     String.substring (refStr, 0, 8) = "#/$defs/"
                  then String.extract (refStr, 8, NONE)
                  else refStr
            in
              case List.find (fn (k, _) => k = name) defs of
                  SOME (_, s) => SOME s
                | NONE => NONE
            end

        (* Main validation loop. `path` is the JSON Pointer prefix. *)
        fun go (path, s, instance) : error list =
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
                  (case resolveRef refStr of
                       SOME s' => go (path, s', instance)
                     | NONE => [{path = path,
                                 message = "unresolved $ref: " ^ refStr}])
              | SAllOf ss =>
                  List.concat (List.map (fn s' => go (path, s', instance)) ss)
              | SAnyOf ss =>
                  if List.exists (fn s' => null (go (path, s', instance))) ss
                  then []
                  else [{path = path,
                         message = "anyOf: no sub-schema matched"}]
              | SOneOf ss =>
                  let
                    val matches = List.filter (fn s' => null (go (path, s', instance))) ss
                  in
                    case List.length matches of
                        1 => []
                      | 0 => [{path = path,
                               message = "oneOf: no sub-schema matched"}]
                      | _ => [{path = path,
                               message = "oneOf: multiple sub-schemas matched"}]
                  end
              | SNot s' =>
                  if null (go (path, s', instance)) then
                    (* inner schema passed -> not fails *)
                    [{path = path, message = "not: sub-schema matched"}]
                  else
                    []  (* inner schema failed -> not passes *)
              | SDefs _ => []  (* $defs alone imposes no constraints *)
              | SObject {properties, required, additionalProperties} =>
                  validateObject (path, properties, required,
                                  additionalProperties, instance)
              | SArray {items, prefixItems, minItems, maxItems} =>
                  validateArray (path, items, prefixItems, minItems, maxItems,
                                 instance)
              | SString {minLength, maxLength, pattern} =>
                  validateString (path, minLength, maxLength, pattern, instance)
              | SNumber {minimum, maximum, exclusiveMinimum,
                         exclusiveMaximum, integerOnly} =>
                  validateNumber (path, minimum, maximum,
                                  exclusiveMinimum, exclusiveMaximum,
                                  integerOnly, instance)

        and validateObject (path, properties, required, additionalProperties, instance) =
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
                                     SOME v => go (path ^ "/" ^ key, sch, v)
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
                                       else go (path ^ "/" ^ key, sch, v))
                                   kvs)
                  in
                    reqErrs @ propErrors @ additionalErrors
                  end
              | _ => [{path = path, message = "expected object"}]

        and validateArray (path, items, prefixItems, minItems, maxItems, instance) =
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
                                go (path ^ "/" ^ Int.toString i, sch, v)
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
                                    go (path ^ "/" ^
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

        and validateString (path, minLength, maxLength, pattern, instance) =
            case instance of
                JStr s =>
                  let
                    val len = String.size s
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
                              if Rederiv.matchStr pat s
                              then []
                              else [{path = path,
                                     message = "pattern: \"" ^ pat ^
                                               "\" did not match"}]
                  in
                    minErr @ maxErr @ patErr
                  end
              | _ => [{path = path, message = "expected string"}]

        and validateNumber (path, minimum, maximum, exclusiveMinimum,
                            exclusiveMaximum, integerOnly, instance) =
            case instance of
                JInt _ =>
                  if integerOnly then checkNumBounds (path, minimum, maximum,
                                                      exclusiveMinimum,
                                                      exclusiveMaximum, instance)
                  else checkNumBounds (path, minimum, maximum,
                                       exclusiveMinimum, exclusiveMaximum, instance)
              | JReal _ =>
                  if integerOnly
                  then [{path = path, message = "expected integer"}]
                  else checkNumBounds (path, minimum, maximum,
                                       exclusiveMinimum, exclusiveMaximum, instance)
              | _ => [{path = path, message = "expected number"}]

        and checkNumBounds (path, minimum, maximum, exclusiveMinimum,
                            exclusiveMaximum, instance) =
          let
            val r = case instance of
                        JInt n => Real.fromLargeInt n  (* IntInf: any size *)
                      | JReal x => x
                      | _ => 0.0
            val minErr =
                case minimum of
                    NONE => []
                  | SOME m =>
                      if Real.< (r, m)
                      then [{path = path,
                             message = "minimum: " ^ fmtBound m}]
                      else []
            val maxErr =
                case maximum of
                    NONE => []
                  | SOME m =>
                      if Real.> (r, m)
                      then [{path = path,
                             message = "maximum: " ^ fmtBound m}]
                      else []
            val eminErr =
                case exclusiveMinimum of
                    NONE => []
                  | SOME m =>
                      if Real.<= (r, m)
                      then [{path = path,
                             message = "exclusiveMinimum: " ^ fmtBound m}]
                      else []
            val emaxErr =
                case exclusiveMaximum of
                    NONE => []
                  | SOME m =>
                      if Real.>= (r, m)
                      then [{path = path,
                             message = "exclusiveMaximum: " ^ fmtBound m}]
                      else []
          in
            minErr @ maxErr @ eminErr @ emaxErr
          end
      in
        go ("", schema, instance)
      end
end
