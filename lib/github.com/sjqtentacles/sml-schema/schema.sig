(* schema.sig

   JSON Schema (draft 2020-12) parser and validator over sml-json.

   This module provides a typed SML abstract syntax tree mirroring the
   JSON Schema keywords, a parser that converts a `Json.json` value into a
   `schema`, and a validator that checks a `Json.json` instance against a
   `schema`, producing a list of structural errors.

   Schema ADT
   ----------
   The `schema` datatype covers the keywords exercised by the test suite
   and the common cases of draft 2020-12:

     - `SObject` -- `{type: "object", properties: ..., required: ...,
        additionalProperties: ..., ...}`
     - `SArray` -- `{type: "array", items: ..., prefixItems: ...,
        minItems: ..., maxItems: ...}`
     - `SString` -- `{type: "string", minLength: ..., maxLength: ...,
        pattern: ...}`
     - `SNumber` -- `{type: "number", minimum: ..., maximum: ...,
        exclusiveMinimum: ..., exclusiveMaximum: ...}`
     - `SBool`, `SNull` -- `{type: "boolean"}` / `{type: "null"}`
     - `SRef` -- `{"$ref": "#/$defs/..."}` (local reference resolution)
     - `SAllOf`, `SAnyOf`, `SOneOf`, `SNot` -- combinators
     - `SDefs` -- `{"$defs": {...}}` (named sub-schemas for $ref)
     - `SType` -- `{type: ["string", "null"]}`
     - `SIfType` -- keywords written without the matching `type`: they apply
        to instances of that type and accept every other instance
     - `SIntBounds` -- integer bounds that no `real` represents exactly;
        ignores non-numbers

   All keywords of a schema object apply together: when they need more than
   one of these constructors, the parser conjoins the parts with `SAllOf`.
   `SObject`, `SArray`, `SString` and `SNumber` themselves reject an instance
   of another type.

   Each constructor carries the relevant keyword fields as a record. Fields
   not present in the source schema default to "no constraint" (e.g.
   `minLength = 0`, `additionalProperties = true`).

   Parser
   ------
   `fromJson` walks a `Json.json` value and builds a `schema`. Unknown
   keywords are ignored (draft 2020-12 permits vendor extensions). Malformed
   keyword values (e.g. a non-integer `minLength`) cause an `Err`, and so do
   an unknown `type`, a malformed or unsupported `pattern`, and a `$ref` that
   is unresolvable or cyclic.

   A `$ref` is `#` or `#` and a JSON Pointer (RFC 6901) into the same
   document. A schema with references parses to `SAllOf [SDefs table, s]`,
   where `table` maps the text of each reference to its target.

   `pattern` is an ECMA-262 regular expression, searched for anywhere in the
   string (use `^` and `$` to anchor it). Lookaround, backreferences, `\b`,
   `\B` and `\p` are not supported.

   Validator
   ---------
   `validate` checks an instance against a schema and returns a list of
   errors, each `{path, message}`. The path is a JSON Pointer-ish string
   (e.g. `/foo/0/bar` for `instance.foo[0].bar`). An empty list means the
   instance is valid. It raises `Schema` only for a hand-built `SString` with
   a bad `pattern`.

   Keyword coverage
   ----------------
   `type`, `properties`, `required`, `additionalProperties`, `items`,
   `prefixItems`, `minItems`, `maxItems`, `minimum`, `maximum`,
   `exclusiveMinimum`, `exclusiveMaximum`, `minLength`, `maxLength`,
   `pattern` (via sml-rederiv), `enum`, `const`, `allOf`, `anyOf`, `oneOf`,
   `not`, `$ref`, `$defs`. *)

signature SCHEMA =
sig
  (* A schema value. The `integer` type is a subtype of `number`: a JSON
     number with a zero fractional part (`1`, `1.0`, `1e2`) matches
     `integer`. *)
  datatype schema =
      SObject of { properties : (string * schema) list
                 , required : string list
                 , additionalProperties : schema option  (* NONE = allowed *)
                 }
    | SArray of { items : schema option            (* applies to all elements *)
                , prefixItems : schema list          (* positional, in order *)
                , minItems : int
                , maxItems : int                     (* ~1 = no max *)
                }
    | SString of { minLength : int
                 , maxLength : int                   (* ~1 = no max *)
                 , pattern : string option           (* ECMA-262, unanchored *)
                 }
    | SNumber of { minimum : real option
                 , maximum : real option
                 , exclusiveMinimum : real option
                 , exclusiveMaximum : real option
                 , integerOnly : bool                (* type: "integer" *)
                 }
    | SBool
    | SNull
    | SRef of string                              (* "#", "#/$defs/Foo", ... *)
    | SAllOf of schema list
    | SAnyOf of schema list
    | SOneOf of schema list
    | SNot of schema
    | SDefs of (string * schema) list             (* $defs table *)
    | STrue                                       (* {} -- accepts anything *)
    | SConst of Json.json                         (* const *)
    | SEnum of Json.json list                     (* enum *)
    | SType of string list                        (* type: ["string", ...] *)
    | SIfType of string * schema                  (* only for this type *)
    | SIntBounds of { minimum : IntInf.int option (* bounds no real equals *)
                    , maximum : IntInf.int option
                    , exclusiveMinimum : IntInf.int option
                    , exclusiveMaximum : IntInf.int option
                    }

  (* A validation error: the path into the instance (JSON Pointer style)
     and a human-readable message. *)
  type error = {path : string, message : string}

  exception Schema of string

  datatype 'a result = Ok of 'a | Err of string

  (* ---- Parser ---- *)

  (* Parse a `Json.json` value as a JSON Schema. Unknown keywords are
     ignored. Returns `Err msg` on malformed keyword values. *)
  val fromJson : Json.json -> schema result

  (* ---- Validator ---- *)

  (* Validate a JSON instance against a schema. Returns the list of errors
     (empty iff the instance is valid). Each error carries a path into the
     instance (JSON Pointer style, e.g. `/foo/0`) and a message. *)
  val validate : schema -> Json.json -> error list
end
