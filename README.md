# sml-schema

[![CI](https://github.com/sjqtentacles/sml-schema/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-schema/actions/workflows/ci.yml)

JSON Schema (draft 2020-12) parser and validator for Standard ML. Provides a
typed SML abstract syntax tree mirroring the JSON Schema keywords, a parser
that converts a `Json.json` value into a `schema`, and a validator that
checks an instance against a schema, producing a list of structural errors.

Part of the `sjqtentacles` monorepo of SML libraries. It depends on
[`sml-json`](https://github.com/sjqtentacles/sml-json) (vendored, for the JSON
AST and parser) and [`sml-rederiv`](https://github.com/sjqtentacles/sml-rederiv)
(vendored, for the `pattern` keyword's regex matching).

> **Warning: `pattern` is a search, not a whole-string match.** As JSON Schema
> requires, `{"pattern": "[a-z]+"}` accepts `"ab1"`, because part of the string
> matches. Earlier versions of this library compared the whole string, so a
> schema written for them now accepts more. To match the whole string, write
> `^(?:...)$`, here `^[a-z]+$` (which earlier versions could not match).

## Features

- **Schema ADT** -- `SObject`, `SArray`, `SString`, `SNumber`, `SBool`,
  `SNull`, `SRef`, `SAllOf`, `SAnyOf`, `SOneOf`, `SNot`, `SDefs`, `STrue`,
  `SConst`, `SEnum` mirroring the draft 2020-12 keywords. The
  keywords of one schema object all apply: the parser joins them with `SAllOf`.
- **Parser** -- `fromJson : Json.json -> schema result` walks a JSON value and
  builds the typed schema tree. Unknown keywords are ignored (draft 2020-12
  permits vendor extensions); malformed keyword values cause an `Err`, as do
  unknown types, malformed patterns and unresolvable or cyclic `$ref`s.
- **References** -- a `$ref` is `#` or `#` followed by a JSON Pointer into the
  same document, such as `#/$defs/Foo` or `#/properties/x`.
- **Patterns** -- `pattern` is an ECMA-262 regular expression matched anywhere
  in the string; anchor it with `^` and `$`. Lookaround, backreferences, `\b`,
  `\B` and `\p` are not supported and cause an `Err`.
- **Validator** -- `validate : schema -> Json.json -> error list` checks an
  instance against a schema. Each error carries a JSON-Pointer-style `path`
  and a `message`. An empty list means the instance is valid.
- **Keyword coverage** -- `type`, `properties`, `required`,
  `additionalProperties`, `items`, `prefixItems`, `minItems`, `maxItems`,
  `minimum`, `maximum`, `exclusiveMinimum`, `exclusiveMaximum`, `minLength`,
  `maxLength`, `pattern` (via sml-rederiv), `enum`, `const`, `allOf`,
  `anyOf`, `oneOf`, `not`, `$ref`, `$defs`.

## Status

Working and tested. The parser and validator cover all the keywords listed
above, exercised by a test suite of 154 assertions spanning type validation,
object/array constraints, numeric bounds, pattern matching, enum/const,
combinators, local `$ref`/`$defs` resolution, and large integers. Integer
JSON values carry an arbitrary-precision `IntInf.int` (via the vendored
`sml-json`), so a value past 2^31 validates losslessly and identically under
MLton (32-bit default `int`) and Poly/ML (63-bit `int`) -- both fixed-width;
only `IntInf` is arbitrary precision.

## Portability

Pure Standard ML using only the Basis library (plus the vendored `sml-json`
and `sml-rederiv`) -- no FFI, no threads. Verified on **MLton** and
**Poly/ML**, with identical, deterministic output across both.

## Building and testing

```sh
make test        # build + run the suite under MLton (default)
make test-poly   # run the suite under Poly/ML
make all-tests   # run under both
make clean
```

## Usage

```sml
(* Parse a schema from a JSON string. *)
val schemaJson = Json.parseJson
  "{\"type\":\"object\",\"properties\":{\"name\":{\"type\":\"string\"}},\"required\":[\"name\"]}"
val schema = case schemaJson of
    CharParsec.Ok v => (case Schema.fromJson v of
                            Schema.Ok s => s
                          | Schema.Err e => raise Fail e)
  | CharParsec.Err e => raise Fail (CharParsec.errorToString e)

(* Validate an instance. *)
val instance = Json.parseJson "{\"name\":\"Alice\"}"
val errors = case instance of
    CharParsec.Ok v => Schema.validate (schema, v)
  | CharParsec.Err e => raise Fail (CharParsec.errorToString e)
(* errors = [] -- valid *)

val badInstance = Json.parseJson "{\"age\":30}"
val badErrors = case badInstance of
    CharParsec.Ok v => Schema.validate (schema, v)
  | CharParsec.Err e => raise Fail (CharParsec.errorToString e)
(* badErrors = [{path = "", message = "missing required property: name"}] *)
```

## Example

`make example` builds and runs [`examples/demo.sml`](examples/demo.sml), which
parses a "person" JSON Schema (`properties`/`required`/
`additionalProperties`/`minimum`/`maximum`/`pattern`) and validates several
JSON instances against it, then validates a standalone numeric schema
(output is byte-identical under MLton and Poly/ML):

```
schema: validating instances against a "person" object schema
  valid person: OK
  missing required "age": FAIL -  missing required property: age
  age above maximum: FAIL - /age maximum: 150
  empty name (minLength): FAIL - /name minLength: 1 but got 0
  unlisted property: FAIL - /extra not: sub-schema matched
  malformed email (pattern): FAIL - /email pattern: "[a-z]+@[a-z]+" did not match

schema: a numeric-only schema (0 <= x <= 100), validated standalone
  50 in range: OK
  -1 below minimum: FAIL
  101 above maximum: FAIL
```

## API summary

| Function | Description |
| --- | --- |
| `Schema.schema` | The JSON Schema ADT (SObject, SArray, SString, ...). |
| `Schema.fromJson : Json.json -> schema result` | Parse a JSON value as a schema. |
| `Schema.validate : schema -> Json.json -> error list` | Validate an instance; empty list = valid. |
| `Schema.error` | `{path: string, message: string}`. |

## Dependencies

- [`sml-json`](https://github.com/sjqtentacles/sml-json) (vendored, which
  vendors `sml-parsec`) -- JSON AST and parser.
- [`sml-rederiv`](https://github.com/sjqtentacles/sml-rederiv) (vendored) --
  Brzozowski-derivative regex engine for the `pattern` keyword.

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-schema
smlpkg sync
```

Then reference the library basis from your own `.mlb`:

```
lib/github.com/sjqtentacles/sml-schema/sml-schema.mlb
```

For Poly/ML, `use` the sources listed in `sources.mlb` in order (the vendored
`sml-json` and `sml-rederiv` first, then `schema.sig` and `schema.sml`).

## License

MIT. See [LICENSE](LICENSE).
