# sml-rederiv

[![CI](https://github.com/sjqtentacles/sml-rederiv/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-rederiv/actions/workflows/ci.yml)

A regular-expression engine for Standard ML built on **Brzozowski derivatives**.

The derivative of a regular expression `r` with respect to a character `c` is a
regular expression matching exactly the strings `w` such that `cw` matches `r`.
To match a whole string you just take one derivative per character and ask
whether the final expression is *nullable* (matches the empty string). No NFA/DFA
construction, no backtracking, no catastrophic blowup.

## Why derivatives

- **Simple.** Matching is `nullable (foldl derivative r input)`.
- **No backtracking blowup.** Patterns like `a*a*a*...a*b` that make naive
  backtracking engines explode exponentially are matched in linear time here.
- **Smart constructors** normalise expressions using the ACI laws of union
  (associativity, commutativity, idempotence) plus the obvious identities
  (`eps·r = r`, `{}·r = {}`, `r** = r*`, ...). This keeps the set of reachable
  derivatives finite and small — the key to staying linear.

## Supported syntax (`compile` / `matchStr`)

```
literals            a b c ...
.                   any single character
*  +  ?             zero-or-more, one-or-more, optional
{m} {m,} {m,n}      bounded repetition (exactly m / at least m / m to n)
|                   alternation
( )                 grouping
[abc]  [a-z]        character classes and ranges
[^...]              negated character class
\\c                 escape a metacharacter (e.g. \\* matches a literal *)
```

Bounded quantifiers desugar to the core combinators, so the same
normalisation applies: `r{m}` is `m` concatenated copies of `r`, `r{m,}` is
`m` copies followed by `r*`, and `r{m,n}` is `m` copies followed by `n-m`
copies of `r?`. A range with `m > n` (e.g. `a{2,1}`) raises `Syntax`.

A `{` that is **not** a well-formed quantifier (for example `{`, `{}`,
`{,}`, `{x,y}`) is treated as a **literal** `{` character — `compile "a{b"`
matches the string `"a{b"`.

> **Capture groups are intentionally not supported.** `( )` is grouping only.
> Capturing sub-matches is awkward to express under pure Brzozowski
> derivatives (the derivative throws away the positional information a capture
> would need), so the engine deliberately omits them.

## Search and replace

`matches` / `matchStr` are anchored (whole-string). For unanchored,
**leftmost-longest** searching and substitution there are:

```sml
val re = Rederiv.compile "a+"

(* find: leftmost match; among matches at the earliest start, the longest *)
Rederiv.find re "baaab"        (* SOME {start = 1, len = 3} *)
Rederiv.find re "bbbb"         (* NONE                      *)

(* findAll: non-overlapping leftmost-longest matches, left to right.
   A zero-length match advances by one so the scan always terminates. *)
Rederiv.findAll re "aabbaaa"   (* [{start=0,len=2}, {start=4,len=3}] *)

(* replace: substitute the FIRST match; the function gets the matched text *)
Rederiv.replace re (fn _ => "X") "aa b aa"          (* "X b aa" *)

(* replaceAll: substitute all non-overlapping matches (zero-length safe) *)
Rederiv.replaceAll (Rederiv.compile "[0-9]+")
                   (fn m => "<" ^ m ^ ">") "a12b345" (* "a<12>b<345>" *)

(* replaceStr: convenience for a fixed literal replacement *)
Rederiv.replaceStr re "X" "aa b aa"                  (* "X b X" *)
```

## Portability

Pure Standard ML using only the Basis library. Verified on:

- **MLton**
- **Poly/ML**

## Building and testing

```sh
make test        # build + run the suite under MLton (default)
make test-poly   # run the suite under Poly/ML
make all-tests   # run under both
make clean
```

## Installing with smlpkg

`sml-rederiv` follows the conventions of the
[`smlpkg`](https://github.com/diku-dk/smlpkg) package manager:

```sh
smlpkg add github.com/sjqtentacles/sml-rederiv
smlpkg sync
```

This downloads the library into `lib/github.com/sjqtentacles/sml-rederiv/`.
Reference it from your own `.mlb` with a relative path to `rederiv.mlb`:

```
lib/github.com/sjqtentacles/sml-rederiv/rederiv.mlb
```

For Poly/ML, `use` the sources in order:

```sml
use "lib/github.com/sjqtentacles/sml-rederiv/rederiv.sig";
use "lib/github.com/sjqtentacles/sml-rederiv/rederiv.sml";
```

## Usage

Compile a pattern and match strings:

```sml
val isInt = Rederiv.compile "[+-]?[0-9]+"
val () = print (Bool.toString (Rederiv.matches isInt "-2026") ^ "\n")  (* true  *)
val () = print (Bool.toString (Rederiv.matches isInt "12a")   ^ "\n")  (* false *)

(* one-shot: compile + match *)
Rederiv.matchStr "(a|b)*abb" "babbabb"   (* true  *)
Rederiv.matchStr "[a-zA-Z_][a-zA-Z0-9_]*" "foo_bar1"   (* true *)
```

Build expressions directly from the algebra (smart constructors), bypassing the
surface syntax:

```sml
open Rederiv
val r = cat (star (alt (chr #"a", chr #"b")),       (* (a|b)*  *)
             cat (chr #"a", cat (chr #"b", chr #"b"))) (* abb     *)
val () = print (Bool.toString (matches r "aabb") ^ "\n")   (* true *)
```

Use the derivative machinery directly:

```sml
val r  = Rederiv.star (Rederiv.chr #"a")     (* a*           *)
val r' = Rederiv.derivative (#"a", r)        (* d_a(a*) = a* *)
val ok = Rederiv.nullable r'                 (* true         *)
```

## Project layout

```
sml.pkg                                          smlpkg manifest
Makefile                                         build + test
lib/github.com/sjqtentacles/sml-rederiv/
  rederiv.sig                                    the REDERIV signature
  rederiv.sml                                    derivatives + smart constructors
  rederiv.mlb                                    MLB for consumers
test/
  test.mlb                                       test basis (MLton)
  test.sml                                       assertion suite
.github/workflows/ci.yml                         CI (MLton + Poly/ML)
```

## License

MIT. See [LICENSE](LICENSE).
