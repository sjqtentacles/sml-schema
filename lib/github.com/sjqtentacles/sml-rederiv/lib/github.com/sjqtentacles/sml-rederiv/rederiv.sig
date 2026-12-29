(* rederiv.sig

   A regular-expression engine for Standard ML built on Brzozowski derivatives.

   The derivative of a regular expression r with respect to a character c,
   written d_c(r), is a regular expression matching exactly the strings w such
   that c·w is matched by r. Matching a string is then just: take successive
   derivatives, one per character, and check whether the final expression is
   "nullable" (matches the empty string).

   Smart constructors keep expressions in a normal form (collapsing identities
   like r·epsilon = r, r|empty = r, etc.), which bounds the number of distinct
   derivatives and keeps matching linear in the input length for a fixed
   pattern -- including patterns like a*a*...a*x that would blow up naively. *)

signature REDERIV =
sig
  type re

  (* ---- core regular-expression algebra (via smart constructors) ---- *)

  val empty   : re                 (* matches nothing (the empty language) *)
  val eps     : re                 (* matches only the empty string         *)
  val chr     : char -> re         (* matches exactly that character        *)
  val anychar : re                 (* matches any single character          *)
  val charSet : (char -> bool) -> re  (* matches any char passing the test;
                                         the test is run on every char here *)
  val alt     : re * re -> re      (* union, the | operator             *)
  val cat     : re * re -> re      (* concatenation                     *)
  val star    : re -> re           (* Kleene star                       *)
  val plus    : re -> re           (* one-or-more                       *)
  val opt     : re -> re           (* optional                          *)

  (* ---- the derivative machinery ---- *)

  val nullable   : re -> bool          (* does r match the empty string?    *)
  val derivative : char * re -> re     (* d_c(r)                            *)

  (* Match an entire string against r (anchored at both ends). *)
  val matches : re -> string -> bool

  (* ---- surface syntax ---- *)

  (* Compile a textual regex into an `re`. Supported syntax:
       literals, '.' (any char), '*', '+', '?', '|', '(' ')',
       character classes '[abc]' and '[a-z]' and negation '[^...]',
       '\\' to escape a metacharacter, and bounded quantifiers
       '{m}', '{m,}', '{m,n}' applied to the preceding atom.

       A bounded quantifier desugars to existing combinators:
         r{m}    = m copies of r concatenated
         r{m,}   = m copies of r, then  star r
         r{m,n}  = m copies of r, then  (n-m) copies of  opt r
       so the usual smart-constructor normalisation still applies.

       A '{' that is not a well-formed quantifier (e.g. "{", "{x}",
       "{}", "{,}") is treated as a LITERAL '{' character. A well-formed
       but empty range with m > n (e.g. "{2,1}") raises `Syntax`,
       and so does a count above 1000000.

     Raises `Syntax` on malformed input. *)
  val compile : string -> re

  exception Syntax of string

  (* Convenience: compile then match. *)
  val matchStr : string -> string -> bool

  (* ---- in-string search (unanchored) ---- *)

  (* Leftmost-longest match: among matches starting at the earliest position,
     return the longest. NONE if r matches nowhere in the string. *)
  val find    : re -> string -> {start : int, len : int} option

  (* All non-overlapping leftmost-longest matches, scanning left to right.
     After a match the scan advances past its end; a zero-length match
     advances by one so the scan always terminates. *)
  val findAll : re -> string -> {start : int, len : int} list

  (* ---- substitution (layered on find/findAll) ---- *)

  (* Replace the FIRST match. The function receives the matched substring
     and returns its replacement. If there is no match, the input is
     returned unchanged. *)
  val replace    : re -> (string -> string) -> string -> string

  (* Replace ALL non-overlapping matches (zero-length matches are handled
     without looping forever). *)
  val replaceAll : re -> (string -> string) -> string -> string

  (* Convenience: replace all matches with a fixed literal string. *)
  val replaceStr : re -> string -> string -> string
end
