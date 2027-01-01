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

  (* ==================================================================
     Everything below was added after the first release. None of it
     changes the functions above.
     ================================================================== *)

  (* ---- character sets ---- *)

  (* charRange (lo, hi): any character c with lo <= c <= hi; `empty` when
     lo > hi. *)
  val charRange : char * char -> re

  (* Any character occurring in the string; `empty` for "". *)
  val charList : string -> re

  (* The complementary class: SOME of it when the argument is a single
     class (what chr, anychar, charSet, charRange and charList build) or
     `empty`; NONE for anything else. *)
  val notChars : re -> re option

  (* The members of a single class, in ascending order; SOME "" for
     `empty`; NONE for anything else. *)
  val classChars : re -> string option

  (* Derivative classes (Owens, Reppy and Turon, "Regular-expression
     derivatives re-examined", JFP 2009, section 4.2): a partition of the
     256 characters into classes, each returned as a single-class `re`,
     such that `derivative (c, r)` and `derivative (d, r)` are the same
     expression whenever c and d are in one class. Ordered by smallest
     member. The partition may be finer than necessary. *)
  val classes : re -> re list

  (* ---- inspection ---- *)

  (* Is r the canonical empty-language expression `empty`? This is the
     syntactic test `matches` uses to stop early. It is false for a few
     expressions that match nothing, such as `charSet (fn _ => false)`;
     RederivLang.isEmptyLang is exact. *)
  val isEmpty : re -> bool

  (* A total order on expressions. EQUAL implies the two match the same
     strings; the converse does not hold (see RederivLang.equiv). *)
  val compare : re * re -> order

  (* Number of nodes in the expression, a shared part counted each time. *)
  val nodeCount : re -> int

  (* ---- whole-expression transformations ---- *)

  (* The expression matching the reversals of the strings r matches. *)
  val reverse : re -> re

  (* Every class widened so that an ASCII letter in it brings in the same
     letter of the other case: caseFold (compile "ab") matches "Ab". *)
  val caseFold : re -> re

  (* ---- more searching ---- *)

  (* Length of the longest prefix of the string that r matches. *)
  val matchPrefix : re -> string -> int option

  (* findFrom r (s, i): the leftmost-longest match starting at index i or
     later; `findFrom r (s, 0)` equals `find r s`. NONE also when i is
     outside 0 .. size s. Unlike `find`, which restarts the match at every
     index (quadratic on, say, "a*b" against a long run of a), this reads
     the string once, carrying one state per candidate start and dropping
     candidates whose states coincide, so the work per character is
     bounded by the number of distinct derivatives of r. *)
  val findFrom : re -> string * int -> {start : int, len : int} option

  (* All matches from index i on, with the rule of `findAll`: after a
     match the scan resumes at its end, or one character further if it
     was empty. So an empty match can directly follow a non-empty one:
     "a*" in "bab" matches at (0,0), (1,1), (2,0) and (3,0).
     `findAllFrom r (s, 0)` equals `findAll r s`. Each match is found by
     `findFrom`; a pattern that must read far past a match to know its
     end ("a|a*b" against a run of a) still costs quadratic time. *)
  val findAllFrom : re -> string * int -> {start : int, len : int} list

  (* Number of matches `findAll` reports. *)
  val count : re -> string -> int

  (* The pieces of the string around the matches `findAll` reports, in
     order: always one more piece than there are matches, and
     String.concatWith sep (split r s) = replaceStr r sep s. *)
  val split : re -> string -> string list

  (* ---- compiling without exceptions, and the extended syntax ---- *)

  datatype 'a compiled = Ok of 'a | Bad of {pos : int, msg : string}

  (* The syntax of `compile`, with errors as values and a size limit.
     `compileResult s` is `Bad {msg, ...}` whenever `compile s` raises
     `Syntax msg`, except that it may meet the size limit first. Otherwise
     it is `Ok` of an expression matching the same strings, or `Bad` with
     the message "pattern too large". `pos` is the index in the pattern where
     the problem is (for an unterminated class or a bad or too large
     quantifier, where it opens). An empty alternative or group is legal and
     matches the empty string: "a|", "()".

     The size limit. Stacked quantifiers multiply: "a{1000000}{1000000}"
     asks for 10^12 nodes, and every '+' writes its operand twice. The limit
     is on the number of nodes built, copies made on the way included, and it
     is checked before they are built. It is 5000000 here (a{1000000} takes
     about 2000000); compileWithin takes another. `compile` has no such
     limit: do not give it patterns from someone you do not trust.

     An n-character literal and an n-way alternation are built in one pass,
     and r{m,n} becomes m copies of r followed by the nested form
     (r(r(...)?)?)?. When r is a single character or class that has n
     derivatives, where the flat form r?r?...r? of `compile` has a number
     quadratic in n - m.

     WHAT STAYS COSTLY. The limit is on building the expression, not on
     matching with it. Counted repeats inside counted repeats are expensive to
     match whichever function compiled them: the derivatives of
     "(a{0,m}){0,m}" grow to about m^4 nodes, so this 15-character pattern
     with m = 20 does not finish on 60 letters a in any reasonable time.
     None of `matches`, `find`, `findAll`, `findFrom` and the functions built
     on them has a work limit. For patterns you do not trust use
     RederivLang.matchesWithin, or RederivDfa.build, which do. *)
  val compileResult : string -> re compiled

  (* The extended syntax is that of `compile` with these changes:
       \d \w \s        digits, [A-Za-z0-9_], and space \t \n \v \f \r
       \D \W \S        their complements
       \n \t \r \f \v \0   the usual control characters
       \xHH            the character with that two-digit hexadecimal code
       \c              c itself when c is not a letter or digit; any other
                       backslash-letter or backslash-digit is an error
       [...]           a POSIX bracket expression: the escapes above work
                       inside it, a ']' placed first is a member,
                       [:alpha:] [:digit:] [:alnum:] [:upper:] [:lower:]
                       [:space:] [:blank:] [:punct:] [:print:] [:graph:]
                       [:cntrl:] [:xdigit:] name the ASCII sets, and a
                       reversed range such as [z-a] is an error
       ^ $             errors unless escaped (reserved for anchors)
       & ~             errors unless escaped: they are operators in
                       RederivLang.compile
     "." and a negated class match every character, newline included.
     The size limit is that of compileResult. `compileExtResult` never
     raises; `compileExt` raises `Syntax msg`. *)
  val compileExtResult : string -> re compiled
  val compileExt : string -> re

  (* compileResult (extended = false) or compileExtResult (true) with a
     limit of your own on the nodes built; more than 2^28 counts as 2^28. *)
  val compileWithin : {maxNodes : int, extended : bool} -> string -> re compiled

  (* ---- printing ---- *)

  (* Text in the extended syntax, printable ASCII only, such that
     `compileExt (toString r)` matches exactly what r matches. *)
  val toString : re -> string

  (* Put a backslash before every character that is special in either
     syntax, so that `matchStr (escape s) s` holds for every s, and
     likewise with compileExt. *)
  val escape : string -> string
end

(* Expressions with intersection and complement, and questions about whole
   languages. A separate type, because the two operators would slow down
   every function of Rederiv if `re` had them; `ofRe` converts.

   Everything that can be costly here takes a limit. `maxWork` counts steps,
   a step being one node of an expression or one member of a list visited or
   built, so it bounds time and memory together, and the count is the same on
   every compiler. A million steps take in the order of 10 to 50 ms. *)
signature REDERIV_LANG =
sig
  type re
  type lang
  type 'a compiled                     (* Rederiv.compiled: Ok or Bad *)

  (* The result of a bounded computation. LimitReached says nothing about
     the answer; the same call with a larger limit may find it. *)
  datatype 'a outcome = Answer of 'a | LimitReached

  (* {maxWork = 10000000} *)
  val standard : {maxWork : int}

  (* ---- building ---- *)

  (* The same language. One walk over the expression. *)
  val ofRe  : re -> lang

  val empty : lang                     (* no string *)
  val eps   : lang                     (* only the empty string *)
  val all   : lang                     (* every string *)
  val alt   : lang * lang -> lang
  val cat   : lang * lang -> lang
  val star  : lang -> lang
  val inter : lang * lang -> lang      (* the strings both match *)
  val compl : lang -> lang             (* the strings it does not match *)

  val reverse  : lang -> lang          (* as in Rederiv *)
  val caseFold : lang -> lang          (* as in Rederiv *)

  (* The syntax of Rederiv.compileExt, and
       r&s      intersection; binds tighter than | and looser than
                concatenation
       ~r       complement of the repetition that follows:
                "~a*b" is the complement of a-star, then b;
                "~(ab)" is the complement of ab
     with the size limit of Rederiv.compileResult, or one given. *)
  val compile : string -> lang compiled
  val compileWithin : {maxNodes : int} -> string -> lang compiled

  (* Text that `compile` reads back as the same language. *)
  val toString : lang -> string

  (* ---- inspecting and matching ---- *)

  val nullable   : lang -> bool
  val derivative : char * lang -> lang
  val isEmpty    : lang -> bool        (* is it the expression `empty`? *)
  val compare    : lang * lang -> order  (* EQUAL implies the same language *)
  val nodeCount  : lang -> int         (* stops at 2^28 *)

  (* As the functions of the same names in Rederiv. They have no limit, and
     nested counted repeats are as costly to match here as there. *)
  val matches     : lang -> string -> bool
  val findFrom    : lang -> string * int -> {start : int, len : int} option
  val findAllFrom : lang -> string * int -> {start : int, len : int} list

  (* `matches` with a limit: for patterns you do not trust. Every character
     read takes at least one step. *)
  val matchesWithin : {maxWork : int} -> lang -> string -> bool outcome

  (* ---- language queries ----

     These visit the distinct derivatives of their arguments. That number is
     finite but can be exponential in the pattern, as for
     "(a|b)*a(a|b){k}" or for a long intersection of ".*a.*", ".*b.*", ...;
     such inputs give LimitReached. No exception escapes. *)

  val isEmptyLang : {maxWork : int} -> lang -> bool outcome
  val equiv  : {maxWork : int} -> lang * lang -> bool outcome
  val subset : {maxWork : int} -> lang * lang -> bool outcome
                                       (* is every string the first matches
                                          matched by the second? *)

  (* A shortest string it matches, the least in character order among
     those of that length; NONE when it matches nothing. *)
  val witness : {maxWork : int} -> lang -> string option outcome

  (* enumerate limit r n: every string of length at most n that r matches,
     shortest first and in character order within a length. [] if n < 0.
     The characters of the result count as work. *)
  val enumerate : {maxWork : int} -> lang -> int -> string list outcome
end

(* A deterministic automaton built from an expression: one table lookup
   per character. *)
signature REDERIV_DFA =
sig
  type re
  type lang                            (* RederivLang.lang *)
  type dfa

  (* Raised by `build` and `buildLang` when a limit is reached. *)
  exception TooBig

  (* {maxStates = 100000, maxWork = 10000000} *)
  val standard : {maxStates : int, maxWork : int}

  (* One state per distinct derivative of the expression, one column per
     class of characters its sets cannot tell apart. The number of states
     can be exponential in the pattern, and each derivative can itself be
     large, so there are two limits: `maxStates` on the size of the result
     (a limit below 1 always raises TooBig) and `maxWork`, in the steps
     described at REDERIV_LANG, on the computation. *)
  val build     : {maxStates : int, maxWork : int} -> re -> dfa
  val buildLang : {maxStates : int, maxWork : int} -> lang -> dfa

  val numStates  : dfa -> int
  val numClasses : dfa -> int

  (* As Rederiv.matches on the expression the automaton was built from. *)
  val matches : dfa -> string -> bool

  (* longestPrefix d (s, i): length of the longest match starting exactly
     at index i; NONE if there is none or i is outside 0 .. size s. *)
  val longestPrefix : dfa -> string * int -> int option

  (* As Rederiv.find and Rederiv.findAll, restarting at each index. *)
  val find    : dfa -> string -> {start : int, len : int} option
  val findAll : dfa -> string -> {start : int, len : int} list

  (* The automaton with the fewest states for the same language (Hopcroft's
     partition refinement), in a canonical numbering: two minimised
     automata are `equal` exactly when their languages are the same. *)
  val minimize : dfa -> dfa
  val equal : dfa * dfa -> bool

  (* Graphviz source. States from which no match is possible are omitted,
     with the edges leading to them; state 0 is the start. *)
  val toDot : dfa -> string
end
