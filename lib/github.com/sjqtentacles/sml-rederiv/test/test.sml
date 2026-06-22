(* Tests for sml-rederiv, standardized on the shared sml-test Harness. *)

structure Tests =
struct
  open Harness

structure R = Rederiv

fun run () =
  let
    (* ---- nullable units ---- *)
    val () = check "nullable empty = false" (not (R.nullable R.empty))
    val () = check "nullable eps = true" (R.nullable R.eps)
    val () = check "nullable chr = false" (not (R.nullable (R.chr #"a")))
    val () = check "nullable star = true" (R.nullable (R.star (R.chr #"a")))
    val () = check "nullable (cat eps eps) = true"
                   (R.nullable (R.cat (R.eps, R.eps)))
    val () = check "nullable (alt empty eps) = true"
                   (R.nullable (R.alt (R.empty, R.eps)))

    (* ---- derivative units ---- *)
    (* d_a(a) = eps,  d_b(a) = empty *)
    val () = check "d_a(a) is nullable" (R.nullable (R.derivative (#"a", R.chr #"a")))
    val () = check "d_b(a) matches nothing"
                   (not (R.matches (R.derivative (#"b", R.chr #"a")) ""))
    (* derivative of a-star by 'a' still matches more a's *)
    val () = check "d_a(a-star) still matches a"
                   (R.matches (R.derivative (#"a", R.star (R.chr #"a"))) "aaa")

    (* ---- matching with built constructors ---- *)
    val ab = R.cat (R.chr #"a", R.chr #"b")
    val () = check "ab matches ab" (R.matches ab "ab")
    val () = check "ab rejects a" (not (R.matches ab "a"))
    val () = check "ab rejects abc" (not (R.matches ab "abc"))

    val astar = R.star (R.chr #"a")
    val () = check "a* matches empty" (R.matches astar "")
    val () = check "a* matches aaaa" (R.matches astar "aaaa")
    val () = check "a* rejects b" (not (R.matches astar "b"))

    (* ---- compiled patterns ---- *)
    (* the classic (a|b)*abb *)
    val () = check "(a|b)*abb matches aabb" (R.matchStr "(a|b)*abb" "aabb")
    val () = check "(a|b)*abb matches babbabb" (R.matchStr "(a|b)*abb" "babbabb")
    val () = check "(a|b)*abb matches abb" (R.matchStr "(a|b)*abb" "abb")
    val () = check "(a|b)*abb rejects abab" (not (R.matchStr "(a|b)*abb" "abab"))
    val () = check "(a|b)*abb rejects empty" (not (R.matchStr "(a|b)*abb" ""))
    val () = check "(a|b)*abb rejects abc" (not (R.matchStr "(a|b)*abb" "abc"))

    (* alternation and grouping *)
    val () = check "cat|dog matches cat" (R.matchStr "cat|dog" "cat")
    val () = check "cat|dog matches dog" (R.matchStr "cat|dog" "dog")
    val () = check "cat|dog rejects cot" (not (R.matchStr "cat|dog" "cot"))

    (* + and ? *)
    val () = check "a+ matches a" (R.matchStr "a+" "a")
    val () = check "a+ matches aaa" (R.matchStr "a+" "aaa")
    val () = check "a+ rejects empty" (not (R.matchStr "a+" ""))
    val () = check "ab?c matches ac" (R.matchStr "ab?c" "ac")
    val () = check "ab?c matches abc" (R.matchStr "ab?c" "abc")
    val () = check "ab?c rejects abbc" (not (R.matchStr "ab?c" "abbc"))

    (* '.' any char *)
    val () = check "a.c matches axc" (R.matchStr "a.c" "axc")
    val () = check "a.c rejects ac" (not (R.matchStr "a.c" "ac"))

    (* character classes *)
    val () = check "[abc]+ matches bca" (R.matchStr "[abc]+" "bca")
    val () = check "[abc]+ rejects d" (not (R.matchStr "[abc]+" "d"))
    val () = check "[a-z]+ matches hello" (R.matchStr "[a-z]+" "hello")
    val () = check "[a-z]+ rejects Hello" (not (R.matchStr "[a-z]+" "Hello"))
    val () = check "[0-9]+ matches 2026" (R.matchStr "[0-9]+" "2026")
    val () = check "[^0-9]+ matches abc" (R.matchStr "[^0-9]+" "abc")
    val () = check "[^0-9]+ rejects ab1" (not (R.matchStr "[^0-9]+" "ab1"))

    (* an identifier-like pattern *)
    val ident = "[a-zA-Z_][a-zA-Z0-9_]*"
    val () = check "ident matches foo_bar1" (R.matchStr ident "foo_bar1")
    val () = check "ident rejects 1abc" (not (R.matchStr ident "1abc"))

    (* escaping a metacharacter *)
    val () = check "a\\*b matches a*b" (R.matchStr "a\\*b" "a*b")
    val () = check "a\\*b rejects ab" (not (R.matchStr "a\\*b" "ab"))

    (* syntax errors *)
    val () = check "unbalanced paren raises Syntax"
                   ((ignore (R.compile "(ab"); false) handle R.Syntax _ => true)
    val () = check "nothing-to-repeat raises Syntax"
                   ((ignore (R.compile "*a"); false) handle R.Syntax _ => true)

    (* PATHOLOGICAL CASE: a sequence of many a-star followed by a literal that
       fails. Naive backtracking regex engines are exponential here; the
       derivative engine with ACI-normalised smart constructors stays linear.
       We build a-star repeated k times then 'b', and match against a string of
       a's with NO trailing b -- it must reject, and crucially it must finish
       (an exponential engine would not). *)
    val k = 12
    val pat = String.concat (List.tabulate (k, fn _ => "a*")) ^ "b"
    val longAs = String.implode (List.tabulate (300, fn _ => #"a"))
    val () = check "pathological a-star..a-star b rejects long a-string (no blowup)"
                   (not (R.matchStr pat longAs))
    val () = check "pathological a-star..a-star b accepts a-string + b"
                   (R.matchStr pat (longAs ^ "b"))

    (* linearity sanity: doubling the input at most roughly doubles the work.
       We just assert both sizes complete (a blowup would hang). *)
    val () = check "pathological completes at 2x input"
                   (not (R.matchStr pat (String.implode (List.tabulate (600, fn _ => #"a")))))

    (* a very long match to confirm linear behavior on accepting input too *)
    val () = check ".* matches a 100k string"
                   (R.matchStr ".*" (String.implode (List.tabulate (100000, fn _ => #"z"))))

    (* ==== bounded quantifiers {m,n} ==== *)
    (* a{2,4} matches 2..4 a's, not 1, not 5 *)
    val () = check "a{2,4} rejects a"     (not (R.matchStr "a{2,4}" "a"))
    val () = check "a{2,4} matches aa"    (R.matchStr "a{2,4}" "aa")
    val () = check "a{2,4} matches aaa"   (R.matchStr "a{2,4}" "aaa")
    val () = check "a{2,4} matches aaaa"  (R.matchStr "a{2,4}" "aaaa")
    val () = check "a{2,4} rejects aaaaa" (not (R.matchStr "a{2,4}" "aaaaa"))
    (* exact a{3} *)
    val () = check "a{3} rejects aa"   (not (R.matchStr "a{3}" "aa"))
    val () = check "a{3} matches aaa"  (R.matchStr "a{3}" "aaa")
    val () = check "a{3} rejects aaaa" (not (R.matchStr "a{3}" "aaaa"))
    (* a{2,} : >= 2 *)
    val () = check "a{2,} rejects a"        (not (R.matchStr "a{2,}" "a"))
    val () = check "a{2,} matches aa"       (R.matchStr "a{2,}" "aa")
    val () = check "a{2,} matches 10 a's"   (R.matchStr "a{2,}" "aaaaaaaaaa")
    (* quantifier applies to the preceding atom/group *)
    val () = check "(ab){2} matches abab"      (R.matchStr "(ab){2}" "abab")
    val () = check "(ab){2} rejects ab"        (not (R.matchStr "(ab){2}" "ab"))
    val () = check "[0-9]{3} matches 123"      (R.matchStr "[0-9]{3}" "123")
    val () = check "[0-9]{3} rejects 12"       (not (R.matchStr "[0-9]{3}" "12"))
    val () = check "a{0,2} matches empty"      (R.matchStr "a{0,2}" "")
    val () = check "a{0,2} matches aa"         (R.matchStr "a{0,2}" "aa")
    val () = check "a{0,2} rejects aaa"        (not (R.matchStr "a{0,2}" "aaa"))
    (* malformed range m>n raises Syntax *)
    val () = check "a{2,1} raises Syntax"
                   ((ignore (R.compile "a{2,1}"); false) handle R.Syntax _ => true)
    (* DECISION: a '{' that is not a well-formed quantifier is a LITERAL '{'. *)
    val () = check "literal { (not a quantifier) matches itself"
                   (R.matchStr "a{b" "a{b")
    val () = check "literal {} matches itself"
                   (R.matchStr "a{}" "a{}")
    val () = check "literal {,} matches itself"
                   (R.matchStr "a{,}" "a{,}")
    val () = check "literal {x,y} matches itself"
                   (R.matchStr "{x,y}" "{x,y}")

    (* ==== brute-force oracle for leftmost-longest find ==== *)
    (* oracle: for each start i ascending, find longest j such that the
       substring s[i, i+len) matches the (anchored) compiled pattern. *)
    fun oracleFind re s =
      let val n = String.size s
          fun bestLen i =
              let fun loop (len, best) =
                      if i + len > n then best
                      else
                        let val sub = String.substring (s, i, len)
                            val best' = if R.matches re sub then len else best
                        in loop (len + 1, best') end
              in loop (0, ~1) end
          fun scan i =
              if i > n then NONE
              else (case bestLen i of
                        ~1 => scan (i + 1)
                      | len => SOME {start = i, len = len})
      in scan 0 end

    fun spanEq (a : {start:int, len:int} option, b : {start:int, len:int} option) =
        case (a, b) of
            (NONE, NONE) => true
          | (SOME x, SOME y) => #start x = #start y andalso #len x = #len y
          | _ => false

    fun findCase (pat, s) =
        let val re = R.compile pat
        in spanEq (R.find re s, oracleFind re s) end

    val () = check "find a+ in baaab matches oracle" (findCase ("a+", "baaab"))
    val () = check "find a+ at start"                (findCase ("a+", "aaab"))
    val () = check "find a+ no match"                (findCase ("a+", "bbbb"))
    val () = check "find ab in middle"               (findCase ("ab", "xxabxx"))
    val () = check "find leftmost-longest a|aa"      (findCase ("a|aa", "aaa"))
    val () = check "find [0-9]+ in abc123def"        (findCase ("[0-9]+", "abc123def"))
    val () = check "find empty-on-empty"             (findCase ("a*", ""))

    (* explicit expectations (independent of oracle) *)
    val () = check "find a+ in baaab is start=1 len=3"
                   (case R.find (R.compile "a+") "baaab" of
                        SOME {start, len} => start = 1 andalso len = 3
                      | NONE => false)
    val () = check "find a|aa picks longest (len=2)"
                   (case R.find (R.compile "a|aa") "aaa" of
                        SOME {start, len} => start = 0 andalso len = 2
                      | NONE => false)
    val () = check "find no match returns NONE"
                   (case R.find (R.compile "z") "abc" of NONE => true | _ => false)

    (* ==== findAll ==== *)
    val () = check "findAll a in aXaXa yields 3 single-char spans"
                   (R.findAll (R.compile "a") "aXaXa"
                    = [{start=0,len=1},{start=2,len=1},{start=4,len=1}])
    val () = check "findAll a+ over aa bb aaa (non-overlap, longest)"
                   (R.findAll (R.compile "a+") "aabbaaa"
                    = [{start=0,len=2},{start=4,len=3}])
    val () = check "findAll a* terminates on zero-length matches"
                   (let val r = R.findAll (R.compile "a*") "bab"
                    in List.length r >= 1 end)
    val () = check "findAll no match yields empty"
                   (R.findAll (R.compile "z") "abc" = [])

    (* ==== replace / replaceAll ==== *)
    val () = check "replace first only"
                   (R.replace (R.compile "a+") (fn _ => "X") "aa b aa"
                    = "X b aa")
    val () = check "replaceAll all matches"
                   (R.replaceAll (R.compile "a+") (fn _ => "X") "aa b aa"
                    = "X b X")
    val () = check "replace fn receives matched text"
                   (R.replaceAll (R.compile "[0-9]+")
                                 (fn m => "<" ^ m ^ ">") "a12b345"
                    = "a<12>b<345>")
    val () = check "replaceAll zero-length safe (a* )"
                   (String.size (R.replaceAll (R.compile "a*") (fn _ => "") "bab")
                    >= 0)
    val () = check "replace no match returns input unchanged"
                   (R.replace (R.compile "z") (fn _ => "Q") "abc" = "abc")
    val () = check "replaceStr literal replacement"
                   (R.replaceStr (R.compile "a+") "X" "aa b aa" = "X b X")
  in
    Harness.run ()
  end
end
