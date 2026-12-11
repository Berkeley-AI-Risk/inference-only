(in-package "SV")
(include-book "source-core-comparison"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-core-control-env (bad-issue bad-result first lastp busy clear ell retire
                                       first-pos i j k last-pos live ni nj nk pc pos rst start)
  (list (cons "clk" 1) (s14-old-pin "clk" 0)
        (s14-old-pin "bad_issue" bad-issue) (s14-old-pin "bad_result" bad-result)
        (s14-old-pin "block_first" first) (s14-old-pin "block_last" lastp)
        (s14-old-pin "busy" busy) (s14-old-pin "cancel" clear)
        (s14-old-pin "ell" ell) (s14-old-pin "final_age" retire)
        (s14-old-pin "first_pos" first-pos) (s14-old-pin "ii" i)
        (s14-old-pin "jj" j) (s14-old-pin "kk" k)
        (s14-old-pin "last_q" last-pos) (s14-old-pin "live" live)
        (s14-old-pin "ni" ni) (s14-old-pin "nj" nj) (s14-old-pin "nk" nk)
        (s14-old-pin "pc" pc) (s14-old-pin "pos" pos)
        (s14-old-pin "rst_n" rst) (s14-old-pin "start" start)))

(fgl::def-fgl-thm stories260k-fit03-source-shares-the-greedy-core-control-before-scoring-ends
  (implies (and (bitp bad-issue) (bitp bad-result) (bitp lastp)
                (bitp busy) (bitp clear) (bitp retire) (bitp live) (bitp rst) (bitp start)
                (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 first-pos) (unsigned-byte-p 7 last-pos)
                (unsigned-byte-p 8 pc) (unsigned-byte-p 8 first)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 10 ni) (unsigned-byte-p 10 nj) (unsigned-byte-p 10 nk)
                (<= pc 99)
                (or (< pc 99) (eql retire 0) (eql lastp 0)
                    (< (1+ i) ni) (< (1+ j) nj) (< (1+ k) nk)))
    (let ((env (s03-core-control-env bad-issue bad-result first lastp busy clear ell retire
                                       first-pos i j k last-pos live ni nj nk pc pos rst start)))
      (equal (svexlist-eval *s03-fit03-control-equations* env)
             (svexlist-eval *s03-fit14-control-equations* env))))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-source-core-stops-on-the-last-score-retirement
  (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos))
    (let ((env (s03-core-control-env 0 0 98 1 1 0 ell 1 0 511 63 0 pos 1 512 64 1
                                      99 pos 1 0)))
      (and (equal (svexlist-eval *s03-fit03-control-equations* env) (list 0 99 pos ell))
           (equal (svexlist-eval *s03-fit14-control-equations* env) (list 1 100 pos ell)))))
  :rule-classes nil)
