(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-post-probe-cut-p (locals inputs outputs expressions)
  (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations inputs)))
       (s03-known-measured-paths-p inputs *s03-work-probe-equations*)
       (s03-known-measured-paths-p outputs *s03-work-probe-equations*)
       (s03-core-probe-miters-pass-p (s03-work-high-equations outputs)
                                     (s03-pre-probe-cut-expressions locals inputs expressions))))

(local (defthmd s03-post-probe-cut-evaluates-the-substituted-input-expressions
  (implies (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations inputs))))
    (equal (svexlist-eval (s03-pre-probe-cut-expressions locals inputs expressions) env)
           (svexlist-eval expressions (pairlis$ locals (svexlist-eval (s03-work-low-equations inputs) env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys locals) (vals (s03-work-low-equations inputs))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthmd s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
  (implies (s03-post-probe-cut-p locals inputs outputs expressions)
    (b* (((mv & pre post) (s03-work-edge env)))
      (equal (s03-measured-paths outputs post)
             (svexlist-eval expressions (pairlis$ locals (s03-measured-paths inputs pre))))))
  :hints (("Goal"
           :use ((:instance s03-core-probe-miters-denote
                            (xs (s03-work-high-equations outputs))
                            (ys (s03-pre-probe-cut-expressions locals inputs expressions)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths inputs))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths outputs))
                 s03-post-probe-cut-evaluates-the-substituted-input-expressions)
           :in-theory (union-theories '(s03-post-probe-cut-p) (theory 'minimal-theory)))))
