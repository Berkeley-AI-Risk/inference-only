(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(defund s03-pre-probe-cut-expressions (locals inputs expressions)
  (let ((bindings (pairlis$ locals (s03-work-low-equations inputs))))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-subst expressions bindings)))))

(defund s03-pre-probe-cut-p (locals inputs outputs expressions)
  (and (svarlist-p locals)
       (equal (len locals) (len (s03-work-low-equations inputs)))
       (s03-known-measured-paths-p inputs *s03-work-probe-equations*)
       (s03-known-measured-paths-p outputs *s03-work-probe-equations*)
       (s03-four-state-list-equal-p (s03-work-low-equations outputs)
                                   (s03-pre-probe-cut-expressions locals inputs expressions))))

(local (defthmd s03-evaluate-pre-probe-cut-expressions
  (implies (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations inputs))))
    (equal (svexlist-eval (s03-pre-probe-cut-expressions locals inputs expressions) env)
           (svexlist-eval expressions (pairlis$ locals (svexlist-eval (s03-work-low-equations inputs) env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys locals) (vals (s03-work-low-equations inputs))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthmd s03-checked-pre-probe-cut-denotes-observed-values
  (implies (s03-pre-probe-cut-p locals inputs outputs expressions)
    (let ((pre (mv-nth 1 (s03-work-edge env))))
      (equal (s03-measured-paths outputs pre)
             (svexlist-eval expressions (pairlis$ locals (s03-measured-paths inputs pre))))))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-low-equations outputs))
                            (ys (s03-pre-probe-cut-expressions locals inputs expressions)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths inputs))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths outputs))
                 s03-evaluate-pre-probe-cut-expressions)
           :in-theory (union-theories '(s03-pre-probe-cut-p) (theory 'minimal-theory)))))
