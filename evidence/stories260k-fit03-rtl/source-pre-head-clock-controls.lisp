(in-package "SV")
(include-book "source-head-service-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-pre-head-retirement-locals* '("age" "op"))
(defconst *s03-pre-head-retirement-inputs*
  (s260-child-paths '("core") *s03-pre-head-retirement-locals*))
(defconst *s03-pre-head-retirement-expression*
  (b* ((controls (caddr *s03-head-schedule-equations*))
       (bind-slow (list (cons "slow" (nth 1 controls)))))
    (list (with-fast-alist bind-slow
            (svex-rewrite-top (svex-compose (nth 2 controls) bind-slow))))))

(local (defthmd s03-the-measured-live-and-retirement-bits-use-the-physical-core-gates
  (and (s03-pre-probe-cut-p *s03-core-park-live-inputs* *s03-core-park-live-paths*
                            '(("core" . "live")) *s03-core-park-live-form*)
       (s03-pre-probe-cut-p *s03-pre-head-retirement-locals* *s03-pre-head-retirement-inputs*
                            '(("core" . "final_age")) *s03-pre-head-retirement-expression*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p))
                                      (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-instruction-ages-retire-at-127-for-divide-and-root-and-at-7-otherwise
  (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
    (equal (svexlist-eval *s03-pre-head-retirement-expression*
                         (pairlis$ *s03-pre-head-retirement-locals* (list age op)))
           (list (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0))))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op))
                  (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
      (and (equal (s03-measured-paths '(("core" . "live")) pre) '(1))
           (equal (s03-measured-paths '(("core" . "final_age")) pre)
                  (list (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0))))))
  :hints (("Goal"
           :use (s03-the-measured-live-and-retirement-bits-use-the-physical-core-gates
                 s03-instruction-ages-retire-at-127-for-divide-and-root-and-at-7-otherwise
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-park-live-inputs*) (inputs *s03-core-park-live-paths*)
                            (outputs '(("core" . "live"))) (expressions *s03-core-park-live-form*))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-pre-head-retirement-locals*) (inputs *s03-pre-head-retirement-inputs*)
                            (outputs '(("core" . "final_age"))) (expressions *s03-pre-head-retirement-expression*)))
           :in-theory (union-theories '((:e svexlist-eval) (:e pairlis$) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
