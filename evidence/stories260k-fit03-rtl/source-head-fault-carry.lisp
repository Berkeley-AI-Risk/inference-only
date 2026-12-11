(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-sticky-fault-paths* '(("core" . "fault")))
(defconst *s03-sticky-fault-cut-inputs* '("rst_n" "cancel" "bad_issue" "bad_result" "fault"))
(defconst *s03-sticky-fault-cut-paths* (s260-child-paths '("core") *s03-sticky-fault-cut-inputs*))
(defconst *s03-sticky-fault-cut-expressions*
  (list '(concat 1
            (?* (bitor (concat 1 (bitnot (concat 1 "rst_n" (0 . -1))) 0) (concat 1 "cancel" 0))
                0
                (?* (bitor (concat 1 "bad_issue" 0) (concat 1 "bad_result" 0))
                    1 (concat 1 "fault" (0 . -1))))
            0)))

(local (defthmd s03-check-sticky-fault-update-and-saved-projections
  (and (s03-post-probe-cut-p *s03-sticky-fault-cut-inputs* *s03-sticky-fault-cut-paths*
                            *s03-sticky-fault-paths* *s03-sticky-fault-cut-expressions*)
       (s03-contact-saved-state-check-p *s03-sticky-fault-paths*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-post-probe-cut-p) (:e s03-contact-saved-state-check-p))
                                             (theory 'minimal-theory))))))

(defund s03-core-saved-fault (prior)
  (car (svexlist-eval (s03-work-low-equations *s03-sticky-fault-paths*) prior)))

(defthmd s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (equal (s03-head-contact "fault" pre) (s03-core-saved-fault prior)))
  :hints (("Goal"
           :use (s03-check-sticky-fault-update-and-saved-projections
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sticky-fault-paths*)))
           :in-theory (union-theories '(s03-core-saved-fault s03-head-contact s03-measured-paths car-cons)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-sticky-fault-cut-holds-on-defined-quiet-checks
  (implies (and (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                (equal (s03-head-contact "fault" pre) 0)
                (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
    (equal (svexlist-eval *s03-sticky-fault-cut-expressions*
             (pairlis$ *s03-sticky-fault-cut-inputs* (s03-measured-paths *s03-sticky-fault-cut-paths* pre)))
           '(0)))
  :hints (("Goal" :in-theory (enable s03-head-contact s03-measured-paths svex-eval svexlist-eval
                                   svex-env-lookup svex-env-fix svex-apply 4vec-?* 3vec-?* 4vec-bitor 4vec-bitnot
                                   4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(defthm stories260k-fit03-the-saved-core-fault-holds-on-released-edges-with-quiet-fault-checks
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (equal (s03-core-saved-fault next) 0)))
  :hints (("Goal"
           :use (s03-check-sticky-fault-update-and-saved-projections
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-sticky-fault-cut-inputs*) (inputs *s03-sticky-fault-cut-paths*)
                            (outputs *s03-sticky-fault-paths*) (expressions *s03-sticky-fault-cut-expressions*))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sticky-fault-paths*))
                 (:instance s03-sticky-fault-cut-holds-on-defined-quiet-checks
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-core-saved-fault s03-head-contact s03-measured-paths car-cons
                                       (:e 4vec-concat))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
