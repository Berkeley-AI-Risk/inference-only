(in-package "SV")
(include-book "source-pre-head-iterative-slot-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-input-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-evaluating-the-checked-iterative-terms-exposes-ready-then-next-registers
  (implies (consp terms)
    (and (equal (svexlist-eval (list (car terms)) env) (list (car (svexlist-eval terms env))))
         (equal (svexlist-eval (cdr terms) env) (cdr (svexlist-eval terms env)))))
  :hints (("Goal" :expand ((svexlist-eval terms env))
           :in-theory (enable svexlist-eval-of-cons svexlist-eval-when-atom-cheap)))))

(defthm stories260k-fit03-on-a-released-iterative-slot-only-the-issue-clock-needs-the-reference-operands
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (words (s03-iterative-engine-saved engine prior))
       (actual-x (4vec-concat (if (equal engine :root) 45 64) (s03-head-contact "arg0" pre) 0))
       (actual-d (4vec-concat 64 (s03-head-contact "arg1" pre) 0))
       (request (if (equal age 2) 1 0))
       (consume (if (equal age 127) 1 0))
       (out (svexlist-eval (s260-arithmetic-eqs engine)
                          (s03-iterative-slot-input-env engine words request x d consume))))
    (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 7 age) (equal (car pins) 1)
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre)
                         (list age (s03-iterative-opcode engine)))
                  (implies (equal age 2)
                    (and (equal actual-x x) (implies (equal engine :divider) (equal actual-d d)))))
      (and (equal (s03-iterative-pre (s260-engine-ready-path engine) env) (list (car out)))
           (equal (s03-iterative-engine-saved engine next) (cdr out)))))
  :hints (("Goal" :cases ((equal engine :root) (equal age 2))
           :use (s03-the-physical-iterative-inputs-append-the-child-ports-and-released-saved-registers
                 stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                 (:instance s03-the-selected-iterative-unit-receives-the-measured-live-issue-and-retirement-phases
                            (env (s03-source-edge-environment prior pins common))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (arg1 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance stories260k-fit03-the-iterative-slot-transition-ignores-either-operand-outside-the-request-clock
                            (regs (s03-iterative-engine-saved engine prior))
                            (consume (if (equal age 127) 1 0))
                            (old-x (4vec-concat (if (equal engine :root) 45 64)
                                      (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 0))
                            (old-d (4vec-concat 64
                                      (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 0)))
                 (:instance s03-evaluating-the-checked-iterative-terms-exposes-ready-then-next-registers
                            (terms (s260-arithmetic-eqs engine))
                            (env (s03-iterative-slot-input-env engine (s03-iterative-engine-saved engine prior) (if (equal age 2) 1 0) x d (if (equal age 127) 1 0))))
                 (:instance s03-evaluating-the-checked-iterative-terms-exposes-ready-then-next-registers
                            (terms (s260-arithmetic-eqs engine))
                            (env (s03-iterative-slot-input-env engine (s03-iterative-engine-saved engine prior) (if (equal age 2) 1 0)
                                   (4vec-concat (if (equal engine :root) 45 64)
                                     (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 0)
                                   (4vec-concat 64
                                     (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 0)
                                   (if (equal age 127) 1 0)))))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        member-equal (:e equal) (:e s260-arithmetic-eqs) (:e consp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
