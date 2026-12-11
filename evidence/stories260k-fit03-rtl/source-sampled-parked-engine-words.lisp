(in-package "SV")
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-idle-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-idle-parent-contacts-form-the-child-wiring-input-vector
  (implies (and (equal (s03-head-contact "rst_n" pre) 1)
                (equal (s03-head-contact "cancel" pre) 0)
                (equal (s03-measured-paths *s03-idle-combinational-paths* pre) '(0 0 0 0 0)))
    (equal (s03-measured-paths *s03-iterative-core-input-paths* pre)
           (list 1 0 0 0 (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
                        (s03-head-contact "arg1" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-idle-parent-turns-off-both-request-and-consume-with-any-opcode
  (implies (member-eq engine '(:root :divider))
    (equal (svexlist-eval (s03-iterative-request-expressions engine)
                         (pairlis$ *s03-iterative-core-inputs* (list 1 0 0 0 op arg0 arg1)))
           (if (equal engine :root)
               (list 1 0 0 (4vec-concat 45 arg0 0) 0)
             (list 1 0 0 (4vec-concat 64 arg0 0) (4vec-concat 64 arg1 0) 0))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (enable svexlist-eval svex-eval svex-env-lookup svex-apply 4vec-bitand 3vec-bitand
                              (:e s03-iterative-request-expressions))))))

(local (defthmd s03-the-parked-core-supplies-both-iterative-engines-with-disabled-transaction-ports
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-eq engine '(:root :divider))
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-head-contact "busy" pre) 0))
      (equal (s03-iterative-pre (s03-iterative-request-port-paths engine) env)
             (if (equal engine :root)
                 (list 1 0 0 (4vec-concat 45 (s03-head-contact "arg0" pre) 0) 0)
               (list 1 0 0 (4vec-concat 64 (s03-head-contact "arg0" pre) 0)
                           (4vec-concat 64 (s03-head-contact "arg1" pre) 0) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-an-idle-core-suppresses-live-issue-store-and-both-faults-on-the-physical-edge
                 stories260k-fit03-the-physical-iterative-requests-consumption-and-operands-come-from-the-measured-core
                 (:instance s03-the-idle-parent-contacts-form-the-child-wiring-input-vector
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-an-idle-parent-turns-off-both-request-and-consume-with-any-opcode
                            (op (s03-head-contact "op" (mv-nth 1 (s03-work-edge env))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge env))))
                            (arg1 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-idle-child-clock-with-zero-operands-is-its-age-zero-equation
  (implies (member-eq engine '(:root :divider))
    (equal (svexlist-eval (s260-arithmetic-eqs engine)
                         (s03-iterative-slot-input-env engine regs 0 0 0 0))
           (if (equal engine :root) (s14-root-slot-edge 0 0 regs) (s14-div-slot-edge 0 0 0 regs))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        s14-root-slot-edge s14-div-slot-edge s14-root-edge s14-div-edge
                                        (:e s14-slow-requests) (:e s260-arithmetic-eqs)
                                        (:e s260-arithmetic-input-names) (:e strip-cars)
                                        member-equal (:e equal) (:e eql) binary-append car-cons cdr-cons
                                        nth (:e zp) (:e binary-+) return-last)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-checked-parked-child-clock-holds-all-typed-idle-registers
  (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs))
    (equal (svexlist-eval (cdr (s260-arithmetic-eqs engine))
                         (s03-iterative-slot-input-env engine regs 0 x d 0))
           regs))
  :hints (("Goal" :cases ((equal engine :root)) :do-not '(preprocess)
           :use (s03-the-idle-child-clock-with-zero-operands-is-its-age-zero-equation
                 (:instance stories260k-fit03-the-iterative-slot-transition-ignores-either-operand-outside-the-request-clock
                            (old-x x) (old-d d) (x 0) (d 0) (consume 0))
                 (:instance s14-root-fitted-clock-at-every-slot-age
                            (age 0) (rad 0) (iter (nth 1 regs)) (shift (nth 2 regs)) (remn (nth 3 regs))
                            (root (nth 4 regs)) (value (nth 6 regs)) (fault (nth 7 regs)))
                 (:instance s14-div-fitted-clock-at-every-slot-age
                            (age 0) (x 0) (d 0) (iter (nth 1 regs)) (neg (nth 2 regs)) (zero (nth 3 regs))
                            (divisor (nth 4 regs)) (shift (nth 5 regs)) (q (nth 6 regs)) (remn (nth 7 regs))
                            (value (nth 9 regs)) (fault (nth 10 regs))))
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-slot-state s14-div-slot-state
                                        svexlist-eval-of-cons car-cons cdr-cons cons-equal (:e s260-arithmetic-eqs)
                                        member-equal (:e unsigned-byte-p) (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-released-uncancelled-idle-core-preserves-every-typed-divider-and-root-word
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (equal (car pins) 1)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-head-contact "busy" pre) 0) (s03-typed-idle-engine-p engine regs))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use (s03-the-physical-iterative-inputs-append-the-child-ports-and-released-saved-registers
                 stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                 (:instance s03-the-parked-core-supplies-both-iterative-engines-with-disabled-transaction-ports
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-checked-parked-child-clock-holds-all-typed-idle-registers
                            (regs (s03-iterative-engine-saved engine prior))
                            (x (4vec-concat (if (equal engine :root) 45 64)
                                 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                   (s03-source-edge-environment prior pins common)))) 0))
                            (d (4vec-concat 64 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge
                                 (s03-source-edge-environment prior pins common)))) 0))))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        member-equal (:e equal) binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
