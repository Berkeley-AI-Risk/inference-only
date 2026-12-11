(in-package "SV")
(include-book "source-pre-head-unselected-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-slot-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-input-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-typed-idle-engine-p (engine regs)
  (if (equal engine :root)
      (and (equal regs (s14-root-cold (nth 1 regs) (nth 2 regs) (nth 3 regs)
                                    (nth 4 regs) (nth 6 regs) (nth 7 regs)))
           (s14-root-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs)
                                 (nth 4 regs) (nth 6 regs) (nth 7 regs) 0))
    (and (equal regs (s14-div-cold (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs)
                                  (nth 5 regs) (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs)))
         (s14-div-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs)
                              (nth 5 regs) (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs) 0 0))))

(local (defthmd s03-the-no-request-no-consume-inputs-evaluate-as-age-zero
  (implies (member-eq engine '(:root :divider))
    (equal (svexlist-eval (s260-arithmetic-eqs engine)
                         (s03-iterative-slot-input-env engine regs 0 0 0 0))
           (if (equal engine :root) (s14-root-slot-edge 0 0 regs)
             (s14-div-slot-edge 0 0 0 regs))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        s14-root-slot-edge s14-div-slot-edge s14-root-edge s14-div-edge
                                        (:e s14-slow-requests) (:e s260-arithmetic-eqs)
                                        (:e s260-arithmetic-input-names) (:e strip-cars)
                                        member-equal (:e equal) (:e eql) binary-append car-cons cdr-cons
                                        nth (:e zp) (:e binary-+) return-last)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-typed-idle-iterative-clock-is-ready-and-holds-all-words
  (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs))
    (equal (svexlist-eval (s260-arithmetic-eqs engine)
                         (s03-iterative-slot-input-env engine regs 0 0 0 0))
           (cons 1 regs)))
  :hints (("Goal" :cases ((equal engine :root)) :do-not '(preprocess)
           :use (s03-the-no-request-no-consume-inputs-evaluate-as-age-zero
                 (:instance s14-root-fitted-clock-at-every-slot-age
                            (age 0) (rad 0) (iter (nth 1 regs)) (shift (nth 2 regs)) (remn (nth 3 regs))
                            (root (nth 4 regs)) (value (nth 6 regs)) (fault (nth 7 regs)))
                 (:instance s14-div-fitted-clock-at-every-slot-age
                            (age 0) (x 0) (d 0) (iter (nth 1 regs)) (neg (nth 2 regs)) (zero (nth 3 regs))
                            (divisor (nth 4 regs)) (shift (nth 5 regs)) (q (nth 6 regs)) (remn (nth 7 regs))
                            (value (nth 9 regs)) (fault (nth 10 regs))))
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-slot-state s14-div-slot-state
                                        member-equal (:e unsigned-byte-p) (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (regs (s03-iterative-engine-saved engine prior))
       (op (s03-head-contact "op" pre)))
    (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 4 op)
                  (not (equal op (s03-iterative-opcode engine)))
                  (equal (car pins) 1) (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine regs))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use (s03-the-physical-iterative-inputs-append-the-child-ports-and-released-saved-registers
                 stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                 (:instance stories260k-fit03-a-released-source-edge-delivers-no-request-or-consume-to-an-unselected-iterative-unit
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-typed-idle-iterative-clock-is-ready-and-holds-all-words
                            (regs (s03-iterative-engine-saved engine prior)))
                 (:instance stories260k-fit03-the-iterative-slot-transition-ignores-either-operand-outside-the-request-clock
                            (regs (s03-iterative-engine-saved engine prior)) (x 0) (d 0) (consume 0)
                            (old-x (4vec-concat (if (equal engine :root) 45 64)
                                      (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                        (s03-source-edge-environment prior pins common)))) 0))
                            (old-d (4vec-concat 64 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior pins common)))) 0))))
           :in-theory (union-theories '(s03-iterative-slot-input-env s03-iterative-slot-input-words
                                        svexlist-eval-of-cons member-equal (:e equal) (:e s260-arithmetic-eqs)
                                        binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
