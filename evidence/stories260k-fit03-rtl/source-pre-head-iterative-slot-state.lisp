(in-package "SV")
(include-book "source-pre-head-iterative-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-iterative-slot-registers (engine age x d idle)
  (if (equal engine :root) (s14-root-slot-state age x idle)
    (s14-div-slot-state age x d idle)))

(defund s03-iterative-slot-operand-domain-p (engine x d)
  (if (equal engine :root) (unsigned-byte-p 45 x)
    (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (not (equal d 0)))))

(defund s03-iterative-clock-issue-operands-match-p (engine age pre x d)
  (implies (equal age 2)
    (if (equal engine :root)
        (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) x)
      (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
           (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d)))))

(local (defthmd s03-the-typed-idle-layout-is-the-canonical-initial-state-for-either-selected-engine
  (implies (and (s03-typed-idle-engine-p engine idle) (s03-iterative-slot-operand-domain-p engine x d))
    (if (equal engine :root)
        (and (equal idle (s14-root-cold (nth 1 idle) (nth 2 idle) (nth 3 idle)
                                       (nth 4 idle) (nth 6 idle) (nth 7 idle)))
             (s14-root-idle-inputsp (nth 1 idle) (nth 2 idle) (nth 3 idle)
                                    (nth 4 idle) (nth 6 idle) (nth 7 idle) x))
      (and (equal idle (s14-div-cold (nth 1 idle) (nth 2 idle) (nth 3 idle) (nth 4 idle)
                                    (nth 5 idle) (nth 6 idle) (nth 7 idle) (nth 9 idle) (nth 10 idle)))
           (s14-div-idle-inputsp (nth 1 idle) (nth 2 idle) (nth 3 idle) (nth 4 idle)
                                 (nth 5 idle) (nth 6 idle) (nth 7 idle) (nth 9 idle) (nth 10 idle) x d)
           (not (equal d 0)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s03-iterative-slot-operand-domain-p
                                        s14-root-idle-inputsp s14-div-idle-inputsp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (other (if (equal engine :root) :divider :root))
       (other-regs (s03-iterative-engine-saved other prior)))
    (implies (and (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-eq engine '(:root :divider))
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine idle) (s03-typed-idle-engine-p other other-regs)
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle))
                  (s03-iterative-clock-issue-operands-match-p engine age pre x d))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved engine next)
                  (s03-iterative-slot-registers engine (1+ age) x d idle))
           (equal (s03-iterative-engine-saved other next) other-regs)
           (implies (< age 127)
             (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after))))))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use (s03-the-typed-idle-layout-is-the-canonical-initial-state-for-either-selected-engine
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins))
                 (:instance stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
                            (engine (if (equal engine :root) :divider :root)))
                 (:instance s03-a-released-divider-clock-with-a-matching-operand-at-issue-advances-without-fault
                            (iter (nth 1 idle)) (neg (nth 2 idle)) (zero (nth 3 idle))
                            (divisor (nth 4 idle)) (shift (nth 5 idle)) (q (nth 6 idle))
                            (remn (nth 7 idle)) (value (nth 9 idle)) (fault (nth 10 idle)))
                 (:instance s03-a-released-root-clock-with-a-matching-operand-at-issue-advances-without-fault
                            (rad x) (iter (nth 1 idle)) (shift (nth 2 idle)) (remn (nth 3 idle))
                            (root (nth 4 idle)) (value (nth 6 idle)) (fault (nth 7 idle))))
           :in-theory (union-theories '(s03-iterative-slot-registers s03-iterative-opcode
                                        s03-iterative-clock-issue-operands-match-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-an-iterative-slot-starts-at-its-idle-registers
  (equal (s03-iterative-slot-registers engine 0 x d idle) idle)
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-slot-registers s14-root-slot-state s14-div-slot-state
                                        (:e <) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
