(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (entry (list 1 0 pc age i j k ell pos limit))
       (opcode (car (s14-progress-decode pc pos)))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (< pc 98) (not (equal opcode (s03-iterative-opcode engine)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal"
           :use (stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
                            (pins pin)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(local (defthmd s03-a-fast-decoded-operation-does-not-select-either-iterative-engine
  (implies (and (member-eq engine '(:root :divider)) (not (member-equal op '(2 9 11))))
    (not (equal op (s03-iterative-opcode engine))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal)) (theory 'minimal-theory))))))

(local (defun s03-follow-fast-ages-without-an-iterative-engine (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-fast-ages-without-an-iterative-engine (cdr pins) next common (1+ age))))))

(local (defthm s03-a-nonempty-fast-prefix-takes-its-first-pin-before-the-retirement-clock
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (+ 1 age)) (<= (+ (+ 1 age) (len (cdr pins))) 7)))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthmd s03-a-released-prefix-of-a-fast-pre-head-instruction-frames-either-idle-iterative-engine
  (b* ((entry (list 1 0 pc age i j k ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (natp age) (<= (+ age (len pins)) 7)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal" :induct (s03-follow-fast-ages-without-an-iterative-engine pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-fast-ages-without-an-iterative-engine))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-fast-prefix-takes-its-first-pin-before-the-retirement-clock
                 (:instance s03-a-fast-decoded-operation-does-not-select-either-iterative-engine
                            (op (car (s14-progress-decode pc pos))))
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin (car pins)))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (pin (car pins))))
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-complete-released-fast-pre-head-instruction-preserves-either-idle-engine
  (b* ((entry (list 1 0 pc 0 i j k ell pos limit))
       (terminal (list 1 0 pc 7 i j k ell pos limit))
       (after (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-iterative-engine-saved engine after) regs)
           (equal (s03-pre-head-saved-cursor after) (cadr (s14-progress-row terminal 91)))
           (s14-progress-domain (cadr (s14-progress-row terminal 91))))))
  :hints (("Goal"
           :use ((:instance s03-a-fast-decoded-operation-does-not-select-either-iterative-engine
                            (op (car (s14-progress-decode pc pos))))
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (pins (nthcdr 7 pins)) (prior (s03-service-state-after-pins (take 7 pins) prior common)))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (age 0) (pins (take 7 pins)))
                 (:instance s03-a-released-prefix-of-a-fast-pre-head-instruction-frames-either-idle-iterative-engine
                            (age 0) (pins (take 7 pins)))
                 (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))
                            (age 7) (pin (car (nthcdr 7 pins))))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))
                            (age 7) (pins (car (nthcdr 7 pins)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
