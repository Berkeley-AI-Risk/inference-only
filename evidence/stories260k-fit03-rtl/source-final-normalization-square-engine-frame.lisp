(in-package "SV")
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-engine-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-one-square-row-preserves-the-idle-engine-and-reaches-the-next-scan-cursor
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (s03-final-square-scan-cursor lane pos))
       (expected (s03-final-square-scan-cursor (1+ lane) pos))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (unsigned-byte-p 6 lane) (member-eq engine '(:root :divider))
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-typed-idle-engine-p engine regs))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 91)))
           :in-theory (e/d (s03-final-square-scan-cursor s03-final-normalization-cursor-successor
                            unsigned-byte-p integer-range-p member-equal)
                           (s03-service-state-after-pins s03-pre-head-saved-cursor s03-iterative-engine-saved
                            s03-released-uncancelled-core-pin-prefix-p s14-progress-domain s03-typed-idle-engine-p))
           :do-not-induct t))))

(local (defun s03-follow-idle-engine-through-square-rows (n lane pins prior common)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane pins prior)
    (s03-follow-idle-engine-through-square-rows (1- n) (1+ lane) (nthcdr 8 pins)
         (s03-service-state-after-pins (take 8 pins) prior common) common))))

(local (defthm s03-a-nonempty-square-run-uses-eight-pins-and-advances-one-of-the-64-lanes
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane)
         (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 8 (* 8 n))
         (equal (- (* 8 n) 8) (* 8 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-a-zero-row-square-run-has-no-pins
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 8 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(defthm stories260k-fit03-every-released-square-row-preserves-either-idle-iterative-engine-without-assuming-arithmetic-values
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (s03-final-square-scan-cursor lane pos))
       (expected (s03-final-square-scan-cursor (+ lane n) pos))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (natp n) (natp lane) (<= (+ lane n) 64) (member-eq engine '(:root :divider))
                  (true-listp pins) (equal (len pins) (* 8 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-typed-idle-engine-p engine regs))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal" :induct (s03-follow-idle-engine-through-square-rows n lane pins prior common)
           :in-theory (union-theories '((:induction s03-follow-idle-engine-through-square-rows)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-square-run-uses-eight-pins-and-advances-one-of-the-64-lanes
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-one-square-row-preserves-the-idle-engine-and-reaches-the-next-scan-cursor
                            (pins (take 8 pins)))))
          ("Subgoal *1/1"
           :use (s03-a-zero-row-square-run-has-no-pins)
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
