(in-package "SV")
(include-book "source-final-normalization-completed-lane"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-final-gain-scan-cursor (lane pos)
  (if (< lane 64) (list 1 0 94 0 lane 0 0 0 pos pos)
    (list 1 0 98 0 0 0 0 0 pos pos)))

(local (defthmd s03-a-released-final-gain-row-moves-to-the-next-lane-or-the-head
  (implies (unsigned-byte-p 6 lane)
    (and (equal (s03-final-gain-scan-cursor lane pos) (list 1 0 94 0 lane 0 0 0 pos pos))
         (equal (s03-final-normalization-cursor-successor 97 7 lane pos)
                (s03-final-gain-scan-cursor (1+ lane) pos))))
  :hints (("Goal"
           :in-theory (enable s03-final-gain-scan-cursor s03-final-normalization-cursor-successor
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-a-152-clock-final-gain-row-extends-the-completed-lane-prefix-and-frames-its-inputs
  (b* ((common (s260-source-configuration))
       (entry (s03-final-gain-scan-cursor lane pos))
       (end (s03-final-gain-scan-cursor (1+ lane) pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 152)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-normalization-prefix-matches-p lane prior normalized tape))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (s03-normalization-prefix-matches-p (1+ lane) next normalized tape))))
  :hints (("Goal"
           :use (s03-a-released-final-gain-row-moves-to-the-next-lane-or-the-head
                 stories260k-fit03-152-released-final-normalization-clocks-complete-the-next-reference-lane)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun s03-follow-the-final-gain-scan (n lane pins prior common)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane pins prior)
    (s03-follow-the-final-gain-scan (1- n) (1+ lane) (nthcdr 152 pins)
       (s03-service-state-after-pins (take 152 pins) prior common) common))))

(local (defthm s03-a-final-gain-scan-window-has-one-152-clock-slot-per-live-lane
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane)
         (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 152 (* 152 n)) (equal (- (* 152 n) 152) (* 152 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-the-empty-final-gain-scan-has-no-source-pins
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 152 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(defthmd s03-each-released-final-gain-scan-completes-its-reference-lane-range
  (b* ((common (s260-source-configuration))
       (entry (s03-final-gain-scan-cursor lane pos))
       (end (s03-final-gain-scan-cursor (+ lane n) pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (natp n) (natp lane) (<= (+ lane n) 64)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) (* 152 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-normalization-prefix-matches-p lane prior normalized tape))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-normalization-prefix-matches-p (+ lane n) next normalized tape)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal" :induct (s03-follow-the-final-gain-scan n lane pins prior (s260-source-configuration))
           :in-theory (union-theories '((:induction s03-follow-the-final-gain-scan)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-final-gain-scan-window-has-one-152-clock-slot-per-live-lane
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 152) (common (s260-source-configuration)))
                 (:instance s03-a-152-clock-final-gain-row-extends-the-completed-lane-prefix-and-frames-its-inputs
                            (pins (take 152 pins)))))
          ("Subgoal *1/1"
           :use s03-the-empty-final-gain-scan-has-no-source-pins
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+ (:e <) (:e zp) (:e binary-+) (:e binary-*)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-no-completed-final-lanes-are-required-on-entry-to-the-first-gain-row
  (s03-normalization-prefix-matches-p 0 prior normalized tape)
  :hints (("Goal"
           :expand ((s03-normalization-prefix-matches-p 0 prior normalized tape))
           :in-theory (enable unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(defthm stories260k-fit03-the-fully-released-final-gain-scan-establishes-the-physical-vocabulary-head-input
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 94 0 0 0 0 0 pos pos))
       (end (list 1 0 98 0 0 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 9728)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-physical-normalization-matches-reference-p next (s03-completed-final-normalization tape) tape)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-each-released-final-gain-scan-completes-its-reference-lane-range (n 64) (lane 0))
                 (:instance s03-no-completed-final-lanes-are-required-on-entry-to-the-first-gain-row
                            (normalized (s03-completed-final-normalization tape)))
                 (:instance stories260k-fit03-all-64-completed-final-normalization-lanes-establish-the-vocabulary-head-input-relation
                            (prior (s03-service-state-after-pins pins prior (s260-source-configuration)))
                            (normalized (s03-completed-final-normalization tape))))
           :in-theory (union-theories '(s03-final-gain-scan-cursor (:e equal) (:e <) (:e natp) (:e binary-+) (:e binary-*))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
