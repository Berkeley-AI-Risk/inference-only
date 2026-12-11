(in-package "SV")
(include-book "source-final-normalization-square-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-rows/rms-rows" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-final-normalization-activation-bank-matches-p (saved ram rom tape)
  (forall lane
    (implies (unsigned-byte-p 6 lane)
      (let ((x (acl2::tp-read (list :x lane) ram rom tape)))
        (and (signed-byte-p 16 x)
             (equal (s03-physical-pre-normalization-x-word lane saved) (loghead 16 x)))))))

(defund s03-final-square-scan-cursor (lane pos)
  (if (< lane 64) (list 1 0 91 0 lane 0 0 0 pos pos)
    (list 1 0 92 0 0 0 0 0 pos pos)))

(local (defthmd s03-a-live-square-cursor-steps-to-either-the-next-lane-or-the-bias-instruction
  (implies (unsigned-byte-p 6 lane)
    (and (equal (s03-final-square-scan-cursor lane pos) (list 1 0 91 0 lane 0 0 0 pos pos))
         (equal (s03-final-normalization-cursor-successor 91 7 lane pos)
                (s03-final-square-scan-cursor (1+ lane) pos))))
  :hints (("Goal"
           :in-theory (enable s03-final-square-scan-cursor s03-final-normalization-cursor-successor
                              unsigned-byte-p integer-range-p)))))

(local (defthmd s03-one-square-row-refines-the-reference-accumulation-and-keeps-the-bank-relation
  (b* ((after (s03-service-state-after-pins pins prior common))
       (entry (s03-final-square-scan-cursor lane pos))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (updated (acl2::s14-m1-op :mac sum x x))
       (expected (s03-final-square-scan-cursor (1+ lane) pos)))
    (implies (and (unsigned-byte-p 6 lane) (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (acl2::s14-integer-between sum 0 (* lane 1073741824)))
      (and (equal (nth 0 (s03-normalization-scalars t after)) updated)
           (acl2::s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected)
           (s03-final-normalization-activation-bank-matches-p after ram rom tape))))
  :hints (("Goal"
           :use (s03-a-live-square-cursor-steps-to-either-the-next-lane-or-the-bias-instruction
                 (:instance s03-final-normalization-activation-bank-matches-p-necc (saved prior))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior)
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior common) ram rom tape)))
                 (:instance stories260k-fit03-eight-released-square-clocks-retire-one-reference-square-with-the-activation-bank-preserved
                            (probe lane) (x (acl2::tp-read (list :x lane) ram rom tape)))
                 (:instance stories260k-fit03-eight-released-square-clocks-retire-one-reference-square-with-the-activation-bank-preserved
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior common) ram rom tape))
                            (x (acl2::tp-read (list :x lane) ram rom tape))))
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun s03-follow-the-final-square-scan (n lane sum pins prior common ram rom tape)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane sum pins prior)
    (let ((x (acl2::tp-read (list :x lane) ram rom tape)))
      (s03-follow-the-final-square-scan (1- n) (1+ lane) (acl2::s14-m1-op :mac sum x x)
           (nthcdr 8 pins) (s03-service-state-after-pins (take 8 pins) prior common)
           common ram rom tape)))))

(local (defthm s03-a-nonempty-square-scan-window-consumes-eight-pins-and-advances-one-of-the-64-lanes
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane)
         (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 8 (* 8 n))
         (equal (- (* 8 n) 8) (* 8 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-the-reference-square-suffix-is-the-fold-of-one-fetched-word-and-the-rest
  (let ((reference (acl2::s14-rms-scan (acl2::s14-rms-input-sequence lane n ram rom tape) sum))
        (x (acl2::tp-read (list :x lane) ram rom tape)))
    (equal reference
           (if (zp n) sum
             (acl2::s14-rms-scan (acl2::s14-rms-input-sequence (1+ lane) (1- n) ram rom tape)
                                (acl2::s14-m1-op :mac sum x x)))))
  :hints (("Goal"
           :expand ((acl2::s14-rms-input-sequence lane n ram rom tape))
           :in-theory (e/d (acl2::s14-rms-scan)
                           (acl2::tp-read acl2::s14-m1-op acl2::s14-rms-input-sequence))))
  :rule-classes nil))

(local (defthm s03-zero-square-rows-have-an-empty-source-pin-history
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 8 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(defthm stories260k-fit03-the-released-final-square-scan-accumulates-the-entire-reference-activation-range-in-hardware
  (b* ((after (s03-service-state-after-pins pins prior common))
       (entry (s03-final-square-scan-cursor lane pos))
       (expected (s03-final-square-scan-cursor (+ lane n) pos))
       (result (acl2::s14-rms-scan (acl2::s14-rms-input-sequence lane n ram rom tape) sum)))
    (implies (and (natp n) (natp lane) (<= (+ lane n) 64)
                  (true-listp pins) (equal (len pins) (* 8 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (acl2::s14-integer-between sum 0 (* lane 1073741824)))
      (and (equal (nth 0 (s03-normalization-scalars t after)) result)
           (acl2::s14-integer-between result 0 (* (+ lane n) 1073741824))
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected)
           (s03-final-normalization-activation-bank-matches-p after ram rom tape))))
  :hints (("Goal" :induct (s03-follow-the-final-square-scan n lane sum pins prior common ram rom tape)
           :in-theory (union-theories '((:induction s03-follow-the-final-square-scan)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-square-scan-window-consumes-eight-pins-and-advances-one-of-the-64-lanes
                 s03-the-reference-square-suffix-is-the-fold-of-one-fetched-word-and-the-rest
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-one-square-row-refines-the-reference-accumulation-and-keeps-the-bank-relation
                            (pins (take 8 pins)))))
          ("Subgoal *1/1"
           :use (s03-the-reference-square-suffix-is-the-fold-of-one-fetched-word-and-the-rest
                 s03-zero-square-rows-have-an-empty-source-pin-history)
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
