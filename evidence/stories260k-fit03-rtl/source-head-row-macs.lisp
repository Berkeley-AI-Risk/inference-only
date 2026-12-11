(in-package "SV")
(include-book "source-head-slot-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-dot-range"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-run-configured-tied-logit-row (slots prior row col)
  (if (endp slots) (mv prior nil t)
    (b* ((common (s260-source-configuration))
         (pins (car slots))
         (weight (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))
         (activation (s03-physical-final-normalization-word col prior))
         (next (s03-service-state-after-pins pins prior common))
         ((mv last operands released) (s03-run-configured-tied-logit-row (cdr slots) next row (1+ col))))
      (mv last (cons (cons weight activation) operands)
          (and (true-listp pins) (equal (len pins) 8) (unsigned-byte-p 16 activation)
               (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) 0 row col)
               released)))))

(defthmd s03-the-configured-row-has-one-operand-pair-per-eight-clock-slot
  (equal (len (mv-nth 1 (s03-run-configured-tied-logit-row slots prior row col))) (len slots))
  :hints (("Goal" :induct (s03-run-configured-tied-logit-row slots prior row col)
           :in-theory (enable s03-run-configured-tied-logit-row len))))

(local (defthmd s03-the-physical-mac-slot-writes-the-word-from-the-fold-recurrence
  (b* ((common (s260-source-configuration))
       (dot (s03-physical-logit-row row prior))
       (weight (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))
       (activation (s03-physical-final-normalization-word col prior))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (true-listp pins) (equal (len pins) 8)
                  (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) 0 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 16 activation))
      (and (equal (s03-physical-logit-row row next) (loghead 40 (s03-tied-logit-mac-word dot weight activation)))
           (unsigned-byte-p 40 (s03-physical-logit-row row next)))))
  :hints (("Goal"
           :use (stories260k-fit03-eight-configured-source-clocks-with-released-coordinates-retire-one-exact-tied-logit-mac
                 (:instance stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                            (dot (s03-physical-logit-row row prior))
                            (coefficient (loghead 10 (nth (+ (* 64 row) col) (s260-trained-rom-words :weights))))
                            (activation (s03-physical-final-normalization-word col prior))))
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-physical-logit-row-folds-the-actual-trained-lane-inputs-in-order
  (b* (((mv last operands released) (s03-run-configured-tied-logit-row slots prior row col))
       (initial (s03-physical-logit-row row prior)))
    (implies (and released (unsigned-byte-p 40 initial))
      (and (s03-head-dot-operands-p operands)
           (equal (s03-physical-logit-row row last) (s03-head-accumulate-mac-words operands initial)))))
  :hints (("Goal" :induct (s03-run-configured-tied-logit-row slots prior row col)
           :in-theory (e/d (s03-run-configured-tied-logit-row s03-head-dot-operands-p
                            s03-head-accumulate-mac-words acl2::loghead-identity)
                           (s03-tied-logit-mac-word s03-physical-logit-row s03-service-state-after-pins
                            s03-released-tied-logit-observations-p s03-head-work-observations
                            s03-physical-final-normalization-word s260-trained-rom-words unsigned-byte-p integer-range-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-physical-mac-slot-writes-the-word-from-the-fold-recurrence (pins (car slots))))))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-64-column-logit-row-starting-at-zero-stores-its-exact-signed-dot
  (b* (((mv last operands released) (s03-run-configured-tied-logit-row slots prior row 0)))
    (implies (and released (equal (len slots) 64) (equal (s03-physical-logit-row row prior) 0))
      (equal (logext 40 (s03-physical-logit-row row last)) (s03-head-reference-dot-sum operands))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-physical-logit-row-folds-the-actual-trained-lane-inputs-in-order (col 0))
                 (:instance s03-the-configured-row-has-one-operand-pair-per-eight-clock-slot (col 0))
                 (:instance stories260k-fit03-all-sixty-four-tied-logit-macs-fit-and-decode-to-the-exact-signed-reference-dot
                            (operands (mv-nth 1 (s03-run-configured-tied-logit-row slots prior row 0)))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
