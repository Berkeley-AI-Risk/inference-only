; The original TP-ATTEND score and maximum values fit their observer lanes
; at the selected read clock, including reads after some rows have retired.
(in-package "ACL2")

(include-book "reached-score-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "reached-score-maximum" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable tp-read tp-write tp-run-plan tp-run-block tp-decode
                          tp-transaction tp-count tp-attend s14-reference-span
                          s14-reached-score-entry s14-reached-probability-entry
                          (tau-system))))

(defthmd s14-score-mac-source-fits-signed40-at-every-actual-read
  (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5)
                (natp h) (< h 8) (natp j) (<= j pos) (natp k) (< k 8))
    (let* ((entry (s14-reached-score-entry ell pos rom tape))
           (clear (s14-score-phase-state :clear ell pos entry rom tape))
           (block (nth 3 (tp-attend ell pos)))
           (ram (s14-reference-span (s14-att-mac-index h j k pos) 0 block clear rom tape)))
      (signed-byte-p 40 (tp-read (list :score h j) ram rom tape))))
  :hints (("Goal"
    :use ((:instance s14-reference-span-split
            (n (* 8 (s14-score-slot-index h j pos))) (m k) (i 0)
            (block (nth 3 (tp-attend ell pos)))
            (ram (s14-score-phase-state :clear ell pos
                   (s14-reached-score-entry ell pos rom tape) rom tape)))
          (:instance s14-every-score-dot-retirement-at-a-reached-head-and-causal-time-fits-the-score-bank (n k)))
    :in-theory (e/d (s14-real-score-mac-row-start s14-att-mac-index s14-score-slot-index)
                    (s14-score-phase-state s14-reference-span-split signed-byte-p))
    :do-not-induct t)))

(local
 (defthmd s14-probability-block-operand-banks-are-distinct-from-every-destination
   (implies (and (natp index) (< index 3))
     (not (member-eq (caadr (nth index '((:sub (:a) (:max i) (:score i j))
                                        (:lut (:prob i j) (:a))
                                        (:add (:sum i) (:sum i) (:prob i j)))))
                     '(:score :max))))
   :hints (("Goal" :cases ((equal index 0) (equal index 1) (equal index 2))
     :in-theory (enable nth)
     :do-not-induct t))))

(local
 (defthmd s14-probability-block-never-writes-a-score-or-head-maximum
   (not (member-eq
         (car (nth 2 (tp-transaction (tp-decode (nth 5 (tp-attend ell pos)) index)
                                     ram rom tape)))
         '(:score :max)))
   :hints (("Goal"
     :use ((:instance s14-m1-decode-and-transaction-preserve-destination-bank
             (block (nth 5 (tp-attend ell pos))) (i index))
           (:instance s14-probability-block-operand-banks-are-distinct-from-every-destination
             (index (mod (nfix index) 3)))
           (:instance integerp-mod (m (nfix index)) (n 3))
           (:instance mod-type (x (nfix index)) (y 3))
           (:instance mod-bounded-by-modulus (x (nfix index)) (y 3)))
     :in-theory (e/d (tp-attend tp-block natp) (tp-decode tp-transaction nth mod))
     :do-not-induct t))))

(defthmd s14-original-probability-prefix-preserves-every-score-and-head-maximum
  (implies (and (consp (cdr addr)) (member-eq (car addr) '(:score :max)))
    (equal (tp-read addr (s14-reference-span n index (nth 5 (tp-attend ell pos)) ram rom tape) rom tape)
           (tp-read addr ram rom tape)))
  :hints (("Goal"
    :induct (s14-reference-span n index (nth 5 (tp-attend ell pos)) ram rom tape)
    :in-theory (e/d ((:induction s14-reference-span))
                    (tp-read tp-write tp-decode tp-transaction)))
   ("Subgoal *1/1"
    :expand ((s14-reference-span n index (nth 5 (tp-attend ell pos)) ram rom tape)))
   ("Subgoal *1/2"
    :expand ((s14-reference-span n index (nth 5 (tp-attend ell pos)) ram rom tape))
    :use (s14-probability-block-never-writes-a-score-or-head-maximum
          (:instance s14-read-an-indexed-bank-survives-different-bank-write
            (dst (nth 2 (tp-transaction (tp-decode (nth 5 (tp-attend ell pos)) index)
                                        ram rom tape)))
            (value (nth 3 (tp-transaction (tp-decode (nth 5 (tp-attend ell pos)) index)
                                          ram rom tape))))))))

(defthmd s14-probability-difference-source-values-fit-signed40-and-signed48-at-every-prefix
  (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5)
                (natp h) (< h 8) (natp j) (<= j pos))
    (let* ((entry (s14-reached-probability-entry ell pos rom tape))
           (ram (s14-reference-span n 0 (nth 5 (tp-attend ell pos)) entry rom tape)))
      (and (signed-byte-p 40 (tp-read (list :score h j) ram rom tape))
           (signed-byte-p 48 (tp-read (list :max h) ram rom tape)))))
  :hints (("Goal"
    :use (s14-every-reached-probability-entry-score-is-bounded
          s14-every-reached-head-max-bounds-the-score-within-the-fitted-width
          (:instance s14-original-probability-prefix-preserves-every-score-and-head-maximum
            (addr (list :score h j)) (index 0)
            (ram (s14-reached-probability-entry ell pos rom tape)))
          (:instance s14-original-probability-prefix-preserves-every-score-and-head-maximum
            (addr (list :max h)) (index 0)
            (ram (s14-reached-probability-entry ell pos rom tape))))
    :in-theory (enable s14-mag-at-most s14-integer-between signed-byte-p integer-range-p)
    :do-not-induct t)))
