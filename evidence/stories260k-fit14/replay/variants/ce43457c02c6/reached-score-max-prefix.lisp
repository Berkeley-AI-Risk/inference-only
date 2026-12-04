(in-package "ACL2")
(include-book "reached-score-maximum" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-score-maximum-prefix (n ell pos base rom tape)
 (s14-reference-span (* 3 n) 0 (nth 4 (tp-attend ell pos)) base rom tape))
(defthmd s14-real-score-rescale-span-always-increases-a-head-maximum
 (implies (and (natp n) (natp r) (natp ell) (natp pos) (natp h))
   (<= (tp-read (list :max h) ram rom tape)
       (tp-read (list :max h) (s14-reference-span (* 3 n) (* 3 r) (nth 4 (tp-attend ell pos)) ram rom tape) rom tape)))
 :hints (("Goal" :use (s14-real-head-maximum-only-increases-during-rescale
       (:instance s14-real-score-cells-follow-the-original-program-order (phase :scale)))
  :in-theory (e/d (s14-score-phase-width s14-score-phase-block) (s14-run-score-cells tp-read tp-attend s14-reference-span)) :do-not-induct t)))
(defthmd s14-real-score-maxima-at-partial-rows-are-between-their-entry-and-end-values
 (implies (and (natp n) (natp m) (<= n m) (natp ell) (natp pos) (natp h))
  (let ((initial (tp-read (list :max h) ram rom tape))
    (partial (tp-read (list :max h) (s14-score-maximum-prefix n ell pos ram rom tape) rom tape))
    (end (tp-read (list :max h) (s14-score-maximum-prefix m ell pos ram rom tape) rom tape)))
   (and (<= initial partial) (<= partial end))))
 :hints (("Goal" :use ((:instance s14-real-score-rescale-span-always-increases-a-head-maximum (r 0))
    (:instance s14-real-score-rescale-span-always-increases-a-head-maximum (r n) (n (- m n))
       (ram (s14-score-maximum-prefix n ell pos ram rom tape)))
    (:instance s14-reference-span-split (i 0) (n (* 3 n)) (m (* 3 (- m n))) (block (nth 4 (tp-attend ell pos)))))
   :in-theory (e/d (s14-score-maximum-prefix) (tp-read s14-reference-span tp-attend)) :do-not-induct t)))
(defthmd s14-complete-score-maximum-prefix-is-the-reached-state
 (implies (and (natp ell) (natp pos))
  (equal (s14-score-maximum-prefix (* 8 (1+ pos)) ell pos (s14-reached-before-score-max ell pos rom tape) rom tape)
      (s14-reached-probability-entry ell pos rom tape)))
 :hints (("Goal" :use (s14-score-rescale-finishes-at-the-real-probability-entry
     (:instance s14-reference-span-is-the-m1-block-suffix (n (* 24 (1+ pos))) (block (nth 4 (tp-attend ell pos))) (ram (s14-reached-before-score-max ell pos rom tape)))
     (:instance s14-real-score-block-counts (phase :scale)))
   :in-theory (e/d (s14-score-maximum-prefix s14-score-phase-state s14-score-phase-block s14-score-phase-width)
        (s14-reached-before-score-max s14-reached-probability-entry s14-reached-score-entry tp-run-plan tp-attend tp-run-block tp-count s14-reference-span
           s14-reference-span-is-the-m1-block-suffix)) :do-not-induct t)))
(defthm s14-every-reached-score-max-retirement-including-its-sentinel-fits-the-signed48-head-bank
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp n) (<= n (* 8 (1+ pos))))
  (let* ((in (s14-reached-before-score-max ell pos rom tape)) (out (s14-score-maximum-prefix n ell pos in rom tape))
         (value (tp-read (list :max h) out rom tape)))
    (and (s14-integer-between value -1099511627776 11863040) (signed-byte-p 48 value))))
 :hints (("Goal" :use ((:instance s14-real-score-maxima-at-partial-rows-are-between-their-entry-and-end-values (m (* 8 (1+ pos))) (ram (s14-reached-before-score-max ell pos rom tape)))
        s14-complete-score-maximum-prefix-is-the-reached-state s14-reached-initial-head-maximum-is-the-real-sentinel
        (:instance s14-every-reached-head-max-bounds-the-score-within-the-fitted-width (j 0)))
  :in-theory (e/d (s14-integer-between s14-mag-at-most signed-byte-p) (s14-score-maximum-prefix s14-reached-before-score-max s14-reached-probability-entry tp-read))
  :do-not-induct t)) :rule-classes nil)
