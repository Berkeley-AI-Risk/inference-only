(in-package "ACL2")
(include-book "score-max-fold" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-reached-before-score-max (ell pos rom tape)
 (s14-score-phase-state :dot ell pos (s14-score-phase-state :clear ell pos (s14-reached-score-entry ell pos rom tape) rom tape) rom tape))
(defthmd s14-score-rescale-finishes-at-the-real-probability-entry
 (and (equal (tp-run-plan (take 3 (nthcdr 2 (tp-attend ell pos))) (s14-reached-score-entry ell pos rom tape) rom tape)
             (s14-reached-probability-entry ell pos rom tape))
      (equal (s14-score-phase-state :scale ell pos (s14-reached-before-score-max ell pos rom tape) rom tape)
             (s14-reached-probability-entry ell pos rom tape)))
 :hints (("Goal" :in-theory (e/d (s14-reached-score-entry s14-reached-probability-entry s14-attention-before-prob s14-reached-before-score-max
           s14-score-phase-state s14-score-phase-block tp-run-plan tp-attend tp-block)
          (tp-run-block tp-count s14-reached-attention-entry s14-reference-span-is-the-m1-block-suffix)) :do-not-induct t)))
(local (defthm s14-score-dot-blocks-do-not-touch-the-max-register
 (let ((bls (tp-attend ell pos)))
  (and (s14-body-does-not-write-bank (cadr (nth 2 bls)) :max)
       (s14-body-does-not-write-bank (cadr (nth 2 (cdr bls))) :max)))
 :hints (("Goal" :in-theory (enable tp-attend tp-block s14-body-does-not-write-bank)))))
(defthmd s14-reached-initial-head-maximum-is-the-real-sentinel
 (implies (and (natp h) (< h 8))
 (equal (tp-read (list :max h) (s14-reached-before-score-max ell pos rom tape) rom tape) -1099511627776))
 :hints (("Goal" :use ((:instance s14-reference-span-is-the-m1-block-suffix (n 16) (block (cadr (tp-attend ell pos)))
              (ram (tp-run-block (tp-count (car (tp-attend ell pos))) (car (tp-attend ell pos)) (s14-reached-attention-entry ell pos rom tape) rom tape)))
            (:instance s14-actual-score-head-initializer-writes-the-sentinel-at-each-selected-head (i 0) (n 8)
             (ram (tp-run-block (tp-count (car (tp-attend ell pos))) (car (tp-attend ell pos)) (s14-reached-attention-entry ell pos rom tape) rom tape))))
  :in-theory (e/d (s14-reached-before-score-max s14-score-phase-state s14-score-phase-block s14-reached-score-entry tp-run-plan
          s14-any-unwritten-array-survives-an-entire-m1-block)
     (tp-attend tp-run-block tp-count tp-read s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-body-does-not-write-bank s14-reached-attention-entry))
  :expand ((:free (bls) (take 2 bls)) (:free (bls) (take 1 bls))) :do-not-induct t)))
(defthmd s14-every-reached-probability-entry-score-is-bounded
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp j) (<= j pos))
  (s14-mag-at-most (tp-read (list :score h j) (s14-reached-probability-entry ell pos rom tape) rom tape) 11863040))
 :hints (("Goal" :use (s14-all-reached-score-dots-and-rescaled-writes-fit-with-no-data-premises s14-score-rescale-finishes-at-the-real-probability-entry)
   :in-theory (theory 'minimal-theory) :do-not-induct t)))
(local (defun s14-bounded-score-row-induction (n r) (if (zp n) r (s14-bounded-score-row-induction (1- n) (1+ r)))))
(defthmd s14-all-stored-head-scores-at-the-real-probability-entry-obey-the-upper-bound
 (implies (and (natp n) (natp r) (natp h) (< h 8) (natp ell) (< ell 5) (natp pos) (< pos 128))
  (s14-stored-head-scores-below n r h pos (s14-reached-probability-entry ell pos rom tape) rom tape 11863040))
 :hints (("Goal" :induct (s14-bounded-score-row-induction n r)
  :in-theory (e/d (s14-stored-head-scores-below s14-flat-score-key) (tp-read s14-score-head s14-score-time s14-reached-probability-entry)))
   ("Subgoal *1/2" :use (s14-flat-score-index-recomposes (:instance s14-every-reached-probability-entry-score-is-bounded (j (s14-score-time r pos))))
    :in-theory (e/d (s14-mag-at-most s14-integer-between s14-stored-head-scores-below s14-flat-score-key)
      (tp-read s14-score-head s14-score-time s14-reached-probability-entry s14-score-slot-index)) :do-not-induct t)))
(local (defthmd s14-run-reached-rescales-to-probability-entry
 (implies (and (natp pos) (natp ell)) (equal (s14-run-score-cells (* 8 (1+ pos)) 0 :scale ell pos
    (s14-reached-before-score-max ell pos rom tape) rom tape) (s14-reached-probability-entry ell pos rom tape)))
 :hints (("Goal" :use ((:instance s14-real-score-cells-follow-the-original-program-order (phase :scale) (n (* 8 (1+ pos))) (r 0)
              (ram (s14-reached-before-score-max ell pos rom tape))) s14-score-rescale-finishes-at-the-real-probability-entry)
      :in-theory (e/d (s14-score-phase-width s14-score-phase-state s14-reference-span-is-the-m1-block-suffix)
        (tp-read tp-count tp-run-block tp-run-plan tp-attend s14-reference-span s14-score-phase-block s14-run-score-cells
          s14-reached-before-score-max s14-reached-probability-entry s14-reached-score-entry)) :do-not-induct t))))
(defthmd s14-every-reached-head-max-bounds-the-score-within-the-fitted-width
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp j) (<= j pos))
  (let* ((entry (s14-reached-probability-entry ell pos rom tape)) (score (tp-read (list :score h j) entry rom tape))
       (maximum (tp-read (list :max h) entry rom tape)))
     (and (s14-mag-at-most maximum 11863040) (<= score maximum))))
 :hints (("Goal" :use ((:instance s14-actual-head-maximum-never-exceeds-the-upper-bound-of-its-stored-scores (upper 11863040) (r 0)
       (n (* 8 (1+ pos))) (ram (s14-reached-before-score-max ell pos rom tape))) s14-run-reached-rescales-to-probability-entry
      (:instance s14-all-stored-head-scores-at-the-real-probability-entry-obey-the-upper-bound (r 0) (n (* 8 (1+ pos))))
      s14-reached-initial-head-maximum-is-the-real-sentinel s14-score-rescale-finishes-at-the-real-probability-entry
      (:instance s14-complete-score-rescale-dominates-the-actual-stored-head-score (ram (s14-reached-before-score-max ell pos rom tape)))
      s14-every-reached-probability-entry-score-is-bounded)
   :in-theory (e/d (s14-mag-at-most s14-integer-between) (s14-run-score-cells s14-score-phase-state s14-stored-head-scores-below tp-read tp-run-plan tp-attend
     s14-reached-before-score-max s14-reached-probability-entry s14-reached-score-entry)) :do-not-induct t)))
(defthm s14-every-real-attention-lut-difference-is-nonnegative-and-fits-before-clamping
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp j) (<= j pos))
  (let* ((entry (s14-reached-probability-entry ell pos rom tape)) (maximum (tp-read (list :max h) entry rom tape))
         (delta (s14-score-difference h j entry rom tape)) (index (max 0 (min 4096 delta))))
     (and (signed-byte-p 48 maximum) (s14-integer-between delta 0 23726080) (signed-byte-p 48 delta)
          (s14-integer-between index 0 4096))))
 :hints (("Goal" :use (s14-every-reached-head-max-bounds-the-score-within-the-fitted-width s14-every-reached-probability-entry-score-is-bounded)
     :in-theory (e/d (s14-score-difference s14-mag-at-most s14-integer-between s14-m1-op tp-value signed-byte-p)
       (tp-read s14-reached-probability-entry)) :do-not-induct t)) :rule-classes nil)
