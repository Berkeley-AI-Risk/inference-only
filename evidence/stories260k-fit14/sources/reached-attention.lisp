(in-package "ACL2")
(include-book "cache-plan-range" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "score-blocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom))))
(defun s14-reached-attention-entry (ell pos rom tape)
 (s14-layer-before-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))
(defun s14-reached-score-entry (ell pos rom tape)
 (tp-run-plan (take 2 (tp-attend ell pos)) (s14-reached-attention-entry ell pos rom tape) rom tape))
(defun s14-reached-probability-entry (ell pos rom tape)
 (s14-attention-before-prob ell pos (s14-reached-attention-entry ell pos rom tape) rom tape))
(defthmd s14-reset-reached-ingested-kv-signed16
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (s14-cache-bank-p b) (natp q))
   (signed-byte-p 16 (tp-read (list b layer time q)
                   (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape) rom tape)))
 :hints (("Goal" :use (s14-every-m1-layer-entry-from-empty-ram-has-signed-cache-words
           (:instance s14-cache-words-are-overwritten-by-a16-or-preserved-through-a-whole-layer
                      (ram (s14-reset-layer-entry pos ell rom tape))))
          :in-theory (disable s14-cache-bank-p tp-read tp-run-plan tp-layer s14-layer-after-kv s14-reset-layer-entry signed-byte-p)
          :do-not-induct t)))
(defthmd s14-before-prob-and-score-have-finished-the-kv-ingest
 (let* ((kv (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))
        (rest4 (take 4 (cdr (tp-attend ell pos)))) (init (cadr (tp-attend ell pos))))
  (and (equal (s14-reached-score-entry ell pos rom tape) (tp-run-block (tp-count init) init kv rom tape))
       (equal (s14-reached-probability-entry ell pos rom tape) (tp-run-plan rest4 kv rom tape))))
 :hints (("Goal" :in-theory (e/d (s14-reached-score-entry s14-reached-attention-entry s14-reached-probability-entry
                   s14-attention-before-prob s14-layer-after-kv tp-run-plan tp-attend tp-block)
                    (s14-layer-before-kv s14-reset-layer-entry tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix))
        :do-not-induct t)))
(defthm s14-score-setup-preserves-q-k-and-v
 (let ((a (tp-attend ell pos)))
   (and (s14-plan-does-not-write-bank (take 2 a) :q)
        (s14-body-does-not-write-bank (cadr (cadr a)) :kc)
        (s14-body-does-not-write-bank (cadr (cadr a)) :vc)))
 :hints (("Goal" :in-theory (enable tp-attend tp-block s14-plan-does-not-write-bank s14-body-does-not-write-bank))))
(defthmd s14-reached-cache-words-have-the-signed-range-at-both-arithmetic-entries
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (s14-cache-bank-p b) (natp q))
  (let ((key (list b layer time q)))
   (and (signed-byte-p 16 (tp-read key (s14-reached-score-entry ell pos rom tape) rom tape))
        (signed-byte-p 16 (tp-read key (s14-reached-probability-entry ell pos rom tape) rom tape)))))
 :hints (("Goal" :use (s14-before-prob-and-score-have-finished-the-kv-ingest s14-reset-reached-ingested-kv-signed16)
          :in-theory (e/d (s14-any-unwritten-array-survives-a-real-m1-plan
                      s14-any-unwritten-array-survives-an-entire-m1-block s14-cache-bank-p)
             (tp-read tp-attend s14-plan-does-not-write-bank s14-body-does-not-write-bank tp-run-block tp-run-plan tp-count
              s14-layer-after-kv s14-reached-attention-entry s14-reached-score-entry s14-reached-probability-entry
              s14-reset-layer-entry signed-byte-p s14-reference-span-is-the-m1-block-suffix))
          :do-not-induct t)))
(defthmd s14-reached-score-query-is-a16
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp q) (< q 64))
   (signed-byte-p 16 (tp-read (list :q q) (s14-reached-score-entry ell pos rom tape) rom tape)))
 :hints (("Goal" :use ((:instance s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
                              (i q) (ram (s14-reset-layer-entry pos ell rom tape))))
          :in-theory (e/d (s14-reached-score-entry s14-reached-attention-entry s14-any-unwritten-array-survives-a-real-m1-plan)
                       (tp-read tp-run-plan tp-attend s14-plan-does-not-write-bank s14-layer-before-kv s14-reset-layer-entry signed-byte-p))
          :do-not-induct t)))
(local (defthmd s14-cache-coordinate-natural
 (implies (and (natp h) (natp k)) (natp (+ (* 8 (floor h 2)) k)))
 :hints (("Goal" :use ((:instance floor-bounded-by-/ (x h) (y 2))) :in-theory (disable floor) :do-not-induct t))))
(defthmd s14-model-reset-prefix-discharges-score-dot-inputs
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp k) (natp n) (<= (+ n k) 8))
  (s14-dot-inputsp (s14-score-terms n k h j ell (s14-reached-score-entry ell pos rom tape) rom tape) 16 16))
 :hints (("Goal" :induct (s14-score-terms n k h j ell ram rom tape)
     :in-theory (e/d (s14-score-terms s14-dot-inputsp) (tp-read s14-reached-score-entry signed-byte-p floor)))
         ("Subgoal *1/2" :use (s14-cache-coordinate-natural
                  (:instance s14-reached-score-query-is-a16 (q (+ (* 8 h) k)))
                  (:instance s14-reached-cache-words-have-the-signed-range-at-both-arithmetic-entries
                            (layer ell) (time j) (b :kc) (q (+ (* 8 (floor h 2)) k))))
          :in-theory (e/d (s14-score-terms s14-dot-inputsp s14-cache-bank-p) (tp-read s14-reached-score-entry
                         s14-reached-probability-entry signed-byte-p floor))
          :do-not-induct t)))
(defthmd s14-model-reset-prefix-discharges-entire-causal-value-range
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (natp k))
  (s14-cached-values-are-a16 n j h k ell (s14-reached-probability-entry ell pos rom tape) rom tape))
 :hints (("Goal" :induct (s14-attention-pairs n j h k ell ram rom tape)
    :in-theory (e/d (s14-cached-values-are-a16) (tp-read s14-reached-probability-entry signed-byte-p floor)))
         ("Subgoal *1/2" :use (s14-cache-coordinate-natural
                    (:instance s14-reached-cache-words-have-the-signed-range-at-both-arithmetic-entries
                         (layer ell) (time j) (b :vc) (q (+ (* 8 (floor h 2)) k))))
          :in-theory (e/d (s14-cached-values-are-a16 s14-cache-bank-p) (tp-read s14-reached-probability-entry
                        s14-reached-score-entry signed-byte-p floor))
          :do-not-induct t)))
(defthm s14-trained-attention-div-and-output-widths-from-reset-no-data-premises
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp k) (< k 8))
  (let* ((rom (stories260k-fixed-rom)) (entry (s14-reached-attention-entry ell pos rom tape))
         (pre-div (s14-attention-score-suffix-state 3 ell pos (s14-reached-probability-entry ell pos rom tape) rom tape))
         (out (tp-run-plan (tp-attend ell pos) entry rom tape)) (q (+ (* 8 h) k))
         (den (tp-read (list :sum h) pre-div rom tape)) (num (tp-read (list :att q) pre-div rom tape))
         (v (tp-read (list :att q) out rom tape)))
    (and (posp den) (signed-byte-p 40 den) (signed-byte-p 56 num)
         (equal v (s14-m1-op :div num den 0)) (signed-byte-p 16 v))))
 :hints (("Goal" :use ((:instance s14-trained-full-attention-has-a-positive-denominator-and-a16-output
                              (ram (s14-reached-attention-entry ell pos (stories260k-fixed-rom) tape)))
                      (:instance s14-model-reset-prefix-discharges-entire-causal-value-range
                                (n (1+ pos)) (j 0) (rom (stories260k-fixed-rom))))
   :in-theory (union-theories '(s14-reached-probability-entry) (theory 'minimal-theory)) :do-not-induct t))
 :rule-classes nil)
(defthm s14-all-reached-score-dots-and-rescaled-writes-fit-with-no-data-premises
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8) (natp j) (<= j pos))
  (let* ((entry (s14-reached-score-entry ell pos rom tape)) (key (list :score h j))
         (before (s14-score-phase-state :dot ell pos (s14-score-phase-state :clear ell pos entry rom tape) rom tape))
         (out (tp-run-plan (take 3 (nthcdr 2 (tp-attend ell pos))) entry rom tape))
         (dot (tp-read key before rom tape)) (score (tp-read key out rom tape)))
    (and (signed-byte-p 40 dot) (signed-byte-p 47 dot) (signed-byte-p 48 (s14-m1-op :mul dot 11585 0))
         (equal score (s14-scaled-score dot)) (s14-mag-at-most score 11863040) (signed-byte-p 40 score))))
 :hints (("Goal" :use ((:instance s14-real-clear-dot-and-rescale-blocks-fit-every-score-bank
                                 (ram (s14-reached-score-entry ell pos rom tape)))
                 (:instance s14-model-reset-prefix-discharges-score-dot-inputs (n 8) (k 0)))
    :in-theory (disable tp-read tp-run-plan tp-attend s14-reached-score-entry s14-score-terms s14-dot-scan s14-score-phase-state
                        s14-scaled-score s14-m1-op s14-dot-inputsp s14-mag-at-most signed-byte-p)
    :do-not-induct t)) :rule-classes nil)
