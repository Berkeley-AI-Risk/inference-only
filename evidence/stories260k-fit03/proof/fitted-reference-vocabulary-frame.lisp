; Relate all 512 fitted sampler score writes to the executable trained model.
(in-package "SV")
(include-book "fitted-trained-activation-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defthmd ts-ref-final-gain-is-the-trained-reference-tensor-word
  (implies (unsigned-byte-p 6 column)
           (equal (nth (+ 259968 column) (s14-fixed-weight-words))
                  (acl2::tp-read (list :rom :final 0 0 column)
                                 normalized (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use ((:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
                            (acl2::addr (list :rom :final 0 0 column))
                            (acl2::ram normalized) (acl2::tape tape)))
           :in-theory (e/d (acl2::s14-model-index-p acl2::s14-model-linear-index
                            acl2::s14-model-role-base assoc-equal
                            s14-fixed-weight-words acl2::s14-flat-canonical-weights)
                           ((:e s14-fixed-weight-words) (:e acl2::s14-flat-canonical-weights)
                            acl2::tp-read acl2::stories260k-fixed-rom
                            (:e acl2::stories260k-fixed-rom) nth (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))


(defun-sk ts-ref-x-ram-agrees-p (prior ram tape)
 (forall probe
  (implies (unsigned-byte-p 6 probe)
   (let ((word (ts-x-word probe prior)))
    (and (unsigned-byte-p 16 word)
         (equal (logext 16 word) (acl2::tp-read (list :x probe) ram (acl2::stories260k-fixed-rom) tape)))))))
(local (defun ts-ref-count (n) (if (zp n) 0 (1+ (ts-ref-count (1- n))))))
(local (defthmd ts-ref-index
 (implies (and (posp n) (<= n 64))
  (and (unsigned-byte-p 6 (- 64 n)) (natp (1- n)) (<= (1- n) 64) (equal (1+ (- 64 n)) (- 64 (1- n)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-ref-ram-suffix-matches-the-programs-input-list
 (implies (and (natp n) (<= n 64) (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-sscan-defined-p (ts-sscan-vector n prior))
         (equal (ts-clear-signed-words (ts-sscan-vector n prior))
          (acl2::s14-rms-input-sequence (- 64 n) n ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :induct (ts-ref-count n) :in-theory (union-theories '((:induction ts-ref-count) ts-sscan-vector
        ts-clear-signed-words ts-sscan-defined-p acl2::s14-rms-input-sequence zp natp endp car-cons cdr-cons (:e equal))
       (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ref-index (:instance ts-ref-x-ram-agrees-p-necc (probe (- 64 n))))
      :in-theory (union-theories '(ts-sscan-vector ts-clear-signed-words ts-sscan-defined-p acl2::s14-rms-input-sequence
          natp posp zp endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ref-divisor (prior)
 (acl2::s14-m1-op :isqrt (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan (ts-clear-xs prior) 0) 256) 0 0))
(local (defthmd ts-ref-sat-value
 (equal (acl2::tp-value :sat (list (list :a x))) (acl2::s14-m1-op :sat x 0 0))
 :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))
(local (defthmd ts-ref-div-value
 (equal (acl2::tp-value :div (list (list :immediate n) (list :immediate d))) (acl2::s14-m1-op :div n d 0))
 :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))
(local (defthmd ts-ref-gained-numerator
 (equal (acl2::s14-rms-gained-numerator x weight) (* 512 (* x weight)))
 :hints (("Goal" :in-theory (enable acl2::s14-rms-gained-numerator acl2::s14-m1-op acl2::tp-value)))))
(local (defthmd ts-ref-normalized-number
 (implies (unsigned-byte-p 6 column)
   (equal (ts-x-normalized-word column prior den)
       (loghead 16 (acl2::s14-rms-gained-coordinate (logext 16 (ts-x-word column prior))
                     (acl2::s14-rms-gained-word :final 0 column ram (acl2::stories260k-fixed-rom) tape) den))))
 :hints (("Goal" :use ((:instance ts-ref-final-gain-is-the-trained-reference-tensor-word (normalized ram)))
    :in-theory (union-theories '(ts-x-normalized-word acl2::s14-rms-gained-coordinate acl2::s14-saturated-ratio
         acl2::s14-rms-gained-word ts-ref-sat-value ts-ref-div-value ts-ref-gained-numerator)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-ref-a16-encoding
 (implies (signed-byte-p 16 v) (and (unsigned-byte-p 16 (loghead 16 v)) (equal (logext 16 (loghead 16 v)) v)))
 :rule-classes nil))
(defthmd ts-ref-the-normalized-word-equals-the-original-programs-signed-activation
 (let* ((d (ts-ref-divisor prior)) (normalized (ts-head-logit-reference-normalization pos ram tape))
        (word (ts-x-normalized-word column prior d)) (ref (acl2::tp-read (list :n column) normalized (acl2::stories260k-fixed-rom) tape)))
  (implies (and (unsigned-byte-p 6 column) (ts-ref-x-ram-agrees-p prior ram tape))
     (and (unsigned-byte-p 16 word) (equal (logext 16 word) ref))))
 :hints (("Goal" :use ((:instance ts-ref-normalized-number (den (ts-ref-divisor prior)))
      (:instance ts-ref-x-ram-agrees-p-necc (probe column))
      (:instance ts-ref-ram-suffix-matches-the-programs-input-list (n 64))
      (:instance acl2::s14-real-rms-program-computes-64-a16-coordinates-with-positive-divisor
          (acl2::q column) (acl2::gain :final) (acl2::ell 0) (acl2::ram ram) (acl2::tape tape) (acl2::pos pos)
          (acl2::rom (acl2::stories260k-fixed-rom)))
      (:instance ts-ref-a16-encoding (v (acl2::tp-read (list :n column) (ts-head-logit-reference-normalization pos ram tape)
              (acl2::stories260k-fixed-rom) tape))))
    :in-theory (union-theories '(ts-ref-divisor ts-clear-xs ts-head-logit-reference-normalization unsigned-byte-p integer-range-p natp
         (:e expt) (:e integerp) (:e natp) (:e <) (:e binary-+) (:e unary--) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ref-the-fitted-input-vector-is-the-trained-programs-activation-list
 (implies (ts-ref-x-ram-agrees-p prior ram tape)
    (and (ts-sscan-defined-p (ts-sscan-vector 64 prior))
         (equal (ts-clear-xs prior)
                (acl2::s14-rms-input-sequence 0 64 ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use ((:instance ts-ref-ram-suffix-matches-the-programs-input-list (n 64)))
    :in-theory (union-theories '(ts-clear-xs (:e natp) (:e <) (:e binary-+) (:e unary--) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ref-a-reached-final-normalization-frame-realizes-the-original-trained-model
 (let ((frame (ts-ret-after 64 records prior)) (normalized (ts-head-logit-reference-normalization pos ram tape)))
  (implies (and (unsigned-byte-p 7 pos) (ts-ret-eligible 64 records pos future prior)
                (ts-ref-x-ram-agrees-p prior ram tape) (equal (ts-ret-den-value prior) (ts-ref-divisor prior)))
      (ts-head-logit-frame-realizes-reference-normalization-p frame normalized tape)))
 :hints (("Goal" :use
   ((:instance ts-ret-all-sixty-four-trained-normalization-results-reach-the-vocabulary-frame
       (probe (ts-head-logit-frame-realizes-reference-normalization-p-witness
           (ts-ret-after 64 records prior) (ts-head-logit-reference-normalization pos ram tape) tape)))
    (:instance ts-ref-the-normalized-word-equals-the-original-programs-signed-activation
       (column (ts-head-logit-frame-realizes-reference-normalization-p-witness
           (ts-ret-after 64 records prior) (ts-head-logit-reference-normalization pos ram tape) tape))))
    :in-theory (union-theories '(ts-head-logit-frame-realizes-reference-normalization-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-ref-the-fitted-vocabulary-frame-produces-the-original-score-for-every-token
 (let ((frame (ts-ret-after 64 records prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-ret-eligible 64 records pos future prior) (unsigned-byte-p 9 token)
                (ts-ref-x-ram-agrees-p prior ram tape) (equal (ts-ret-den-value prior) (ts-ref-divisor prior)))
    (and (equal (ts-head-logit-model-row-dot 64 token 0 frame) (ts-head-logit-reference-row-score token pos ram tape))
         (signed-byte-p 40 (ts-head-logit-reference-row-score token pos ram tape)))))
 :hints (("Goal" :use (ts-ref-a-reached-final-normalization-frame-realizes-the-original-trained-model
        (:instance ts-head-logit-model-frame-produces-the-original-reference-score (row token) (frame (ts-ret-after 64 records prior))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ref-the-fitted-score-write-carries-each-original-transformer-logit
  (let* ((frame (ts-ret-after 64 records entry))
         (prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) pins prior))
         (score (ts-head-logit-reference-row-score row pos ram tape))
         (word (loghead 40 score)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (unsigned-byte-p 7 pos) (ts-ret-eligible 64 records pos future entry)
                  (ts-ref-x-ram-agrees-p entry ram tape) (equal (ts-ret-den-value entry) (ts-ref-divisor entry))
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (<= 262144 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
                  (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal" :use ((:instance ts-ref-a-reached-final-normalization-frame-realizes-the-original-trained-model (prior entry))
           (:instance ts-head-logit-cleared-head-scan-writes-each-reference-score (frame (ts-ret-after 64 records entry))))
        :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
