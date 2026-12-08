(in-package "SV")

(include-book "source-reached-token-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-embedding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-rms-square-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-attention-score-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-score-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-attention-value-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-tied-logit-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-attention-maximum" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-attention-difference" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-head-probability-sum" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-cache-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-winner-scan" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-residual-and-gate" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-fast-instructions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-normalization-gate-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-rotary-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-rms-gain-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-projection-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-exponential-retirement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-iterative-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Every branch of the fixed program lands in an existing retirement
; theorem, either one of the 128-clock operations or one of the eight-clock
; sites listed here.

(defund s260-eight-clock-site-has-retirement-proof-p (pc)
  (or (equal pc 0)
      (equal pc 1)
      (member-equal pc '(3 60 91))
      (equal pc 43)
      (equal pc 44)
      (equal pc 51)
      (equal pc 99)
      (equal pc 46)
      (equal pc 47)
      (equal pc 49)
      (member-equal pc '(38 39))
      (member-equal pc '(100 102 103))
      (member-equal pc '(57 75 77 88))
      (s260-scalar-and-immediate-fast-site-p pc)
      (s260-nine-product-site-p pc)
      (s260-rotary-product-site-p pc)
      (s260-rms-gain-product-site-p pc)
      (acl2::s260-projection-mac-kind pc)
      (or (equal pc 48) (equal pc 76))))

(defun s260-first-step-site-coverage-checked-p (n)
  (if (zp n) t
    (b* ((pc (1- n)) (op (car (s260-address-instruction pc))))
      (and (if (member-eq op '(:div :isqrt))
               (equal (acl2::tp-slot op) 128)
             (and (equal (acl2::tp-slot op) 8)
                  (s260-eight-clock-site-has-retirement-proof-p pc)))
           (s260-first-step-site-coverage-checked-p pc)))))

(defthmd s260-first-step-site-coverage-at-an-index
  (implies (and (s260-first-step-site-coverage-checked-p n) (natp pc) (< pc (nfix n)))
           (b* ((op (car (s260-address-instruction pc))))
             (if (member-eq op '(:div :isqrt))
                 (equal (acl2::tp-slot op) 128)
               (and (equal (acl2::tp-slot op) 8)
                    (s260-eight-clock-site-has-retirement-proof-p pc)))))
  :hints (("Goal" :induct (s260-first-step-site-coverage-checked-p n)
           :in-theory (disable s260-eight-clock-site-has-retirement-proof-p s260-address-instruction acl2::tp-slot))))

(defthmd s260-all-104-first-step-sites-have-a-slot-retirement-proof
  (implies (and (natp pc) (< pc 104))
           (b* ((op (car (s260-address-instruction pc))))
             (if (member-eq op '(:div :isqrt))
                 (equal (acl2::tp-slot op) 128)
               (and (equal (acl2::tp-slot op) 8)
                    (s260-eight-clock-site-has-retirement-proof-p pc)))))
  :hints (("Goal" :use ((:instance s260-first-step-site-coverage-at-an-index (n 104)))
           :in-theory (union-theories '((:e s260-first-step-site-coverage-checked-p) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthm s260-every-reached-eight-clock-instruction-prefix-executes-and-retires-correctly
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (s260-eight-clock-site-has-retirement-proof-p pc)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model))))
 :hints (("Goal" :do-not '(preprocess)
           :use (
                 stories260k-rtl-a-reached-token-copy-retires-correctly-at-every-first-step-position
                 stories260k-rtl-a-reached-embedding-retires-the-trained-coefficient-at-every-first-step-position
                 (:instance stories260k-rtl-the-three-reached-rms-square-accumulations-retire-the-trained-reference-result
                   (acl2::history history) (acl2::powerup powerup) (acl2::rx rx)
                   (acl2::segment segment) (acl2::slot slot))
                 stories260k-rtl-the-reached-attention-score-product-retires-the-trained-reference-result
                 stories260k-rtl-the-reached-attention-rescale-multiplies-the-reference-score-and-retires-its-result
                 stories260k-rtl-the-reached-attention-value-product-retires-the-trained-reference-result
                 stories260k-rtl-the-reached-tied-logit-mac-retires-the-trained-reference-result
                 stories260k-rtl-the-reached-head-maximum-reads-the-prior-maximum-and-score-and-retires-the-reference-result
                 stories260k-rtl-the-reached-attention-score-difference-reads-both-scratch-words-and-retires-the-reference-result
                 stories260k-rtl-the-reached-attention-sum-reads-the-running-total-and-trained-probability-and-retires-the-reference-result
                 stories260k-rtl-the-reached-key-and-value-cache-copy-instructions-retire-the-trained-source-word
                 stories260k-rtl-the-reached-best-seed-winner-and-maximum-instructions-retire-their-trained-reference-results
                 stories260k-rtl-the-reached-residual-add-gate-magnitude-and-sign-selection-retire-their-reference-results
                 stories260k-rtl-all-thirty-four-scalar-and-immediate-fast-instructions-run-fault-free-and-retire-their-reference-result-after-correct-earlier-retirements
                 stories260k-rtl-nine-reached-normalization-and-gate-products-retire-the-reference-result-after-correct-earlier-retirements
                 stories260k-rtl-the-eight-reached-rotary-products-retire-the-trained-reference-result
                 stories260k-rtl-the-three-reached-rms-gain-multiplies-retire-the-trained-reference-result
                 stories260k-rtl-the-seven-reached-layer-projection-macs-retire-the-trained-reference-result
                 stories260k-rtl-both-reached-first-step-lookups-retire-correctly)
           :in-theory (union-theories '(s260-eight-clock-site-has-retirement-proof-p
                                       (:e equal))
                                      (theory 'minimal-theory))))
 :rule-classes nil)

(defthm stories260k-rtl-every-reached-first-step-instruction-prefix-executes-with-correct-retirement
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (edge (+ (len segment) (1+ owner)))
       (tx (acl2::m5d-inflight rom model)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
           (equal (acl2::tp-get :age model) 0)
           (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
           (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed)
           (s260-model-without-cancel slot edge rom model)
           (<= (len slot) (acl2::tp-slot (car tx))))
      (and (s260-compute-segment-p slot ending fixed)
           (s260-retired-results-agree slot ending fixed edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                 (:instance s260-all-104-first-step-sites-have-a-slot-retirement-proof (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
                 s260-every-reached-eight-clock-instruction-prefix-executes-and-retires-correctly
                 stories260k-rtl-each-reached-divider-or-square-root-slot-establishes-its-own-handshakes-fault-exclusion-and-reference-writeback)
           :in-theory (union-theories '(s260-core-matches-running-model member-equal eq
                                       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
