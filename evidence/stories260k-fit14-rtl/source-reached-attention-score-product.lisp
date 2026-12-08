(in-package "SV")

(include-book "source-model-attention-score-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-attention-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s260-the-attention-score-transaction-names-the-partial-score-and-query
  (b* ((tx (s260-model-transaction-at-source-site 43 i j k ell pos ram rom tape))
       (score (list :score i j))
       (query (list :q (+ (* 8 i) k))))
    (implies (and (natp i) (natp j) (natp k))
             (and (equal (car tx) :mac)
                  (equal (s260-transaction-trained-product tx) 0)
                  (equal (nth 0 (cadr tx)) (list score (acl2::tp-read score ram rom tape)))
                  (equal (nth 1 (cadr tx)) (list query (acl2::tp-read query ram rom tape))))))
  :hints (("Goal" :use ((:instance s260-attention-products-resolve-their-cache-key-from-head-time-coordinate-and-layer
                          (pc 43)))
           :in-theory (e/d (s260-model-transaction-at-source-site s260-reference-index-env
                           acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index
                           acl2::tp-get s260-transaction-trained-product s14-b)
                          (acl2::tp-read acl2::tp-value s260-address-instruction floor mod))
           :do-not-induct t)))

(defthmd s260-the-score-product-widths-fit-the-source-banks-and-multiplier
  (implies (and (equal (car tx) :mac) (equal (s260-transaction-trained-product tx) 0)
                (signed-byte-p 40 (cadr (nth 0 (cadr tx))))
                (signed-byte-p 16 (cadr (nth 1 (cadr tx))))
                (signed-byte-p 16 (cadr (nth 2 (cadr tx)))))
           (and (s260-attention-product-input-domain 43 tx) (s260-product-input-widths-p tx)))
  :hints (("Goal" :in-theory
            (union-theories '(s260-attention-product-input-domain s260-exact-argument-position-p
                              s260-product-input-widths-p s260-product-code s260-product-argument s260-product-legal
                              eq member-equal (:e s14-op-code)
                              (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p)
                              (:e s260-source-operand-template) (:e s260-stored-operand-width) (:e s260-scalar-key-p)
                              signed-byte-p integer-range-p
                              (:e expt) (:e bitp) (:e <) (:e integerp)
                              nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal)
                              (:e consp) car-cons cdr-cons)
                            (theory 'minimal-theory)))))

(defthmd s260-the-live-score-transaction-has-exact-attention-product-inputs
  (b* ((tx (s260-trained-coordinate-transaction q tape)))
    (implies (and (s14-progress-domain q) (equal (nth 2 q) 43))
             (and (s260-attention-product-input-domain 43 tx) (s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-legal-registers-identify-live-coordinates
                 (:instance acl2::m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate
                  (acl2::pc 43) (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q))
                  (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)))
                 (:instance acl2::s260-a-reached-score-product-has-a-signed16-query-and-signed40-partial-score
                  (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q))
                  (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q))
                  (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
                 (:instance s260-the-attention-score-transaction-names-the-partial-score-and-query
                  (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))
                  (rom (acl2::stories260k-fixed-rom))
                  (ram (s260-trained-prefix-ram 43 (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape)))
                 s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                 (:instance s260-the-score-product-widths-fit-the-source-banks-and-multiplier
                  (tx (s260-trained-coordinate-transaction q tape))))
           :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-prefix-ram member-equal
                                         s260-trained-tensors-are-the-original-trained-rom car-cons cdr-cons
                                         (:e equal) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-reached-attention-score-product-retires-the-trained-reference-result
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model)
          (equal pc 43) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use ((:instance s260-a-reached-attention-product-retires-correctly-when-its-other-operands-fit
          (history history) (powerup powerup) (rx rx) (segment segment) (slot slot))
        (:instance stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
          (history history) (powerup powerup) (rx rx) (segment segment))
        (:instance s260-the-live-score-transaction-has-exact-attention-product-inputs
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
