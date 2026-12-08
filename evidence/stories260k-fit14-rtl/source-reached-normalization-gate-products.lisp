(in-package "SV")

(include-book "source-stored-product-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-swiglu-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-slow-operand-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "stage-47/reached-product-source-widths/reached-product-source-widths" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-nine-product-site-p (pc) (member-equal pc '(4 7 61 64 78 79 81 92 95)))
(defund s260-nine-product-incoming-widths (pc i ram rom tape)
 (cond ((member-equal pc '(4 61 92)) (signed-byte-p 47 (acl2::tp-read '(:ss) ram rom tape)))
       ((member-equal pc '(7 64 81 95)) (signed-byte-p 47 (acl2::tp-read '(:a) ram rom tape)))
       ((equal pc 79) (and (signed-byte-p 47 (acl2::tp-read '(:b) ram rom tape)) (signed-byte-p 33 (acl2::tp-read '(:a) ram rom tape))))
       ((equal pc 78) (and (signed-byte-p 16 (acl2::tp-read (list :up i) ram rom tape))
                           (signed-byte-p 16 (acl2::tp-read (list :gate i) ram rom tape))))
       (t t)))
(defthmd s260-live-scalar-and-gate-products-read-their-narrow-operands
 (b* ((rom (acl2::stories260k-fixed-rom)) (ram (s260-trained-prefix-ram pc i j k ell pos tape)))
  (implies (and (s260-nine-product-site-p pc) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
     (and (implies (equal pc 78) (natp i)) (s260-nine-product-incoming-widths pc i ram rom tape))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92) (equal pc 7) (equal pc 64) (equal pc 95) (equal pc 81) (equal pc 79) (equal pc 78))
    :use ((:instance acl2::m5dp-the-original-computational-prefix-satisfies-all-eleven-product-source-widths (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
          (:instance acl2::s260-a-reached-swiglu-row-reads-signed-sixteen-bit-gate-and-up-coordinates (acl2::off 3) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape)))
    :in-theory (union-theories '(s260-nine-product-site-p s260-nine-product-incoming-widths s260-trained-prefix-ram acl2::m5dp-product-source-cells-fit-p
       (:e binary-+) (:e <) (:e natp) member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-scalar-product-lane-widths-extend-to-the-sampled-word
 (and (implies (signed-byte-p 16 a) (and (signed-byte-p 47 a) (signed-byte-p 33 a) (signed-byte-p 64 a) (integerp a)))
      (implies (signed-byte-p 33 a) (and (signed-byte-p 64 a) (integerp a)))
      (implies (signed-byte-p 47 a) (and (signed-byte-p 64 a) (integerp a))))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))

(defthmd s260-a-signed-sixteen-bit-gate-coordinate-fits-its-forty-bit-bank
 (implies (signed-byte-p 16 x) (signed-byte-p 40 x))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))

(defthmd s260-the-nine-product-transactions-select-the-model-scalars-and-gate-words
 (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
   (implies (and (s260-nine-product-site-p pc) (implies (equal pc 78) (natp i)))
     (and (equal (car tx) (if (member-equal pc '(4 61 92)) :mac :mul))
          (equal (s260-transaction-trained-product tx) 0)
          (equal (cadr tx)
            (cond ((member-equal pc '(4 61 92)) (list (list :immediate 10737) (list '(:ss) (acl2::tp-read '(:ss) ram rom tape)) (list :immediate 256)))
                  ((equal pc 78) (list (list (list :gate i) (acl2::tp-read (list :gate i) ram rom tape))
                                      (list (list :up i) (acl2::tp-read (list :up i) ram rom tape))))
                  ((equal pc 79) (list (list '(:b) (acl2::tp-read '(:b) ram rom tape)) (list '(:a) (acl2::tp-read '(:a) ram rom tape))))
                  (t (list (list '(:a) (acl2::tp-read '(:a) ram rom tape)) (list :immediate (if (equal pc 81) 256 512)))))))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92) (equal pc 7) (equal pc 64) (equal pc 95) (equal pc 81) (equal pc 79) (equal pc 78))
  :in-theory (e/d (s260-nine-product-site-p s260-transaction-trained-product s14-b s260-model-transaction-at-source-site s260-reference-index-env acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
          (acl2::tp-read acl2::tp-value s260-address-instruction)) :do-not-induct t)))

(defthmd s260-the-nine-products-fit-the-physical-overall-word-and-selected-multiplier-lane
 (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
    (implies (and (s260-nine-product-site-p pc) (implies (equal pc 78) (natp i)) (s260-nine-product-incoming-widths pc i ram rom tape))
      (and (s260-product-input-widths-p tx) (s260-product-stored-input-domain pc tx))))
 :hints (("Goal" :cases ((equal pc 4) (equal pc 61) (equal pc 92) (equal pc 7) (equal pc 64) (equal pc 95) (equal pc 81) (equal pc 79) (equal pc 78)) :do-not '(preprocess)
     :use (s260-the-nine-product-transactions-select-the-model-scalars-and-gate-words)
     :in-theory (union-theories '(s260-nine-product-site-p s260-nine-product-incoming-widths s260-product-input-widths-p
        s260-product-stored-input-domain s260-product-legal s260-product-code s260-product-argument s260-product-transaction-p
        s260-exact-argument-position-p s260-a-signed-sixteen-bit-gate-coordinate-fits-its-forty-bit-bank s260-scalar-product-lane-widths-extend-to-the-sampled-word member-equal eq eql
        (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p) (:e s260-source-operand-template)
        (:e s260-scalar-key-p) (:e s260-stored-operand-width) (:e s14-op-code) (:e signed-byte-p) (:e bitp) (:e integerp)
        nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal) (:e member-equal) (:e consp) car-cons cdr-cons)
         (theory 'minimal-theory)))))
(defthmd s260-every-reached-scalar-or-gate-product-fits-its-source-inputs
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)))
    (implies (and (s14-progress-domain q) (s260-nine-product-site-p pc))
       (and (s260-product-input-widths-p tx) (s260-product-stored-input-domain pc tx))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-source-legal-registers-identify-live-coordinates
   (:instance s260-live-scalar-and-gate-products-read-their-narrow-operands (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
   (:instance s260-the-nine-products-fit-the-physical-overall-word-and-selected-multiplier-lane (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))
       (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape)) (rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-nine-reached-normalization-and-gate-products-retire-the-reference-result-after-correct-earlier-retirements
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
          (s260-nine-product-site-p pc) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-product-with-ordinary-sources-retires-correctly-when-its-inputs-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-every-reached-scalar-or-gate-product-fits-its-source-inputs
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
