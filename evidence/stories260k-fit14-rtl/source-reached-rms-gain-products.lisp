(in-package "SV")

(include-book "source-reached-projection-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-rms-gain-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-rms-gain-product-site-p (pc) (member-equal pc '(6 63 94)))
(defthmd s260-rms-gain-selects-the-trainable-coefficient-and-preserved-input
 (b* ((g (acl2::m5d-site-rms-gain pc)) (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape))
       (x (list :x i)) (w (list :rom g ell 0 i)))
   (implies (and (s260-rms-gain-product-site-p pc) (natp i) (natp ell))
      (and (equal (car tx) :mul) (equal (s260-transaction-trained-product tx) 0)
           (equal (cadr tx) (list (list x (acl2::tp-read x ram rom tape)) (list w (acl2::tp-read w ram rom tape)))))))
 :hints (("Goal" :cases ((equal pc 6) (equal pc 63) (equal pc 94))
    :in-theory (e/d (s260-rms-gain-product-site-p acl2::m5d-site-rms-gain s260-model-transaction-at-source-site
            s260-transaction-trained-product s14-b s260-reference-index-env acl2::tp-transaction acl2::tp-args
            acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
         (acl2::tp-read acl2::tp-value s260-address-instruction))
    :do-not-induct t)
   ("Subgoal 4" :in-theory (union-theories '(s260-rms-gain-product-site-p member-equal car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-the-two-rms-gain-words-fit-the-general-multiplier-lane
 (and (implies (signed-byte-p 16 x) (and (signed-byte-p 47 x) (signed-byte-p 64 x)))
      (implies (signed-byte-p 10 x) (and (signed-byte-p 33 x) (signed-byte-p 64 x))))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-the-rms-gain-multiply-fits-the-operand-and-lane-domain-on-the-live-coordinates
 (b* ((ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))
       (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
   (implies (and (s260-rms-gain-product-site-p pc) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
     (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :cases ((equal pc 6) (equal pc 63) (equal pc 94)) :do-not '(preprocess)
   :use ((:instance s260-rms-gain-selects-the-trainable-coefficient-and-preserved-input
              (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom)))
         (:instance acl2::s260-a-reached-rms-gain-multiply-reads-a16-and-trained10
         (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape)))
    :in-theory (union-theories '(s260-rms-gain-product-site-p s260-trained-prefix-ram s260-trained-product-scratch-inputs-p
       s260-product-input-widths-p s260-exact-argument-position-p s260-product-code s260-product-argument s260-product-legal
       s260-the-two-rms-gain-words-fit-the-general-multiplier-lane s260-product-transaction-p
       (:e s260-explicit-trained-weight-site-p) (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p)
       (:e s260-source-operand-template) (:e s260-stored-operand-width) (:e s260-scalar-key-p) (:e s14-op-code)
       (:e bitp) (:e integerp) member-equal eq eql nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory)))))
(defthmd s260-every-reached-rms-gain-multiply-satisfies-the-physical-product-operand-domain
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)))
  (implies (and (s14-progress-domain q) (s260-rms-gain-product-site-p pc))
    (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-source-legal-registers-identify-live-coordinates
    (:instance s260-the-rms-gain-multiply-fits-the-operand-and-lane-domain-on-the-live-coordinates
      (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
   :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom)
                                 (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-three-reached-rms-gain-multiplies-retire-the-trained-reference-result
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
          (s260-rms-gain-product-site-p pc) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-trained-product-retires-correctly-when-its-other-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-every-reached-rms-gain-multiply-satisfies-the-physical-product-operand-domain
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
