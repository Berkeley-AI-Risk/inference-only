(in-package "SV")

(include-book "source-reached-projection-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-tied-logit-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-logit-mac-selects-the-vocabulary-row-and-activation-column
 (b* (
      (acc (list :logit i)) (key (list :rom :emb 0 i j)) (act (list :n j))
      (tx (s260-model-transaction-at-source-site 99 i j k 0 pos ram rom tape)))
  (implies (and (natp i) (natp j))
   (and (equal (car tx) :mac) (equal (s260-transaction-trained-product tx) 1)
        (equal (cadr tx)
               (list (list acc (acl2::tp-read acc ram rom tape)) (list key (acl2::tp-read key ram rom tape))
                     (list act (acl2::tp-read act ram rom tape)))))))
 :hints (("Goal"
    :in-theory (e/d (acl2::s260-projection-mac-kind acl2::s14-stage-projection s260-model-transaction-at-source-site
      s260-transaction-trained-product s14-b s260-reference-index-env acl2::tp-transaction acl2::tp-args
      acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
       (acl2::tp-read acl2::tp-value s260-address-instruction))
    :do-not-induct t)))
(defthmd s260-a-logit-mac-fits-the-original-banks-and-w10-by-a16-lane
 (b* (
      (tx (s260-model-transaction-at-source-site 99 i j k 0 pos ram rom tape)))
  (implies (and (natp i) (natp j)
       (signed-byte-p 40 (acl2::tp-read (list :logit i) ram rom tape))
       (signed-byte-p 16 (acl2::tp-read (list :n j) ram rom tape))
       (signed-byte-p 10 (acl2::tp-read (list :rom :emb 0 i j) ram rom tape)))
    (and (s260-trained-product-scratch-inputs-p 99 tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess)
    :use (s260-logit-mac-selects-the-vocabulary-row-and-activation-column)
    :in-theory (union-theories '(acl2::s260-projection-mac-kind s260-trained-product-scratch-inputs-p
       s260-product-input-widths-p s260-exact-argument-position-p s260-product-code s260-product-argument s260-product-legal
       s260-product-transaction-p s260-projection-source-widths-imply-the-actual-scratch-words-and-lane-widths
       (:e s260-explicit-trained-weight-site-p) (:e acl2::s14-stage-projection) (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p)
       (:e s260-source-operand-template) (:e s260-stored-operand-width) (:e s260-scalar-key-p) (:e s14-op-code)
       (:e bitp) member-equal eq eql nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s260-the-live-logit-mac-receives-its-fitted-partial-dot-and-trained-inputs
 (b* ((ram (s260-trained-prefix-ram 99 i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))
       (tx (s260-model-transaction-at-source-site 99 i j k ell pos ram rom tape)))
  (implies (acl2::m5d-live-coordinate-p 99 age i j k ell pos limit)
    (and (s260-trained-product-scratch-inputs-p 99 tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance acl2::s260-live-logit-mac-uses-the-final-row-and-column
        (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
   (:instance acl2::s260-the-reached-logit-mac-reads-signed40-and-signed16
        (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
   (:instance acl2::s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths
       (acl2::w :emb) (acl2::ell 0) (acl2::r i) (acl2::j j) (acl2::ram (s260-trained-prefix-ram 99 i j k ell pos tape)) (acl2::tape tape))
   (:instance s260-a-logit-mac-fits-the-original-banks-and-w10-by-a16-lane
      (ram (s260-trained-prefix-ram 99 i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s260-trained-prefix-ram (:e member-equal) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-the-reached-logit-mac-satisfies-the-product-input-domain
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)))
  (implies (and (s14-progress-domain q) (equal pc 99))
    (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-source-legal-registers-identify-live-coordinates
    (:instance s260-the-live-logit-mac-receives-its-fitted-partial-dot-and-trained-inputs
      (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
   :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom)
                                 (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-reached-tied-logit-mac-retires-the-trained-reference-result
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
          (equal pc 99) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-trained-product-retires-correctly-when-its-other-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-the-reached-logit-mac-satisfies-the-product-input-domain
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
