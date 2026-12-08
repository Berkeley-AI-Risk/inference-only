(in-package "SV")

(include-book "source-reached-cache-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-residual-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-swiglu-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-the-residual-and-gated-instructions-select-their-scratch-entries
 (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)) (args (cadr tx)))
  (implies (and (member-equal pc '(57 75 77 88)) (natp i))
    (and (equal (car tx) (case pc (75 :abs) (77 :sign-select) (otherwise :add)))
         (equal (cadr (nth 0 args)) (acl2::tp-read (list (if (member-equal pc '(57 88)) :x :gate) i) ram rom tape))
         (implies (member-equal pc '(57 88))
            (equal (cadr (nth 1 args)) (acl2::tp-read (list :out i) ram rom tape))))))
 :hints (("Goal" :cases ((equal pc 57) (equal pc 75) (equal pc 77) (equal pc 88))
   :in-theory (e/d (s260-model-transaction-at-source-site s260-reference-index-env acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
      (acl2::tp-read acl2::tp-value s260-address-instruction)) :do-not-induct t)))
(defthmd s260-the-reference-residual-and-gate-operands-fit-the-source-words
 (b* ((ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom)) (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and (member-equal pc '(57 75 77 88)) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
      (s260-ordinary-fast-input-domain pc tx)))
 :hints (("Goal" :cases ((equal pc 57) (equal pc 75) (equal pc 77) (equal pc 88)) :do-not '(preprocess) :use (
      (:instance acl2::s260-a-reached-residual-add-reads-two-signed-sixteen-bit-coordinates (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
      (:instance acl2::s260-a-reached-swiglu-row-reads-signed-sixteen-bit-gate-and-up-coordinates (acl2::off 0) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
      (:instance acl2::s260-a-reached-swiglu-row-reads-signed-sixteen-bit-gate-and-up-coordinates (acl2::off 2) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
      (:instance s260-the-residual-and-gated-instructions-select-their-scratch-entries (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-ordinary-fast-input-domain s260-exact-argument-position-p
      (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p) (:e s260-source-operand-template)
      (:e s260-scalar-key-p) (:e s260-stored-operand-width) (:e s260-fast-register-arity) (:e equal) (:e <) (:e car) (:e nth)
      car-cons cdr-cons s260-signed-cache-input-fits-the-wider-scratch-port member-equal eq eql (:e consp) (:e cdr) (:e zp) (:e natp) (:e binary-+)) (theory 'minimal-theory)))))
(defthmd s260-the-four-reached-residual-or-gate-sites-satisfy-the-fast-operand-domain
 (implies (and (s14-progress-domain q) (member-equal (nth 2 q) '(57 75 77 88)))
    (s260-ordinary-fast-input-domain (nth 2 q) (s260-trained-coordinate-transaction q tape)))
 :hints (("Goal" :use (s260-source-legal-registers-identify-live-coordinates
      (:instance s260-the-reference-residual-and-gate-operands-fit-the-source-words (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
    :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-reached-residual-add-gate-magnitude-and-sign-selection-retire-their-reference-results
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
          (member-equal pc '(57 75 77 88)) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
        (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-ordinary-fast-instruction-retires-correctly-when-its-scratch-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-the-four-reached-residual-or-gate-sites-satisfy-the-fast-operand-domain
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
