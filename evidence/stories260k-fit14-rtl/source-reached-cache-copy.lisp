(in-package "SV")

(include-book "source-reached-fast-instructions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-cache-copy-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-the-cache-copy-selects-its-indexed-key-or-value
 (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and (member-equal pc '(38 39)) (natp i))
    (and (equal (car tx) :copy)
         (equal (cadr (nth 0 (cadr tx))) (acl2::tp-read (list (if (equal pc 38) :k :v) i) ram rom tape)))))
 :hints (("Goal" :cases ((equal pc 38))
   :in-theory (e/d (s260-model-transaction-at-source-site s260-reference-index-env acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
      (acl2::tp-read acl2::tp-value s260-address-instruction)) :do-not-induct t)))
(defthmd s260-signed-cache-input-fits-the-wider-scratch-port
 (implies (signed-byte-p 16 x) (signed-byte-p 40 x))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-numerical-cache-copy-at-each-source-site-satisfies-the-fast-operand-domain
 (b* ((ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom)) (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and (member-equal pc '(38 39)) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
      (s260-ordinary-fast-input-domain pc tx)))
 :hints (("Goal" :cases ((equal pc 38) (equal pc 39)) :do-not '(preprocess) :use (
      (:instance acl2::s260-a-live-cache-copy-has-a-valid-source-index (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
      (:instance acl2::s260-every-reached-cache-copy-reads-a-signed-16-bit-model-source (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)
       (acl2::index (acl2::m5d-pc-index pc ell pos i j k)))
      (:instance s260-the-cache-copy-selects-its-indexed-key-or-value (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-ordinary-fast-input-domain s260-exact-argument-position-p
       (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p) (:e s260-source-operand-template)
       (:e s260-scalar-key-p) (:e s260-stored-operand-width) (:e s260-fast-register-arity) (:e equal) (:e <) (:e car) (:e nth)
       car-cons cdr-cons s260-signed-cache-input-fits-the-wider-scratch-port member-equal (:e consp) (:e cdr) (:e zp)) (theory 'minimal-theory)))))
(defthmd s260-cache-copy-at-the-reached-coordinate-satisfies-the-fast-operand-domain
 (implies (and (s14-progress-domain q) (member-equal (nth 2 q) '(38 39)))
    (s260-ordinary-fast-input-domain (nth 2 q) (s260-trained-coordinate-transaction q tape)))
 :hints (("Goal" :use (s260-source-legal-registers-identify-live-coordinates
      (:instance s260-numerical-cache-copy-at-each-source-site-satisfies-the-fast-operand-domain (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
    :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-reached-key-and-value-cache-copy-instructions-retire-the-trained-source-word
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
          (member-equal pc '(38 39)) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
        (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-ordinary-fast-instruction-retires-correctly-when-its-scratch-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-cache-copy-at-the-reached-coordinate-satisfies-the-fast-operand-domain
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
