(in-package "SV")

(include-book "source-stored-operand-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-divisor-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-dividend-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s260-root-argument-source* '(("core" . "arg0")))
(defconst *s260-root-argument-request* '(("core" "root" . "request_value_i")))
(defund s260-root-request-low-bits ()
  (svex-rewrite-top (svex-call 'concat (list 45 (car (s260-copy-observables *s260-root-argument-source* nil)) 0))))
(defthmd s260-the-compiled-root-request-is-the-low-45-argument-bits
 (and (equal (s260-root-request-low-bits) (car (s260-copy-observables *s260-root-argument-request* nil)))
      (s260-projected-paths-known-p *s260-root-argument-source* (s260-instrumented-ports))
      (s260-projected-paths-known-p *s260-root-argument-request* (s260-instrumented-ports))
      (s260-projected-paths-known-p *s260-root-argument-source* (cadr (s260-machine)))
      (s260-projected-paths-known-p nil (s260-instrumented-ports)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-root-request-low-bits) (:e s260-copy-observables) (:e s260-projected-paths-known-p)
               (:e s260-instrumented-ports) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-root-request-expression-is-a-single-observable
 (equal (len (s260-copy-observables *s260-root-argument-request* nil)) 1)
 :hints (("Goal" :in-theory (union-theories '((:e s260-copy-observables) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-first-expression-denotes-the-first-read
 (implies (equal (len xs) 1) (equal (svex-eval (car xs) env) (car (svexlist-eval xs env))))
 :hints (("Goal" :expand ((len xs) (svexlist-eval xs env)))))
(defthmd s260-clipped-root-argument-term
 (equal (svex-eval (svex-rewrite-top (svex-call 'concat (list 45 x 0))) env) (4vec-concat 45 (svex-eval x env) 0))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply s260-literal-word-evaluates))))
(defthmd s260-first-arithmetic-argument-contact-exists
 (equal (len (s260-copy-observables *s260-root-argument-source* nil)) 1)
 :hints (("Goal" :in-theory (union-theories '((:e s260-copy-observables) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-expression-for-the-root-request-low-bits-denotes
 (equal (svex-eval (s260-root-request-low-bits) env)
    (4vec-concat 45 (car (svexlist-eval (s260-copy-observables *s260-root-argument-source* nil) env)) 0))
 :hints (("Goal" :use (s260-first-arithmetic-argument-contact-exists
         (:instance s260-first-expression-denotes-the-first-read (xs (s260-copy-observables *s260-root-argument-source* nil)))
         (:instance s260-clipped-root-argument-term (x (car (s260-copy-observables *s260-root-argument-source* nil)))))
     :in-theory (union-theories '(s260-root-request-low-bits) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-square-root-request-pin-carries-the-low-45-bits-of-the-first-arithmetic-argument
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (bitp rx) (equal (s260-unit-x :root sample) (4vec-concat 45 (s260-core-pin "arg0" pre) 0))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-the-compiled-root-request-is-the-low-45-argument-bits s260-root-request-expression-is-a-single-observable
   (:instance s260-expression-for-the-root-request-low-bits-denotes (env (s260-driving-env prior 0 1 rx fixed)))
   (:instance s260-first-expression-denotes-the-first-read (xs (s260-copy-observables *s260-root-argument-request* nil)) (env (s260-driving-env prior 0 1 rx fixed)))
   (:instance s260-edge-contact-exprs-denote (low *s260-root-argument-request*) (high nil))
   (:instance s260-edge-contact-exprs-denote (low *s260-root-argument-source*) (high nil))
   (:instance s260-original-groups-on-both-edges (paths *s260-root-argument-source*) (pins (list 1 rx))))
  :in-theory (union-theories '(s260-copy-observables s260-unit-x s260-engine-pin s260-arithmetic-prefix s260-core-pin s260-pin
   s260-port-values endp atom eq binary-append (:e consp) (:e car) (:e cdr) (:e equal) (:e binary-append) cons-equal car-cons cdr-cons)
   (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-slow-first-operand-layout-p (pc)
 (b* ((ins (s260-address-instruction pc)) (arg (s260-source-operand-template pc 0)) (bank (car arg)) (w (acl2::s260-projection-exit-weight pc)))
  (implies (member-eq (car ins) '(:div :isqrt))
    (and (s260-stored-argument-position-p pc 0)
      (cond ((s260-scalar-key-p bank) t)
            ((equal pc 52) (and (eq bank :att) (equal arg '(:att acl2::i)) (equal (s260-stored-operand-width bank) 56)))
            (t (and w (equal arg (list (nth 5 (acl2::s14-stage-projection w)) 'acl2::i))
                      (equal (s260-stored-operand-width bank) 40))))))))
(defun s260-slow-first-operand-layouts (n)
 (if (zp n) t (and (s260-slow-first-operand-layout-p (1- n)) (s260-slow-first-operand-layouts (1- n)))))
(defthmd s260-slow-first-operand-at-a-checked-site
 (implies (and (natp n) (natp pc) (< pc n) (s260-slow-first-operand-layouts n)) (s260-slow-first-operand-layout-p pc))
 :hints (("Goal" :induct (s260-slow-first-operand-layouts n) :in-theory (disable s260-slow-first-operand-layout-p))))
(defthmd s260-all-slow-first-operands-come-from-named-scalars-or-bounded-scratch
 (implies (and (natp pc) (< pc 104)) (s260-slow-first-operand-layout-p pc))
 :hints (("Goal" :use ((:instance s260-slow-first-operand-at-a-checked-site (n 104)))
  :in-theory (union-theories '((:e s260-slow-first-operand-layouts) (:e natp)) (theory 'minimal-theory)))))
(defthmd s260-reading-a-single-indexed-scratch-word
 (implies (and (natp i) (not (eq bank :rom)))
    (equal (acl2::tp-address (list bank 'acl2::i) (s260-reference-index-env i j k ell pos)) (list bank i)))
 :hints (("Goal" :in-theory (enable acl2::tp-address acl2::tp-index acl2::tp-get acl2::tp-indices s260-reference-index-env))))
(defthmd s260-signed33-fits-the-40-bit-dot-product-register
 (implies (signed-byte-p 33 x) (signed-byte-p 40 x))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-the-trained-dot-product-fits-the-array-on-the-way-to-the-divider
 (b* ((w (acl2::s260-projection-exit-weight pc)) (bank (nth 5 (acl2::s14-stage-projection w))) (rom (acl2::stories260k-fixed-rom))
       (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (v (acl2::tp-read (list bank i) ram rom tape)))
  (implies (and w (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)) (signed-byte-p 40 v)))
 :hints (("Goal" :use ((:instance acl2::s260-the-numerator-before-every-trained-projection-division-fits-signed33
       (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape)))
    :in-theory (union-theories '(s260-signed33-fits-the-40-bit-dot-product-register s260-trained-prefix-ram) (theory 'minimal-theory)))))
(defthmd s260-indexed-dividend-at-a-trained-coordinate-has-the-physical-word-width
 (b* ((pc (nth 2 q)) (i (nth 4 q)) (rom (s260-trained-tensors)) (ram (s260-trained-prefix-ram pc i (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape))
      (arg (s260-source-operand-template pc 0)) (bank (car arg)) (env (s260-reference-index-env i (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))))
  (implies (and (s14-progress-domain q) (member-eq (car (s260-address-instruction pc)) '(:div :isqrt)) (not (s260-scalar-key-p bank)))
      (signed-byte-p (s260-stored-operand-width bank) (acl2::tp-read (acl2::tp-address arg env) ram rom tape))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal (nth 2 q) 52))
   :use (s260-source-legal-registers-identify-live-coordinates s260-running-register-limits-for-bank-strobes
     (:instance s260-all-slow-first-operands-come-from-named-scalars-or-bounded-scratch (pc (nth 2 q)))
     (:instance s260-the-trained-dot-product-fits-the-array-on-the-way-to-the-divider (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
     (:instance acl2::s260-the-numerator-before-attention-division-fits-signed56 (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)) (acl2::tape tape))
     (:instance s260-reading-a-single-indexed-scratch-word (bank (car (s260-source-operand-template (nth 2 q) 0)))
          (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)))
     (:instance s260-operand-environment-reads-each-stored-register (bank (car (s260-source-operand-template (nth 2 q) 0))) (snapshot nil)))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-trained-tensors-are-the-original-trained-rom
       s260-slow-first-operand-layout-p s260-stored-argument-position-p acl2::m5d-live-coordinate-p eq
       (:e s260-address-instruction) (:e s260-source-operand-template) (:e s260-stored-operand-width) (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
     (theory 'minimal-theory)))))

(defthmd s260-zero-index-is-the-first-list-element (equal (nth 0 xs) (car xs)) :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-trained-coordinate-uses-the-source-operation
 (equal (car (s260-trained-coordinate-transaction q tape)) (car (s260-address-instruction (nth 2 q))))
 :hints (("Goal" :in-theory (union-theories '(s260-trained-coordinate-transaction s260-model-transaction-at-source-site
           s260-opcode-of-any-transaction) (theory 'minimal-theory)))))
(defthmd s260-slow-opcode-takes-its-first-input-from-a-capture-register
 (implies (and (s14-progress-domain q) (member-eq (car (s260-address-instruction (nth 2 q))) '(:div :isqrt)))
    (s260-stored-argument-position-p (nth 2 q) 0))
 :hints (("Goal" :use (s260-running-register-limits-for-bank-strobes (:instance s260-all-slow-first-operands-come-from-named-scalars-or-bounded-scratch (pc (nth 2 q))))
    :in-theory (union-theories '(s260-slow-first-operand-layout-p) (theory 'minimal-theory)))))
(defthmd s260-trained-coordinate-first-stored-operand-is-its-read-from-the-trained-prefix
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)) (arg (s260-source-operand-template pc 0)))
  (implies (s260-stored-argument-position-p pc 0)
     (equal (cadar (cadr tx)) (acl2::tp-read (acl2::tp-address arg (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))) (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape) (s260-trained-tensors) tape))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-explicit-operands-keep-their-position-in-the-reference-transaction (index 0)
     (ins (s260-address-instruction (nth 2 q))) (env (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))) (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) tape)) (rom (s260-trained-tensors))))
   :in-theory (union-theories '(s260-zero-index-is-the-first-list-element s260-trained-coordinate-transaction s260-model-transaction-at-source-site
          s260-stored-argument-position-p s260-source-operand-template (:e natp) (:e <)) (theory 'minimal-theory)))))
(defthm s260-the-first-operand-in-a-trained-slow-transaction-fits-each-selected-scratch-register
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)) (arg (s260-source-operand-template pc 0))
      (bank (car arg)) (value (cadar (cadr tx))))
  (implies (and (s14-progress-domain q) (member-eq (car tx) '(:div :isqrt)))
    (and (s260-stored-argument-position-p pc 0)
         (implies (not (s260-scalar-key-p bank)) (signed-byte-p (s260-stored-operand-width bank) value)))))
 :hints (("Goal" :use (s260-trained-coordinate-uses-the-source-operation s260-slow-opcode-takes-its-first-input-from-a-capture-register
    s260-trained-coordinate-first-stored-operand-is-its-read-from-the-trained-prefix s260-indexed-dividend-at-a-trained-coordinate-has-the-physical-word-width)
    :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthm s260-every-first-operand-of-a-reached-root-or-division-fits-the-source-capture-register
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))
     (q (s260-saved-cursor ending fixed)) (pc (nth 2 q)) (tx (acl2::m5d-inflight rom model))
      (bank (car (s260-source-operand-template pc 0))) (value (cadar (cadr tx))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (member-eq (car tx) '(:div :isqrt)))
    (and (s260-stored-argument-position-p pc 0) (signed-byte-p (s260-stored-operand-width bank) value))))
 :hints (("Goal" :do-not '(preprocess) :use
    (stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
     (:instance s260-the-first-operand-in-a-trained-slow-transaction-fits-each-selected-scratch-register (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
     (:instance s260-reached-stored-argument-has-a-known-width-and-every-scalar-fits (index 0)))
    :in-theory (union-theories '(eql s260-zero-index-is-the-first-list-element) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-low-45-bits-of-a-64-bit-encoding
 (implies (unsigned-byte-p 45 v) (equal (4vec-concat 45 (loghead 64 v) 0) v))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val 4vec 2vec))))
(defthmd s260-slow-request-first-argument-is-the-measured-bus
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))) (request (mv-nth 1 (s260-instrumented-rise prior p fixed)))
      (bus (car (s260-port-values (s260-operand-outputs) pre))))
  (implies (bitp rx)
    (and (equal (s260-unit-x :divider request) bus) (equal (s260-unit-x :root request) (4vec-concat 45 bus 0)))))
 :hints (("Goal" :use (s260-divider-request-is-sampled-at-the-core-operand-pins
        stories260k-rtl-the-square-root-request-pin-carries-the-low-45-bits-of-the-first-arithmetic-argument
        (:instance s260-argument-output-words (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(car-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-reached-divider-numerator-and-root-radicand-arrives-at-the-unit-when-its-most-recent-write-matches
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

      (edge (+ (len segment) (1+ owner))) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
    ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
    (pre2 (mv-nth 1 (s260-service-rise s2 p2 fixed))) (request (mv-nth 1 (s260-instrumented-rise s2 p2 fixed)))
    (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model))) (tx (acl2::m5d-inflight rom model)) (x (cadar (cadr tx)))
    (status (s260-most-recent-operand-store (caar (cadr tx)) segment launched fixed (1+ owner) rom running)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (acl2::tp-get :age model) 0)
    (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (member-eq (car tx) '(:div :isqrt)))
    (and status (equal (s260-core-pin "age" pre2) 2)
      (implies (eq status :matched)
         (if (eq (car tx) :isqrt)
             (equal (s260-unit-x :root request) x)
           (and (equal (s260-unit-x :divider request) (loghead 64 x)) (equal (logext 64 (s260-unit-x :divider request)) x)))))))
 :hints (("Goal" :do-not '(preprocess) :use
    (s260-every-first-operand-of-a-reached-root-or-division-fits-the-source-capture-register
     (:instance stories260k-rtl-every-stored-scalar-or-scratch-argument-reaches-its-own-issue-bus-when-its-latest-write-matches (index 0))
     (:instance s260-reached-stored-argument-has-a-defining-write-and-its-fetched-bits (index 0))
     (:instance s260-reached-stored-argument-has-a-known-width-and-every-scalar-fits (index 0))
     stories260k-rtl-every-running-square-root-argument-fits-45-bits-and-every-reference-divisor-is-positive-and-fits-64-bits
     (:instance s260-slow-request-first-argument-is-the-measured-bus (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (rx issue-rx) (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-zero-index-is-the-first-list-element s260-signed-word-already-fits s260-low-45-bits-of-a-64-bit-encoding
         member-equal eq eql (:e equal) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
