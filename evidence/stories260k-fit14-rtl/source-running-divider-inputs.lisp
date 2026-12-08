(in-package "SV")

(include-book "source-running-slow-operand-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-issue-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-root-slot-wires" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s260-div-argument-pins* '(("core" . "arg0") ("core" . "arg1")))
(defconst *s260-div-request-pins* '(("core" "divider" . "request_numerator_i") ("core" "divider" . "request_denominator_i")))
(defthmd s260-divider-request-contacts-are-the-core-argument-wires
 (and (equal (s260-copy-observables *s260-div-argument-pins* nil) (s260-copy-observables *s260-div-request-pins* nil))
      (s260-projected-paths-known-p *s260-div-request-pins* (s260-instrumented-ports))
      (s260-projected-paths-known-p *s260-div-argument-pins* (s260-instrumented-ports))
      (s260-projected-paths-known-p *s260-div-argument-pins* (cadr (s260-machine)))
      (s260-projected-paths-known-p nil (s260-instrumented-ports)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-copy-observables) (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)
    (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-divider-request-is-sampled-at-the-core-operand-pins
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (bitp rx)
    (and (equal (s260-unit-x :divider sample) (s260-core-pin "arg0" pre)) (equal (s260-unit-d :divider sample) (s260-core-pin "arg1" pre)))))
 :hints (("Goal" :use (s260-divider-request-contacts-are-the-core-argument-wires
    (:instance s260-edge-contact-exprs-denote (low *s260-div-request-pins*) (high nil))
    (:instance s260-edge-contact-exprs-denote (low *s260-div-argument-pins*) (high nil))
    (:instance s260-original-groups-on-both-edges (paths *s260-div-argument-pins*) (pins (list 1 rx))))
   :in-theory (union-theories '(s260-copy-observables s260-unit-x s260-unit-d s260-engine-pin s260-arithmetic-prefix
      s260-core-pin s260-pin s260-port-values s260-copy-pin-lists endp atom binary-append eq (:e equal) (:e binary-append) (:e consp)
      (:e car) (:e cdr) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-argument-output-words
 (equal (s260-port-values (s260-operand-outputs) pre)
    (list (s260-core-pin "arg0" pre) (s260-core-pin "arg1" pre) (s260-core-pin "arg2" pre) (s260-core-pin "arg3" pre)))
 :hints (("Goal" :in-theory (enable s260-operand-outputs s260-port-values s260-core-pin s260-pin))))
(defthmd s260-operand-bus-takes-its-second-expression
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (pc (s260-core-pin "pc" pre)) (args (cddr (s260-address-instruction pc))))
  (implies (and (bitp rx) (natp pc) (< pc 104) (consp args) (consp (cdr args)))
   (equal (s260-core-pin "arg1" pre) (svex-eval (s14-operand-expression (cadr args)) (s260-operand-pin-env pre)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx))))
     :expand ((:free (args) (s14-expected-issue-args args 4)) (:free (args) (s14-expected-issue-args args 3)))
     :in-theory (union-theories '(s260-argument-output-words s260-address-instruction s260-core-pin s260-pin s260-bit-pins-are-four-state
       svexlist-eval-of-cons cons-equal (:e bitp) (:e 4vec-p) (:e equal) (:e binary-+) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-offered-immediate-denotes-its-integer
 (implies (unsigned-byte-p 64 value) (equal (svex-eval (s14-operand-expression value) env) value))
 :hints (("Goal" :in-theory (e/d (s14-operand-expression s260-literal-word-evaluates) (svex-eval)))))
(defthmd s260-three-divider-argument-sources-in-the-environment
 (let ((env (s260-operand-pin-env pre)))
  (and (equal (svex-env-lookup "den_operand" env) (s260-core-pin "den_operand" pre))
       (equal (svex-env-lookup "sum_q" env) (s260-core-pin "sum_q" pre))
       (equal (svex-env-lookup "a_operand" env) (s260-core-pin "a_operand" pre))))
 :hints (("Goal" :in-theory (enable s260-operand-pin-env s260-core-pin s260-pin s260-port-values s260-operand-paths s260-operand-sources svex-env-lookup))))
(defthmd s260-variable-divider-templates-denote-the-measured-words
 (let ((env (s260-operand-pin-env pre)))
  (and (equal (svex-eval (s14-operand-expression '(:den)) env) (s260-signed-bus 48 (s260-core-pin "den_operand" pre)))
       (equal (svex-eval (s14-operand-expression '(:sum (acl2::head acl2::i))) env) (s260-signed-bus 40 (s260-core-pin "sum_q" pre)))
       (equal (svex-eval (s14-operand-expression '(:a)) env) (4vec-concat 64 (s260-core-pin "a_operand" pre) 0))))
 :hints (("Goal" :use (s260-three-divider-argument-sources-in-the-environment)
   :in-theory (e/d (s260-signed-bus s260-string-wire-denotes s260-literal-word-evaluates svex-eval svexlist-eval svex-apply)
            (svex-env-lookup s260-operand-pin-env 4vec-concat 4vec-sign-ext s14-operand-expression))
   :do-not-induct t)))
(defund s260-divider-denominator-pins (pc pre)
 (cond ((member-equal pc '(8 65 96)) (s260-signed-bus 48 (s260-core-pin "den_operand" pre)))
       ((equal pc 52) (s260-signed-bus 40 (s260-core-pin "sum_q" pre)))
       ((equal pc 82) (4vec-concat 64 (s260-core-pin "a_operand" pre) 0))
       (t (cadddr (s260-address-instruction pc)))))
(defthmd s260-divider-selected-port-agrees-with-template
 (b* ((ins (s260-address-instruction pc)) (expr (s14-operand-expression (cadddr ins))))
   (implies (and (natp pc) (< pc 104) (eq (car ins) :div))
      (and (consp (cddr ins)) (consp (cdddr ins)) (equal (svex-eval expr (s260-operand-pin-env pre)) (s260-divider-denominator-pins pc pre)))))
 :hints (("Goal" :use (s260-all-source-sites-have-the-checked-slow-operand-form s260-variable-divider-templates-denote-the-measured-words
      (:instance s260-offered-immediate-denotes-its-integer (value (cadddr (s260-address-instruction pc))) (env (s260-operand-pin-env pre))))
  :in-theory (union-theories '(s260-divider-denominator-pins s260-slow-input-shape eq) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-divider-request-port-selects-the-actual-scalar-attention-word-or-positive-literal-at-every-division-site
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (pc (s260-core-pin "pc" pre)))
  (implies (and (bitp rx) (natp pc) (< pc 104) (eq (car (s260-address-instruction pc)) :div))
     (and (equal (s260-unit-x :divider sample) (s260-core-pin "arg0" pre))
          (equal (s260-unit-d :divider sample) (s260-divider-denominator-pins pc pre)))))
 :hints (("Goal" :use (s260-divider-request-is-sampled-at-the-core-operand-pins s260-operand-bus-takes-its-second-expression
   (:instance s260-divider-selected-port-agrees-with-template (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
      (pc (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
   :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defthmd s260-live-literal-divider-has-the-reference-denominator
 (b* ((ins (s260-address-instruction pc)) (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)) (literal (cadddr ins)))
   (implies (and (natp pc) (< pc 104) (eq (car tx) :div) (not (member-equal pc '(8 52 65 82 96))))
      (and (eq (car ins) :div) (posp literal) (unsigned-byte-p 64 literal) (equal (cadadr (cadr tx)) literal))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-all-source-sites-have-the-checked-slow-operand-form
    (:instance s260-simple-root-and-divider-transaction-arguments (ins (s260-address-instruction pc)) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-second-argument-comes-from-the-argument-tail (args (cddr (s260-address-instruction pc))) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-immediate-argument-value (args (cdddr (s260-address-instruction pc))) (env (s260-reference-index-env i j k ell pos))))
   :in-theory (union-theories '(s260-model-transaction-at-source-site s260-opcode-of-any-transaction s260-slow-input-shape
       member-equal posp eq (:e equal) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-divider-immediate-reaches-the-physical-denominator-pin
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
      (pc (s260-core-pin "pc" pre)) (tx (acl2::m5d-inflight rom s)) (den (cadadr (cadr tx))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (eq (car tx) :div)
        (not (member-equal pc '(8 52 65 82 96))))
     (and (posp den) (unsigned-byte-p 64 den) (equal (s260-unit-d :divider sample) den))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-running-pre-pins-identify-their-program-point
     stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
     stories260k-rtl-the-divider-request-port-selects-the-actual-scalar-attention-word-or-positive-literal-at-every-division-site
     (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
     (:instance s260-live-literal-divider-has-the-reference-denominator (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
       (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
       (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
   :in-theory (union-theories '(s260-core-matches-running-model s260-divider-denominator-pins s260-site-transaction-for-cursor
        member-equal eq (:e equal) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-all-twelve-literal-divider-sites-drive-the-positive-reference-denominator-on-the-actual-request-bus
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
    (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
    ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
    (model (s260-reference-after-pins segment (1+ owner) rom running)) (tx (acl2::m5d-inflight rom model))
    (ending (s260-state-after-pins segment launched fixed)) (pc (nth 2 (s260-saved-cursor ending fixed)))
    (sample (mv-nth 1 (s260-instrumented-rise ending (list 1 next-rx) fixed))) (den (cadadr (cadr tx))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
    (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
    (bitp next-rx) (eq (car tx) :div) (not (member-equal pc '(8 52 65 82 96))))
    (and (equal (s260-unit-d :divider sample) den) (posp den) (unsigned-byte-p 64 den))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-step-establishes-actual-model-agreement s260-last-position-agrees-at-first-launch
     (:instance s260-tape-extent-through-any-running-prefix (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom rom) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
     (:instance s260-running-pre-pins-identify-their-program-point (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx next-rx))
     (:instance s260-running-divider-immediate-reaches-the-physical-denominator-pin (rx next-rx) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)
