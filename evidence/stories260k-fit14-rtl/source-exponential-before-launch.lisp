(in-package "SV")

(include-book "source-exponential-range-invariant" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Reset clears the exponential block. The core issues no lookup request
; while parked, including on the edge accepting the first STEP.

(defund s260-exp-quiet-sample-p (sample)
  (and (s260-exp-safe-sample-p sample)
       (equal (s260-pin '("core" "exponential" . "response_valid_o") sample) 0)))

(defund s260-saved-exp-quiet-p (prior fixed)
  (b* (((mv & pre &) (s260-instrumented-rise prior '(1 1) fixed)))
    (s260-exp-quiet-sample-p pre)))

(defthmd s260-exp-quiet-sample-through-a-released-low-sample
  (b* (((mv next & post) (s260-instrumented-rise prior pins fixed))
       (pre (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed))))
    (equal (s260-exp-quiet-sample-p pre) (s260-exp-quiet-sample-p post)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample)
           :in-theory (union-theories '(s260-exp-quiet-sample-p s260-exp-safe-sample-p s260-port-values s260-pin
                                       (:e s260-exponential-response-carry-paths) (:e endp)
                                       cons-equal (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-quiet-observation-ignores-the-released-rx
  (equal (s260-exp-quiet-sample-p (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
         (s260-saved-exp-quiet-p prior fixed))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exponential-response-and-state-carry-checked
                 (:instance s260-registers-ignore-serial-denotes
                   (paths (s260-exponential-response-carry-paths)) (table (s260-instrumented-ports))
                   (before prior)))
           :in-theory (union-theories '(s260-saved-exp-quiet-p s260-exp-quiet-sample-p s260-exp-safe-sample-p
                                       s260-instrumented-rise s260-port-values s260-pin mv-nth (:e zp)
                                       (:e s260-exponential-response-carry-paths) (:e endp)
                                       cons-equal (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-reset-contact-checked
  (s260-exact-integer-ports-p '(("core" "exponential" . "rst_n"))
                              (s260-instrumented-ports) *s260-reset-low-pins* '(0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exact-integer-ports-p) (:e s260-instrumented-ports))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-binary-reset-reaches-the-exponential-block
  (equal (s260-pin '("core" "exponential" . "rst_n")
                   (mv-nth 1 (s260-instrumented-rise prior (list 0 rx) fixed)))
         0)
  :hints (("Goal" :use (s260-exp-reset-contact-checked s260-low-driving-agrees
                 (:instance s260-exact-integer-ports-denote
                   (paths '(("core" "exponential" . "rst_n"))) (table (s260-instrumented-ports))
                   (bindings *s260-reset-low-pins*) (words '(0)) (env (s260-driving-env prior 0 0 rx fixed))))
           :in-theory (union-theories '(s260-port-values s260-instrumented-rise s260-pin mv-nth
                                       (:e zp) (:e car) (:e cdr) (:e endp) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defthmd s260-actual-reset-leaves-the-saved-exponential-block-quiet
  (implies (bitp rx)
    (s260-saved-exp-quiet-p (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed)) fixed))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-binary-reset-reaches-the-exponential-block
                 (:instance s260-exp-quiet-sample-through-a-released-low-sample (pins (list 0 rx)) (rx 1))
                 (:instance stories260k-rtl-exponential-reset-or-clear-establishes-the-safe-sample
                   (pins (list 0 rx)))
                 (:instance s260-an-idle-exponential-edge-clears-valid-and-response-fault (pins (list 0 rx))))
           :in-theory (union-theories '(s260-saved-exp-quiet-p s260-exp-quiet-sample-p
                                       s260-bit-pins-are-four-state (:e 4vec-p) cons-equal car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defconst *s260-exp-quiet-range-bindings*
  '(("range_fault_o" . 0) ("request_valid_i" . 0) ("response_valid_q" . 0)))

(defthmd s260-exp-quiet-range-specializes-to-zero
  (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) *s260-exp-quiet-range-bindings*) '(0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions)
                                             (:e s260-exp-range-flag-expression) (:e cons) (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-quiet-range-denotes-zero
  (implies (s260-binding-agrees-p *s260-exp-quiet-range-bindings* env)
           (equal (svex-eval (s260-exp-range-flag-expression) env) 0))
  :hints (("Goal" :use (s260-exp-quiet-range-specializes-to-zero
                 (:instance s260-specialized-expressions-denote
                   (xs (list (s260-exp-range-flag-expression))) (bindings *s260-exp-quiet-range-bindings*)))
           :in-theory (union-theories '(svexlist-eval s260-zero-exponential-expression-denotes-zero
                                       (:e consp) (:e car) (:e cdr) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-a-quiet-sample-with-no-request-binds-the-quiet-range-equation
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (env (s260-exp-edge-env pre fixed)))
    (implies (and (s260-exp-quiet-sample-p pre)
                  (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0))
             (s260-binding-agrees-p *s260-exp-quiet-range-bindings* (s260-exp-normalized-range-env env))))
  :hints (("Goal" :use (s260-exp-observed-valid-and-fault-bind-prior-encoding
                 (:instance s260-exp-edge-env-selects-the-sampled-control-pins
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-exp-normalized-range-env-selects-the-one-bit-fields
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed))))
           :in-theory (e/d (s260-exp-quiet-sample-p s260-exp-safe-sample-p s260-binding-agrees-p)
                           (svex-env-lookup svex-eval s260-exp-edge-env s260-exp-normalized-range-env
                            s260-exp-prior-invalid-encoding-expression s260-exp-current-bad-index-expression
                            s260-instrumented-rise s260-pin))
           :do-not-induct t)))

(defthmd s260-exp-no-request-from-a-quiet-sample-keeps-the-block-quiet
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (s260-exp-quiet-sample-p pre)
                  (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0))
             (s260-exp-quiet-sample-p post)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-exponential-edge-measures-range-valid-and-fault
                 s260-an-idle-exponential-edge-clears-valid-and-response-fault
                 s260-exp-a-quiet-sample-with-no-request-binds-the-quiet-range-equation
                 (:instance s260-exponential-range-uses-the-normalized-control-bits
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-exp-quiet-range-denotes-zero
                   (env (s260-exp-normalized-range-env
                          (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))))
           :in-theory (union-theories '(s260-exp-quiet-sample-p s260-exp-safe-sample-p cons-equal (:e bitp))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-parked-core-does-not-request-the-exponential-block
  (implies (s260-binding-agrees-p (s260-parked-bits) prior)
           (equal (s260-pin '("core" "exponential" . "request_valid_i")
                            (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                  0))
  :hints (("Goal" :use (s260-parked-work-is-silent
                 (:instance s260-parked-work-port-zero (path '("core" "exponential" . "request_valid_i"))
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '((:e s260-parked-work-port-p)) (theory 'minimal-theory)))))

(defthmd s260-parked-pin-preserves-the-saved-quiet-exponential-block
  (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                (s260-binding-agrees-p (s260-parked-bits) prior) (s260-saved-exp-quiet-p prior fixed))
           (s260-saved-exp-quiet-p (mv-nth 0 (s260-instrumented-rise prior p fixed)) fixed))
  :hints (("Goal" :cases ((equal (car p) 1))
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-actual-reset-leaves-the-saved-exponential-block-quiet (rx (cadr p)))
                 (:instance s260-a-parked-core-does-not-request-the-exponential-block (rx (cadr p)))
                 (:instance s260-exp-quiet-observation-ignores-the-released-rx (rx (cadr p)))
                 (:instance s260-exp-quiet-sample-through-a-released-low-sample (pins p) (rx 1))
                 (:instance s260-exp-no-request-from-a-quiet-sample-keeps-the-block-quiet (pins p)))
           :in-theory (union-theories '(s260-saved-exp-quiet-p s260-bit-pins-are-four-state bitp eq eql)
                                     (theory 'minimal-theory)))))

(defthmd s260-exponential-block-stays-quiet-through-prelaunch-command-history
  (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                (s260-command-invariant prior fixed s g) (s260-saved-exp-quiet-p prior fixed))
           (s260-saved-exp-quiet-p (s260-state-after-pins pins prior fixed) fixed))
  :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s nil g)
           :in-theory (union-theories '(s260-induct-before-step s260-state-after-pins s260-before-accepted-step-p
                                       acl2::tp-pins-p endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s260-command-at-binary-pin (p (car pins)) (ghost nil))
                 (:instance s260-parked-pin-preserves-the-saved-quiet-exponential-block (p (car pins))))
           :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins)
                    (s260-state-after-pins pins prior fixed))
           :in-theory (union-theories '(s260-command-invariant endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-exponential-block-is-quiet-through-the-first-launch
  (b* ((fixed (s260-source-configuration))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (after (mv-nth 0 (s260-instrumented-rise before (list 1 rx) fixed))))
    (implies (and (acl2::tp-pins-p history)
                  (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1)
                  (bitp rx))
             (s260-saved-exp-quiet-p after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-launch-context-from-reset
                 (:instance s260-actual-reset-leaves-the-saved-exponential-block-quiet
                   (rx 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
                   (fixed (s260-source-configuration)))
                 (:instance s260-reset-command-invariant
                   (rx 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
                   (fixed (s260-source-configuration)))
                 (:instance s260-exponential-block-stays-quiet-through-prelaunch-command-history
                   (pins history) (edge 1) (prior (s260-post-reset-state powerup))
                   (fixed (s260-source-configuration)) (s (acl2::tp-reset)) (g nil))
                 (:instance s260-parked-pin-preserves-the-saved-quiet-exponential-block
                   (p (list 1 rx)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))))
           :in-theory (union-theories '(s260-command-invariant s260-post-reset-state eql (:e bitp)
                                       car-cons cdr-cons len (:e binary-+) (:e consp) true-listp (:e endp))
                                     (theory 'minimal-theory))))
  :rule-classes nil)
