(in-package "SV")

(include-book "source-slow-slot-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-opening-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-zero-unit (engine) (if (eq engine :root) '(0 0 0 0 0 0 0 0) '(0 0 0 0 0 0 0 0 0 0 0)))
(defund s260-zero-unit-bindings (engine)
 (acons "request_valid_i" 0 (pairlis$ (s260-arithmetic-output-names engine) (s260-zero-unit engine))))
(defthmd s260-slow-units-reset-or-remain-all-zero
 (implies (member-eq engine '(:root :divider))
  (and (consp (s260-arithmetic-eqs engine))
       (equal (s260-specialize-expressions (cdr (s260-arithmetic-eqs engine)) '(("rst_n" . 0))) (s260-zero-unit engine))
       (equal (s260-specialize-expressions (cdr (s260-arithmetic-eqs engine)) (s260-zero-unit-bindings engine)) (s260-zero-unit engine))))
 :hints (("Goal" :cases ((equal engine :root)) :in-theory (union-theories '(member-equal endp atom (:e s260-arithmetic-eqs) (:e s260-zero-unit-bindings)
       (:e s260-specialize-expressions) (:e s260-zero-unit) (:e car) (:e cdr) (:e consp) (:e member-equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))
(defthmd s260-slow-specializations-fit-the-input-environment
 (implies (member-eq engine '(:root :divider))
 (and (s260-binding-agrees-p '(("rst_n" . 0)) (s260-engine-edge-env engine regs 0 cut req x d consume))
      (s260-binding-agrees-p (s260-zero-unit-bindings engine) (s260-engine-edge-env engine (s260-zero-unit engine) rst cut 0 x d consume))
      (equal (svexlist-eval (s260-zero-unit engine) env) (s260-zero-unit engine))))
 :hints (("Goal" :cases ((eq engine :root))
    :in-theory (enable s260-zero-unit-bindings s260-zero-unit s260-engine-edge-env s260-arithmetic-input-names s260-arithmetic-output-names
               s260-binding-agrees-p svex-env-lookup svexlist-eval svex-eval))))
(defthmd s260-cdr-of-engine-edge
 (implies (member-eq engine '(:root :divider))
  (equal (cdr (s260-engine-edge engine regs rst cut req x d consume))
         (svexlist-eval (cdr (s260-arithmetic-eqs engine)) (s260-engine-edge-env engine regs rst cut req x d consume))))
 :hints (("Goal" :use (s260-slow-units-reset-or-remain-all-zero)
    :expand ((:free (e) (svexlist-eval (s260-arithmetic-eqs engine) e)))
    :in-theory (union-theories '(s260-slot-edge-uses-the-wire-environment endp atom cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reset-unit-with-arbitrary-prior-state
 (implies (member-eq engine '(:root :divider))
    (equal (cdr (s260-engine-edge engine regs 0 cut req x d consume)) (s260-zero-unit engine)))
 :hints (("Goal" :use (s260-slow-units-reset-or-remain-all-zero
       (:instance s260-slow-specializations-fit-the-input-environment (env (s260-engine-edge-env engine regs 0 cut req x d consume)))
       (:instance s260-specialized-expressions-denote (xs (cdr (s260-arithmetic-eqs engine))) (bindings '(("rst_n" . 0))) (env (s260-engine-edge-env engine regs 0 cut req x d consume))))
    :in-theory (union-theories '(s260-cdr-of-engine-edge) (theory 'minimal-theory)))))
(defthmd s260-parked-unit-keeps-every-register-zero
 (implies (member-eq engine '(:root :divider))
    (equal (cdr (s260-engine-edge engine (s260-zero-unit engine) rst cut 0 x d consume)) (s260-zero-unit engine)))
 :hints (("Goal" :use (s260-slow-units-reset-or-remain-all-zero
       (:instance s260-slow-specializations-fit-the-input-environment (env (s260-engine-edge-env engine (s260-zero-unit engine) rst cut 0 x d consume)))
       (:instance s260-specialized-expressions-denote (xs (cdr (s260-arithmetic-eqs engine))) (bindings (s260-zero-unit-bindings engine))
                    (env (s260-engine-edge-env engine (s260-zero-unit engine) rst cut 0 x d consume))))
    :in-theory (union-theories '(s260-cdr-of-engine-edge) (theory 'minimal-theory)))))

(defthmd s260-instrumented-core-reset-contact
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (and (bitp (car pins)) (bitp (cadr pins))) (equal (s260-core-pin "rst_n" pre) (car pins))))
 :hints (("Goal" :use (s260-running-reset-and-cancel-contacts (:instance s260-pin-in-both-machine-samples (path '("core" . "rst_n"))))
   :in-theory (union-theories '(s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-saved-unit-on-source-edge
 (b* (((mv next pre &) (s260-instrumented-rise prior pins fixed)) (regs (s260-port-values (s260-engine-all-paths engine) pre)))
  (implies (and (member-eq engine '(:root :divider)) (bitp (car pins)) (bitp (cadr pins)))
    (equal (s260-saved-engine engine next fixed)
     (cdr (s260-engine-edge engine regs (car pins) (s260-engine-pin engine "cancel_i" pre)
           (s260-engine-pin engine "request_valid_i" pre) (s260-unit-x engine pre) (s260-engine-pin engine "request_denominator_i" pre)
           (s260-engine-pin engine "response_ready_i" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-engine-full-sample-uses-its-edge s260-slow-registers-cross-the-clock
      s260-unit-inherited-reset-and-cancel s260-instrumented-core-reset-contact)
    :in-theory (union-theories '(s260-unit-x s260-bit-pins-are-four-state car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-saved-unit-after-effective-reset
 (b* ((pins (list 0 rx)) ((mv next & &) (s260-instrumented-rise prior pins fixed)))
  (implies (and (bitp rx) (member-eq engine '(:root :divider)))
     (equal (s260-saved-engine engine next fixed) (s260-zero-unit engine))))
 :hints (("Goal" :use ((:instance s260-saved-unit-on-source-edge (pins (list 0 rx))))
    :in-theory (union-theories '(s260-reset-unit-with-arbitrary-prior-state (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-saved-unit-quiet-until-a-request
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior pins fixed)))
  (implies (and (bitp rx) (member-eq engine '(:root :divider)) (equal (s260-saved-engine engine prior fixed) (s260-zero-unit engine))
                (equal (s260-engine-pin engine "request_valid_i" pre) 0))
     (equal (s260-saved-engine engine next fixed) (s260-zero-unit engine))))
 :hints (("Goal" :use ((:instance s260-saved-unit-on-source-edge (pins (list 1 rx))) (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx))))
    :in-theory (union-theories '(s260-parked-unit-keeps-every-register-zero (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-stopped-service-does-not-request-either-unit
 (implies (and (s260-binding-agrees-p (s260-parked-bits) prior) (member-eq engine '(:root :divider)))
   (equal (s260-engine-pin engine "request_valid_i" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) 0))
 :hints (("Goal" :cases ((eq engine :root)) :use (s260-parked-work-is-silent
       (:instance s260-parked-work-port-zero (path '("core" "root" . "request_valid_i")) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
       (:instance s260-parked-work-port-zero (path '("core" "divider" . "request_valid_i")) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-engine-pin (:e s260-arithmetic-prefix) (:e binary-append) (:e s260-parked-work-port-p)
       member-equal eq endp atom (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-stopped-command-pin-preserves-every-unit-register
 (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p)) (member-eq engine '(:root :divider))
    (s260-binding-agrees-p (s260-parked-bits) prior) (equal (s260-saved-engine engine prior fixed) (s260-zero-unit engine)))
    (equal (s260-saved-engine engine (mv-nth 0 (s260-instrumented-rise prior p fixed)) fixed) (s260-zero-unit engine)))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
       (:instance s260-saved-unit-after-effective-reset (rx (cadr p))) (:instance s260-saved-unit-quiet-until-a-request (rx (cadr p)))
       (:instance s260-stopped-service-does-not-request-either-unit (rx (cadr p))))
    :in-theory (union-theories '(bitp eq eql) (theory 'minimal-theory)))))
(defthmd s260-units-through-prelaunch-command-history
 (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s) (s260-command-invariant prior fixed s g)
            (member-eq engine '(:root :divider)) (equal (s260-saved-engine engine prior fixed) (s260-zero-unit engine)))
   (equal (s260-saved-engine engine (s260-state-after-pins pins prior fixed) fixed) (s260-zero-unit engine)))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s nil g)
     :in-theory (union-theories '(s260-induct-before-step s260-state-after-pins s260-before-accepted-step-p acl2::tp-pins-p endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)) (ghost nil)) (:instance s260-stopped-command-pin-preserves-every-unit-register (p (car pins))))
    :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-state-after-pins pins prior fixed))
     :in-theory (union-theories '(s260-command-invariant endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cold-units-in-post-reset-state
 (implies (member-eq engine '(:root :divider)) (equal (s260-saved-engine engine (s260-post-reset-state powerup) (s260-source-configuration)) (s260-zero-unit engine)))
 :hints (("Goal" :use ((:instance s260-saved-unit-after-effective-reset (rx 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-post-reset-state (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-slow-units-still-zero-on-first-launch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (member-eq engine '(:root :divider)))
    (equal (s260-saved-engine engine (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-zero-unit engine)))
 :hints (("Goal" :use (s260-first-launch-context-from-reset s260-cold-units-in-post-reset-state
       (:instance s260-reset-command-invariant (rx 1) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (fixed (s260-source-configuration)))
       (:instance s260-units-through-prelaunch-command-history (pins history) (edge 1) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (s (acl2::tp-reset)) (g nil))
       (:instance s260-stopped-service-does-not-request-either-unit (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)))
       (:instance s260-saved-unit-quiet-until-a-request (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-command-invariant s260-post-reset-state eql (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-request-environment-has-opcode
 (equal (svex-env-lookup "op" (pairlis$ *s14-slow-inputs* (list rst cancel busy fault age op))) (4vec-fix op))
 :hints (("Goal" :in-theory (enable svex-env-lookup))))
(defthmd s260-other-opcodes-disconnect-the-slow-pair
 (implies (member-equal op '(0 1 6)) (equal (s14-slow-requests rst cancel busy fault age op) '(0 0 0 0)))
 :hints (("Goal" :cases ((equal op 0) (equal op 1) (equal op 6))
 :use ((:instance s260-specialized-expressions-denote (xs *s14-engine-requests*) (bindings '(("op" . 0))) (env (pairlis$ *s14-slow-inputs* (list rst cancel busy fault age op))))
(:instance s260-specialized-expressions-denote (xs *s14-engine-requests*) (bindings '(("op" . 1))) (env (pairlis$ *s14-slow-inputs* (list rst cancel busy fault age op))))
(:instance s260-specialized-expressions-denote (xs *s14-engine-requests*) (bindings '(("op" . 6))) (env (pairlis$ *s14-slow-inputs* (list rst cancel busy fault age op)))))
 :in-theory (union-theories '(s14-slow-requests return-last (:e s260-specialize-expressions) (:e svexlist-eval)
       s260-evaluate-list-of-integers (:e integer-listp) s260-binding-agrees-p s260-request-environment-has-opcode member-equal endp atom
       (:e integerp) (:e 4vec-fix) (:e svar-p) (:e car) (:e cdr) (:e consp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-short-opcodes-do-not-request-a-unit
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (implies (and (member-equal (s260-core-pin "op" pre) '(0 1 6)) (member-eq engine '(:root :divider)))
    (equal (s260-engine-pin engine "request_valid_i" pre) 0)))
 :hints (("Goal" :cases ((equal engine :root)) :use ((:instance s260-request-pair-on-source (rst (s260-core-pin "rst_n" (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (cancel (s260-core-pin "cancel" (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (busy (s260-core-pin "busy" (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (fault (s260-core-pin "fault" (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (age (s260-core-pin "age" (mv-nth 1 (s260-instrumented-rise prior pins fixed)))) (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
  :in-theory (union-theories '(s260-slot-contact-values s260-other-opcodes-disconnect-the-slow-pair s260-pair-of-request-samples
      member-equal endp atom (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-opening-opcode-on-the-actual-edge
 (implies (and (bitp (car pins)) (equal (car pins) 1) (bitp (cadr pins)) (unsigned-byte-p 11 tick) (< tick 1048) (unsigned-byte-p 7 limit)
     (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit)))
     (member-equal (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior pins fixed))) '(0 1 6)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-opening-clock-equations s260-carry-source-cursor s260-service-decode-is-the-progress-decode
      (:instance s260-cursor-decode-observables (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (:instance s260-pin-in-both-machine-samples (path '("core" . "op"))))
   :in-theory (union-theories '(s260-opening-position-is-zero s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p)
       s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s260-no-slow-register-changes-on-an-opening-clock
 (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (natp tick) (< tick 1048)
     (unsigned-byte-p 7 limit) (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
     (member-eq engine '(:root :divider)) (equal (s260-saved-engine engine prior fixed) (s260-zero-unit engine)))
    (equal (s260-saved-engine engine (mv-nth 0 (s260-instrumented-rise prior p fixed)) fixed) (s260-zero-unit engine)))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-saved-unit-quiet-until-a-request (rx (cadr p)))
     (:instance s260-opening-opcode-on-the-actual-edge (pins p)) (:instance s260-short-opcodes-do-not-request-a-unit (pins p)))
     :in-theory (union-theories '(natp unsigned-byte-p integer-range-p (:e expt) (:e bitp) (:e integerp) (:e <) eql) (theory 'minimal-theory)))))
(defthmd s260-both-slow-units-stay-parked-through-opening
 (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
          (natp tick) (<= (+ tick (len pins)) 1048) (unsigned-byte-p 7 limit)
          (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
          (member-eq engine '(:root :divider)) (equal (s260-saved-engine engine prior fixed) (s260-zero-unit engine)))
      (equal (s260-saved-engine engine (s260-state-after-pins pins prior fixed) fixed) (s260-zero-unit engine)))
 :hints (("Goal" :induct (s260-opening-induct pins prior fixed tick)
       :in-theory (union-theories '(s260-opening-induct s260-released-before-clear-p acl2::tp-pins-p s260-state-after-pins s260-same-service-state len endp atom) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance s260-released-pin-opening-step (p (car pins))) (:instance s260-opening-index-bounds (k (len (cdr pins))))
                             (:instance s260-no-slow-register-changes-on-an-opening-clock (p (car pins))))
     :expand ((acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (s260-state-after-pins pins prior fixed) (len pins))
     :in-theory (union-theories '(s260-same-service-state nfix natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-both-arithmetic-units-start-the-first-square-root-with-reset-contents
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (acl2::tp-pins-p segment) (s260-released-inputs-p segment) (<= (len segment) 1048) (member-eq engine '(:root :divider)))
     (equal (s260-saved-engine engine (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)) (s260-zero-unit engine)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-slow-units-still-zero-on-first-launch s260-receiver-lead-after-first-launch s260-first-launch-context-from-reset
          stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
          (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (:instance s260-last-position-width (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
          (:instance s260-enough-time-before-next-byte (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
          (:instance s260-both-slow-units-stay-parked-through-opening (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (tick 0) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
       :in-theory (union-theories '(s260-command-invariant s260-opening-cursor-at-zero posp natp (:e natp) (:type-prescription len)
                    (:e <) unicity-of-0 fix) (theory 'minimal-theory)))) :rule-classes nil)
