(in-package "SV")

(include-book "source-next-step-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Both iterative units stay idle across a stopped command and reset.

(defthmd s260-cancel-specializes-both-iterative-register-banks-to-zero
  (implies (member-eq engine '(:root :divider))
           (and (equal (s260-specialize-expressions (cdr (s260-arithmetic-eqs engine)) '(("cancel_i" . 1)))
                       (s260-zero-unit engine))
                (s260-binding-agrees-p '(("cancel_i" . 1))
                                       (s260-engine-edge-env engine regs rst 1 req x d consume))))
  :hints (("Goal" :cases ((eq engine :root))
           :in-theory (enable s260-engine-edge-env s260-arithmetic-input-names
                              s260-binding-agrees-p svex-env-lookup))))

(defthmd s260-cancel-zeroes-the-iterative-registers
  (implies (member-eq engine '(:root :divider))
           (equal (cdr (s260-engine-edge engine regs rst 1 req x d consume))
                  (s260-zero-unit engine)))
  :hints (("Goal" :use (s260-cancel-specializes-both-iterative-register-banks-to-zero
                       (:instance s260-slow-specializations-fit-the-input-environment
                         (env (s260-engine-edge-env engine regs rst 1 req x d consume)))
                       (:instance s260-specialized-expressions-denote
                         (xs (cdr (s260-arithmetic-eqs engine))) (bindings '(("cancel_i" . 1)))
                         (env (s260-engine-edge-env engine regs rst 1 req x d consume))))
           :in-theory (union-theories '(s260-cdr-of-engine-edge) (theory 'minimal-theory)))))

(defthmd s260-cancel-contact-on-a-released-clock-follows-clear
  (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (and (bitp rx) (member-eq engine '(:root :divider)))
             (equal (s260-engine-pin engine "cancel_i" pre) (s260-pin "clear" pre))))
  :hints (("Goal" :use ((:instance s260-unit-inherited-reset-and-cancel (pins (list 1 rx)))
                       (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx)))
                       (:instance s260-same-command-contact (pins (list 1 rx)) (path '("core" . "cancel")))
                       (:instance s260-same-command-contact (pins (list 1 rx)) (path "clear")))
           :in-theory (union-theories '(s260-core-pin (:e bitp) (:e s260-original-name-p) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-stopped-service-does-not-consume-an-engine-response
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (s260-binding-agrees-p (s260-parked-bits) prior) (member-eq engine '(:root :divider)))
             (equal (s260-engine-pin engine "response_ready_i" pre) 0)))
  :hints (("Goal" :cases ((eq engine :root)) :use (s260-parked-work-is-silent
            (:instance s260-parked-work-port-zero (path '("core" "root" . "response_ready_i"))
              (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
            (:instance s260-parked-work-port-zero (path '("core" "divider" . "response_ready_i"))
              (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-engine-pin (:e s260-arithmetic-prefix) (:e binary-append) (:e s260-parked-work-port-p)
                         member-equal eq endp atom (:e car) (:e cdr) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-typed-iterative-unit-stays-idle-on-a-released-command-edge
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (member-eq engine '(:root :divider))
                  (s260-command-state-with-cache-p prior fixed s g)
                  (s260-typed-idle-unit engine (s260-saved-engine engine prior fixed)))
             (s260-typed-idle-unit engine (s260-saved-engine engine next fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cancel-contact-on-a-released-clock-follows-clear
                 s260-stopped-service-does-not-consume-an-engine-response
                 s260-stopped-service-does-not-request-either-unit
                 s260-physical-command-with-cache
                 (:instance s260-saved-unit-on-source-edge (pins (list 1 rx)))
                 (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx))))
           :in-theory (union-theories '(s260-parked-table-inputs-p s260-command-state-with-cache-p
                         s260-typed-idle-unit-retains-its-registers-when-another-opcode-runs
                         s260-cancel-zeroes-the-iterative-registers s260-zero-unit-is-typed-idle
                         bitp (:e bitp) (:e eql) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-typed-iterative-unit-stays-idle-on-a-binary-command-edge
  (b* (((mv next & &) (s260-instrumented-rise prior p fixed)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (member-eq engine '(:root :divider)) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-typed-idle-unit engine (s260-saved-engine engine prior fixed)))
             (s260-typed-idle-unit engine (s260-saved-engine engine next fixed))))
  :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
                       (:instance s260-saved-unit-after-effective-reset (rx (cadr p)))
                       (:instance s260-typed-iterative-unit-stays-idle-on-a-released-command-edge (rx (cadr p))))
           :in-theory (union-theories '(s260-zero-unit-is-typed-idle bitp eq eql (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-typed-iterative-units-stay-idle-through-command-traffic
  (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                (s260-command-state-with-cache-p prior fixed s g)
                (s260-idle-arithmetic-units-p prior fixed))
           (s260-idle-arithmetic-units-p (s260-state-after-pins pins prior fixed) fixed))
  :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s nil g)
           :in-theory (union-theories '(s260-induct-before-step endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin-with-cache (p (car pins)) (ghost nil) (rest nil) (records nil))
                                (:instance s260-typed-iterative-unit-stays-idle-on-a-binary-command-edge (p (car pins)) (engine :root))
                                (:instance s260-typed-iterative-unit-stays-idle-on-a-binary-command-edge (p (car pins)) (engine :divider)))
           :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins)
                    (s260-state-after-pins pins prior fixed))
           :in-theory (union-theories '(s260-idle-arithmetic-units-p (:e member-equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-state-after-pins pins prior fixed))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; A commit and a subsequent accepted STEP leave well-typed idle units.

(defthmd s260-the-first-commit-leaves-both-engine-register-banks-typed-idle
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p))) (edge (+ origin (len segment)))
       (prior (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p edge rom ref)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running))
             (s260-idle-arithmetic-units-p
               (mv-nth 0 (s260-instrumented-rise prior p fixed)) fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-matches-without-assumed-retirements (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-all-matching-first-run-boundaries-have-idle-units (segment (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-noncancelling-model-commit-starts-a-reply
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-running-segment-that-ends-with-a-reply-ends-at-age-zero
                   (pins (append segment (list (list 1 finish-rx)))) (prior launched)
                   (fixed (s260-source-configuration)) (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p s260-core-matches-running-model
                         s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-warm-accepted-step-is-a-ready-slot-entry
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (s260-idle-arithmetic-units-p prior fixed)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (s260-ready-slot-entry next fixed rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-warm-launch-aligns-the-physical-controller-and-reference-plan
                 s260-reference-launch-tape-and-serial-prefix
                 (:instance s260-typed-iterative-unit-stays-idle-on-a-released-command-edge (engine :root))
                 (:instance s260-typed-iterative-unit-stays-idle-on-a-released-command-edge (engine :divider)))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-idle-arithmetic-units-p
                         s260-ready-slot-entry eql (:e member-equal))
                                      (theory 'minimal-theory)))))

; Carry the arithmetic entry condition through the actual command suffix.

(defthmd s260-next-command-prefix-establishes-idle-register-types-for-both-engines
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref))
             (s260-idle-arithmetic-units-p (s260-state-after-pins suffix after fixed) fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-restores-the-command-state-with-a-populated-cache
                 s260-the-first-commit-leaves-both-engine-register-banks-typed-idle
                 (:instance s260-typed-iterative-units-stay-idle-through-command-traffic
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

(defthmd s260-next-step-obtains-a-ready-slot-after-the-first-command-suffix
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (before-next (s260-state-after-pins suffix after fixed))
       (model-next (s260-reference-after-pins suffix edge rom ref))
       (launch-edge (+ edge (len suffix)))
       (launch-pin (list 1 next-rx))
       ((mv next & &) (s260-instrumented-rise before-next launch-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle launch-pin launch-edge rom model-next)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (s260-ready-slot-entry next fixed rom next-model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 s260-next-command-prefix-establishes-idle-register-types-for-both-engines
                 (:instance s260-a-warm-accepted-step-is-a-ready-slot-entry
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx next-rx)
                   (edge (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)))
                   (prior (s260-state-after-pins suffix
                           (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                           (s260-source-configuration)))
                   (s (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                         (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                    origin (s260-trained-tensors) running)))
                   (g (s260-serializer-after-pins suffix
                         (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                         (s260-source-configuration)
                         (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))))
           :in-theory (theory 'minimal-theory))))
