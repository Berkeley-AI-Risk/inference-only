(in-package "SV")

(include-book "source-cached-step-commit-invariants" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-clear-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The parked state supplies the premises of the next STEP and survives intervening commands.

(defund s260-cached-command-ready-p (prior s g)
  (let ((fixed (s260-source-configuration)))
    (and (s260-command-state-with-cache-p prior fixed s g)
         (s260-command-has-an-uncached-token-unless-empty s)
         (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
         (s260-idle-arithmetic-units-p prior fixed)
         (s260-saved-exp-quiet-p prior fixed)
         (s260-tape-words-agree-p prior s)
         (s260-cached-prefix-agrees-p prior s))))

(defthmd s260-a-command-pin-preserves-the-whole-tape-relation
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (s260-command-state-with-cache-p prior fixed s g)
                  (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0))
                  (s260-tape-words-agree-p prior s))
             (s260-tape-words-agree-p next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-command-with-cache-carries-known-word-on-binary-pins
                   (probe (s260-tape-words-agree-p-witness
                            (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                            (mv-nth 0 (acl2::tp-cycle p edge rom s)))))
                 (:instance s260-tape-words-agree-p-necc
                   (model s)
                   (probe (s260-tape-words-agree-p-witness
                            (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                            (mv-nth 0 (acl2::tp-cycle p edge rom s))))))
           :expand ((s260-tape-words-agree-p
                      (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                      (mv-nth 0 (acl2::tp-cycle p edge rom s))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-command-pin-preserves-the-whole-cache-relation
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (s260-command-state-with-cache-p prior fixed s g)
                  (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0))
                  (s260-cached-prefix-agrees-p prior s))
             (s260-cached-prefix-agrees-p next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-any-command-pin-preserves-each-valid-cache-bit-and-the-command-state
                   (addr (car (s260-cached-prefix-agrees-p-witness
                                (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                                (mv-nth 0 (acl2::tp-cycle p edge rom s)))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                 (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                                 (mv-nth 0 (acl2::tp-cycle p edge rom s))))))
                 (:instance s260-a-valid-bit-of-an-agreeing-cache-matches
                   (model s)
                   (addr (car (s260-cached-prefix-agrees-p-witness
                                (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                                (mv-nth 0 (acl2::tp-cycle p edge rom s)))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                 (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                                 (mv-nth 0 (acl2::tp-cycle p edge rom s)))))))
           :expand ((s260-cached-prefix-agrees-p
                      (mv-nth 0 (s260-instrumented-rise prior p (s260-source-configuration)))
                      (mv-nth 0 (acl2::tp-cycle p edge rom s))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-binary-command-pin-preserves-the-fault-free-binding
  (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                (s260-binding-agrees-p (s260-parked-bits) prior)
                (s260-binding-agrees-p *s260-saved-core-fault-zero* prior))
           (s260-binding-agrees-p *s260-saved-core-fault-zero*
                                  (mv-nth 0 (s260-instrumented-rise prior p fixed))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal (car p) 1))
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-fault-is-zero-after-reset-or-a-fault-free-parked-edge
                   (rst (car p)) (rx (cadr p))))
           :in-theory (union-theories '(bitp (:e equal)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-binary-command-clocks-preserve-all-next-step-premises
  (b* ((fixed (s260-source-configuration))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s))
       ((mv record &) (s260-observe-source-edge pre post edge owner)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (s260-cached-command-ready-p prior s g)
                  (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
             (and (s260-cached-command-ready-p next ref (s260-ghost-after-command-pin p prior fixed g))
                  (equal (acl2::tp-v2-matches (cons p rest) (cons record records) edge rom s)
                         (acl2::tp-v2-matches rest records (1+ edge) rom ref)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-command-at-binary-pin-with-cache
                   (fixed (s260-source-configuration)) (ghost owner))
                 (:instance s260-a-command-pin-keeps-the-uncached-token-condition
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-binary-command-pin-preserves-the-fault-free-binding
                   (fixed (s260-source-configuration)))
                 (:instance s260-typed-iterative-unit-stays-idle-on-a-binary-command-edge
                   (fixed (s260-source-configuration)) (engine :root))
                 (:instance s260-typed-iterative-unit-stays-idle-on-a-binary-command-edge
                   (fixed (s260-source-configuration)) (engine :divider))
                 (:instance s260-parked-pin-preserves-the-saved-quiet-exponential-block
                   (fixed (s260-source-configuration)))
                 s260-a-command-pin-preserves-the-whole-tape-relation
                 s260-a-command-pin-preserves-the-whole-cache-relation)
           :in-theory (union-theories '(s260-cached-command-ready-p s260-command-state-with-cache-p
                                        s260-idle-arithmetic-units-p (:e member-equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Reset and successful completion reestablish the parked state.

(defthmd s260-an-empty-tape-agrees-with-any-physical-memory
  (implies (not (acl2::tp-get :tape s))
           (s260-tape-words-agree-p prior s))
  :hints (("Goal" :in-theory (union-theories '(s260-tape-words-agree-p s260-known-tape-word-p
                                              nfix (:e len) (:e <) (:e nfix))
                                            (theory 'minimal-theory)))))

(defthmd s260-an-empty-cache-agrees-with-any-physical-memory
  (implies (not (acl2::tp-get :cached s))
           (s260-cached-prefix-agrees-p prior s))
  :hints (("Goal" :use ((:instance s260-cache-time-is-natural
                          (addr (car (s260-cached-prefix-agrees-p-witness prior s)))))
           :in-theory (union-theories '(s260-cached-prefix-agrees-p s260-cached-key-bit-matches natp
                                        (:e <) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-reset-pin-establishes-all-next-step-premises
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 0 rx) fixed)))
    (implies (bitp rx)
             (s260-cached-command-ready-p next (acl2::tp-reset) nil)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-reset-establishes-the-command-state-with-cache
                   (fixed (s260-source-configuration)))
                 (:instance s260-fault-is-zero-after-reset-or-a-fault-free-parked-edge
                   (fixed (s260-source-configuration)) (rst 0))
                 (:instance s260-saved-unit-after-effective-reset
                   (fixed (s260-source-configuration)) (engine :root))
                 (:instance s260-saved-unit-after-effective-reset
                   (fixed (s260-source-configuration)) (engine :divider))
                 (:instance s260-actual-reset-leaves-the-saved-exponential-block-quiet
                   (fixed (s260-source-configuration)))
                 (:instance s260-zero-unit-is-typed-idle (engine :root))
                 (:instance s260-zero-unit-is-typed-idle (engine :divider))
                 (:instance s260-an-empty-tape-agrees-with-any-physical-memory
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) (s260-source-configuration))))
                   (s (acl2::tp-reset)))
                 (:instance s260-an-empty-cache-agrees-with-any-physical-memory
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) (s260-source-configuration))))
                   (s (acl2::tp-reset))))
           :in-theory (union-theories '(s260-cached-command-ready-p s260-command-has-an-uncached-token-unless-empty
                                        s260-idle-arithmetic-units-p (:e member-equal)
                                        (:e acl2::tp-reset) (:e acl2::tp-get) (:e len) (:e nfix) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-a-cached-commit-leaves-zero-fault-and-one-uncached-token
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv after & &) (s260-instrumented-rise before p fixed))
       ((mv final & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  commit)
             (and (s260-binding-agrees-p *s260-saved-core-fault-zero* after)
                  (s260-command-has-an-uncached-token-unless-empty final))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-each-permitted-running-clock-leaves-the-saved-fault-zero
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx))
                 (:instance s260-reference-running-counts-advance-only-on-commit
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-command-has-an-uncached-token-unless-empty
                                        s260-core-matches-running-model nfix natp
                                        (:type-prescription len) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-commit-restores-all-next-step-premises
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv after & &) (s260-instrumented-rise before p fixed))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (ghost (s260-compute-ghost-after-pins whole launched fixed origin rom running nil)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  commit)
             (s260-cached-command-ready-p after final ghost)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-commit-leaves-zero-fault-and-one-uncached-token
                 stories260k-rtl-a-cached-step-commit-restores-the-command-tape-cache-and-arithmetic-invariants)
           :in-theory (union-theories '(s260-cached-command-ready-p) (theory 'minimal-theory))))
  :rule-classes nil)

; The physical CLEAR wire resets the saved arithmetic units and the core fault.

(defthmd s260-exponential-clear-contact-is-the-core-cancel-wire
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (equal (s260-pin '("core" "exponential" . "clear_i") pre)
           (s260-core-pin "cancel" pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-instrumented-combinational-ports
                   (outputs '(("core" "exponential" . "clear_i")))
                   (inputs '(("core" . "cancel"))) (locals '("c")) (exprs '("c"))))
           :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports)
                                        s260-port-values s260-core-pin s260-pin svexlist-eval svex-eval
                                        svex-env-lookup svex-env-fastlookup svex-kind svex-var->name pairlis$
                                        hons-get hons-assoc-equal (:e hons-equal) (:e svar-fix) (:e equal)
                                        4vec-fix-of-4vec 4vec-p-of-4vec-fix
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-clear-wire-zeros-both-saved-iterative-units
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1) (member-eq engine '(:root :divider)))
             (equal (s260-saved-engine engine next fixed) (s260-zero-unit engine))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cancel-contact-on-a-released-clock-follows-clear
                 (:instance s260-saved-unit-on-source-edge (pins (list 1 rx))))
           :in-theory (union-theories '(s260-cancel-zeroes-the-iterative-registers
                                        (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-clear-wire-zeros-the-saved-core-fault
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1))
             (s260-binding-agrees-p *s260-saved-core-fault-zero* next)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-clear-restores-launch-state s260-released-edge-saves-the-high-phase-core-fault
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-fault-pin-is-the-second-cursor-field
                   (post (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-same-command-contact (pins (list 1 rx)) (path '("core" . "fault"))))
           :in-theory (union-theories '(s260-core-pin s260-same-service-state s260-bit-pins-are-four-state
                                        (:e s260-original-name-p) (:e nth) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-clear-wire-leaves-the-exponential-block-quiet
  (b* ((p (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior p fixed)))
    (implies (and (bitp rx) (equal (s260-pin "clear" pre) 1))
             (s260-saved-exp-quiet-p next fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exponential-clear-contact-is-the-core-cancel-wire (pins (list 1 rx)))
                 (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx)))
                 (:instance s260-running-exp-control-equivalence-by-contact (pins (list 1 rx)))
                 (:instance s260-same-command-contact (pins (list 1 rx)) (path "clear"))
                 (:instance stories260k-rtl-exponential-reset-or-clear-establishes-the-safe-sample
                   (pins (list 1 rx)))
                 (:instance s260-an-idle-exponential-edge-clears-valid-and-response-fault
                   (pins (list 1 rx)))
                 (:instance s260-exp-quiet-sample-through-a-released-low-sample
                   (pins (list 1 rx)) (rx 1)))
           :in-theory (union-theories '(s260-saved-exp-quiet-p s260-exp-quiet-sample-p s260-core-pin
                                        s260-bit-pins-are-four-state (:e 4vec-p) (:e bitp) (:e s260-original-name-p)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; The reference CLEAR is decoded by the running RTL and invalidates the active STEP.

(defthmd s260-a-live-cached-prefix-keeps-alignment-and-the-input-tape
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (consp (acl2::tp-get :plan ref)))
             (and (s260-core-matches-running-model after fixed ref rom)
                  (equal (acl2::tp-get :tape ref) (acl2::tp-get :tape running)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 (:instance s260-compute-segments-join-at-a-live-reference-boundary
                   (a segment) (b nil) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running)))
           :expand ((:free (q f) (s260-compute-segment-p nil q f)))
           :in-theory (union-theories '(s260-matching-running-prefix-p (:e endp) (:e atom) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-prefix-supplies-the-measured-clear-conditions
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (g (s260-compute-ghost-after-pins segment launched fixed origin rom running nil))
       (pre (mv-nth 1 (s260-service-rise after (list 1 next-rx) fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (consp (acl2::tp-get :plan ref)) (bitp next-rx) (s260-reference-cancel-p ref))
             (and (s260-matched-serial-state after fixed ref g)
                  (s260-front-control-permitted (s260-front-input pre))
                  (s14-clear-frame-p (s260-nonrunning-frame ref))
                  (equal (s260-pin "clear" pre) 1))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-live-cached-prefix-keeps-alignment-and-the-input-tape
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 s260-cached-step-counts-match-through-any-reference-running-prefix
                 (:instance s260-reference-cancel-means-the-parser-issued-clear
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-reference-counts-appear-on-the-physical-preclock-pins
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (rx next-rx)
                   (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-same-command-contact
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (pins (list 1 next-rx))
                   (fixed (s260-source-configuration)) (path "length"))
                 (:instance s260-reached-length-is-eight-bits (tape (acl2::tp-get :tape running)))
                 (:instance s260-clear-on-a-live-core-supplies-a-permitted-control-sample
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx next-rx) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-reference-counts-fit-to-run
                                        (:e s260-original-name-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-decoded-clear-restores-the-parked-state-and-observer
  (b* ((p (list 1 rx))
       (fixed (s260-source-configuration))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       (input (s260-front-input (mv-nth 1 (s260-service-rise prior p fixed))))
       ((mv ref events commit) (acl2::tp-cycle p edge rom s))
       (gn (s260-next-command-ghost prior rx fixed g))
       ((mv record owner) (s260-observe-source-edge pre post edge observer)))
    (implies (and (bitp rx) (s260-matched-serial-state prior fixed s g)
                  (s260-front-control-permitted input) (s14-clear-frame-p (s260-nonrunning-frame s))
                  (equal (s260-pin "clear" pre) 1))
             (and (s260-cached-command-ready-p next ref gn)
                  (not commit) (not owner) (equal events (list (list :invalidate edge)))
                  (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) events)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-clear-reestablishes-the-command-invariant
                   (fixed (s260-source-configuration)) (ghost observer))
                 s260-reference-accepts-clear
                 (:instance s260-the-clear-wire-zeros-both-saved-iterative-units
                   (fixed (s260-source-configuration)) (engine :root))
                 (:instance s260-the-clear-wire-zeros-both-saved-iterative-units
                   (fixed (s260-source-configuration)) (engine :divider))
                 (:instance s260-zero-unit-is-typed-idle (engine :root))
                 (:instance s260-zero-unit-is-typed-idle (engine :divider))
                 (:instance s260-the-clear-wire-zeros-the-saved-core-fault (fixed (s260-source-configuration)))
                 (:instance s260-the-clear-wire-leaves-the-exponential-block-quiet (fixed (s260-source-configuration)))
                 (:instance s260-an-empty-tape-agrees-with-any-physical-memory
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
                 (:instance s260-an-empty-cache-agrees-with-any-physical-memory
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
           :in-theory (union-theories '(s260-cached-command-ready-p s260-command-state-with-cache-p s260-command-invariant
                                        s260-command-has-an-uncached-token-unless-empty s260-idle-arithmetic-units-p
                                        (:e member-equal) (:e len) (:e nfix) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-clear-interrupting-any-cached-step-restores-all-next-step-premises
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (g (s260-compute-ghost-after-pins segment launched fixed origin rom running nil))
       (p (list 1 next-rx))
       (edge (+ origin (len segment)))
       ((mv next pre post) (s260-instrumented-rise before p fixed))
       ((mv ref events commit) (acl2::tp-cycle p edge rom model))
       (gn (s260-next-command-ghost before next-rx fixed g))
       ((mv record owner) (s260-observe-source-edge pre post edge observer)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (consp (acl2::tp-get :plan model)) (bitp next-rx) (s260-reference-cancel-p model))
             (and (s260-cached-command-ready-p next ref gn)
                  (not commit) (not owner) (equal events (list (list :invalidate edge)))
                  (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) events)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-prefix-supplies-the-measured-clear-conditions
                 (:instance s260-same-command-contact
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (pins (list 1 next-rx))
                   (fixed (s260-source-configuration)) (path "clear"))
                 (:instance s260-a-decoded-clear-restores-the-parked-state-and-observer
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx next-rx) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration)
                                                   origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '((:e s260-original-name-p)) (theory 'minimal-theory))))
  :rule-classes nil)

; The next accepted STEP establishes the full running relation and the observer owner.

(defthm stories260k-rtl-an-accepted-command-starts-the-next-cached-step-with-all-its-premises
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (edge (1+ (len history)))
       (pin (list 1 rx))
       (through-launch (append history (list pin)))
       ((mv launched pre post) (s260-instrumented-rise prior pin fixed))
       ((mv running & commit) (acl2::tp-cycle pin edge rom before))
       ((mv record next-observer) (s260-observe-source-edge pre post edge observer)))
    (implies (and (acl2::tp-pins-p history) (bitp rx)
                  (s260-cached-command-ready-p prior before g)
                  (equal (nth 1 (s260-nonrunning-actions before)) 1))
             (and (s260-cached-step-origin-p through-launch launched running (1+ edge))
                  (s260-cached-uart-entry-p launched running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (not commit)
                  (equal record '(((:uart-tx . 1)) nil))
                  (equal next-observer (list edge nil))
                  (equal (acl2::tp-v2-matches (cons pin rest) (cons record records) edge rom before)
                         (acl2::tp-v2-matches rest records (1+ edge) rom running)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-an-accepted-step-establishes-the-cached-running-invariants
                 (:instance s260-an-accepted-cached-step-starts-with-the-reference-counts
                   (edge (1+ (len history))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-warm-launch-establishes-the-core-cursor-and-observed-owner
                   (edge (1+ (len history))) (rom (s260-trained-tensors)) (ghost observer)
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-warm-launch-consumes-one-v2-record
                   (edge (1+ (len history))) (rom (s260-trained-tensors)) (ghost observer)
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reference-launches-the-plan-from-the-cached-count
                   (edge (1+ (len history))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
           :in-theory (union-theories '(s260-cached-command-ready-p s260-command-state-with-cache-p
                                        eql (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
