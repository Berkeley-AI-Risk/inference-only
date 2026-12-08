(in-package "SV")

(include-book "source-tape-edges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-scalar-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-copy-slot" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; While STEP is running and DONE is low, neither APPEND nor completion
; can write a tape word. Induction connects the words established by the
; commands before launch to every permitted nonterminal running prefix.

(defconst *s260-busy-tape-write-bindings* '(("busy" . 1) ("done" . 0)))

(defthmd s260-the-tape-write-enable-specializes-to-zero-while-busy-before-done
  (equal (s260-specialize-expressions (list (car *s260-rtl-tape-write-eqs*))
                                      *s260-busy-tape-write-bindings*)
         '(0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e cons) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd s260-the-tape-write-enable-denotes-zero-while-busy-before-done
  (implies (s260-binding-agrees-p *s260-busy-tape-write-bindings* env)
           (equal (svex-eval (car *s260-rtl-tape-write-eqs*) env) 0))
  :hints (("Goal" :use (s260-the-tape-write-enable-specializes-to-zero-while-busy-before-done
                 (:instance s260-specialized-expressions-denote
                   (xs (list (car *s260-rtl-tape-write-eqs*))) (bindings *s260-busy-tape-write-bindings*)))
           :in-theory (union-theories '(svexlist-eval s260-literal-word-evaluates (:e integerp)
                                       (:e consp) (:e car) (:e cdr) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defund s260-sampled-tape-write-env (pre)
  (pairlis$ *s260-rtl-tape-write-inputs* (s260-port-values (s260-tape-inputs :write) pre)))

(defthmd s260-busy-and-done-bind-the-tape-write-inputs
  (implies (and (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 0))
           (s260-binding-agrees-p *s260-busy-tape-write-bindings* (s260-sampled-tape-write-env pre)))
  :hints (("Goal" :in-theory (enable s260-sampled-tape-write-env s260-tape-inputs
                                    s260-port-values s260-binding-agrees-p s260-pin svex-env-lookup))))

(defthmd s260-a-busy-service-with-done-low-disables-tape-writes
  (b* (((mv & pre &) (s260-service-rise prior pins fixed)))
    (implies (and (equal (s260-pin "busy" pre) 1) (equal (s260-pin "done" pre) 0))
             (equal (s260-pin '("tape_ram" . "CEA") pre) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-tape-and-completion-equations-hold-on-the-service-edge
                 (:instance s260-busy-and-done-bind-the-tape-write-inputs
                   (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
                 (:instance s260-the-tape-write-enable-denotes-zero-while-busy-before-done
                   (env (s260-sampled-tape-write-env (mv-nth 1 (s260-service-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-tape-contacts-p s260-tape-group-holds s260-sampled-tape-write-env
                                       s260-port-values s260-pin svexlist-eval
                                       (:e s260-tape-inputs) (:e s260-tape-locals) (:e s260-tape-expressions)
                                       (:e s260-tape-outputs) (:e eq) (:e equal) (:e car) (:e cdr) (:e consp)
                                       car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defthmd s260-done-alias-after-tape-port-evaluation
  (equal (s260-pin "done" (svex-alist-eval (cadr (s260-machine)) env))
         (s260-core-pin "done" (svex-alist-eval (cadr (s260-machine)) env)))
  :hints (("Goal" :in-theory (union-theories '(s260-pin s260-core-pin svex-env-lookup-of-svex-alist-eval
                                             (:e svar) (:e svex-lookup) (:e s260-machine) (:e cons) (:e cdr) (:e car))
                                           (theory 'minimal-theory)))))

(defthmd s260-real-tape-write-busy-and-done-are-the-core-pins
  (b* (((mv & pre &) (s260-service-rise prior pins fixed)))
    (and (equal (s260-pin "busy" pre) (s260-core-pin "busy" pre))
         (equal (s260-pin "done" pre) (s260-core-pin "done" pre))))
  :hints (("Goal" :use (s260-busy-alias-on-the-low-phase
                 (:instance s260-same-command-contact (path "busy"))
                 (:instance s260-same-command-contact (path '("core" . "busy")))
                 (:instance s260-done-alias-after-tape-port-evaluation
                   (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
           :in-theory (union-theories '(s260-core-pin s260-service-rise s260-half-from-driving-env
                                       (:e s260-original-name-p) (:e cons) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-no-tape-write-on-a-matched-nonterminal-running-pin
  (b* ((p (list 1 rx))
       ((mv & pre &) (s260-service-rise prior p fixed))
       ((mv & obs &) (s260-instrumented-rise prior p fixed))
       ((mv & & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (not commit))
             (equal (s260-pin '("tape_ram" . "CEA") obs) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit)
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx)))
                 (:instance s260-a-busy-service-with-done-low-disables-tape-writes (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path '("tape_ram" . "CEA")) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-running-sample-p
                                       (:e s260-original-name-p) (:e equal) (:e cons) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-binary-no-write-edge-preserves-the-saved-tape-word
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-instrumented-rise prior pins fixed)))
    (implies (and (equal (car pins) 1) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (equal (s260-pin '("tape_ram" . "CEA") pre) 0))
             (equal (s260-physical-tape-word probe (s260-saved-tape next fixed))
                    (s260-physical-tape-word probe (s260-saved-tape prior fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read
                 (:instance s260-tape-state-carried-between-rises (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-running-tape-word-remains-known-on-a-nonterminal-clock
  (b* ((fixed (s260-source-configuration))
       (pins (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior pins fixed))
       ((mv & pre &) (s260-service-rise prior pins fixed))
       ((mv ref & commit) (acl2::tp-cycle pins edge rom s)))
    (implies (and (bitp rx) (unsigned-byte-p 11 probe)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (not commit) (s260-known-tape-word-p probe prior s))
             (s260-known-tape-word-p probe next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-no-tape-write-on-a-matched-nonterminal-running-pin
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-binary-no-write-edge-preserves-the-saved-tape-word (pins (list 1 rx)))
                 s260-running-reference-effects-and-storage)
           :in-theory (union-theories '(s260-core-matches-running-model s260-known-tape-word-p
                                       (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-running-tape-word-preserves-at-pair
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-service-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (unsigned-byte-p 11 probe) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (or (not (equal (s260-core-pin "done" pre) 1)) (consp (acl2::tp-get :plan ref)))
                  (s260-known-tape-word-p probe prior s))
             (and (not commit) (s260-core-matches-running-model next fixed ref rom)
                  (s260-known-tape-word-p probe next ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-first-run-done-at-pair (fixed (s260-source-configuration)))
                 (:instance s260-running-tape-word-remains-known-on-a-nonterminal-clock (rx (cadr p)))
                 (:instance s260-serial-engine-transaction-cursor (rx (cadr p))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-same-service-state
                                       (:e equal) (:e bitp) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(local (defthmd s260-empty-prefix-keeps-reference-state
  (implies (not (consp pins))
           (equal (s260-reference-after-pins pins edge rom s) s))
  :hints (("Goal" :in-theory (union-theories '(s260-reference-after-pins endp)
                                            (theory 'minimal-theory))))))

(defthmd s260-tape-agreement-persists-through-nonterminal-computation
  (b* ((fixed (s260-source-configuration))
       (ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (unsigned-byte-p 11 probe)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (s260-known-tape-word-p probe prior s) (consp (acl2::tp-get :plan ref)))
             (s260-known-tape-word-p probe (s260-state-after-pins pins prior fixed) ref)))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior (s260-source-configuration) edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct s260-state-after-pins
                                       s260-reference-after-pins endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-running-tape-word-preserves-at-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins)
                    (s260-compute-segment-p pins prior (s260-source-configuration))
                    (s260-model-without-cancel pins edge rom s)
                    (s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(s260-empty-prefix-keeps-reference-state s260-same-service-state
                                       atom endp (:e equal) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-first-launch-preserves-each-known-tape-word
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (unsigned-byte-p 11 probe))
             (s260-known-tape-word-p probe launched running)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 (:instance s260-nonrunning-facts-at-launch
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reference-launch-tape-and-serial-prefix
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (rom (s260-trained-tensors)) (edge (1+ (len history))))
                 (:instance stories260k-rtl-all-appended-tokens-remain-at-their-physical-addresses-before-first-step
                   (rom (s260-trained-tensors)))
                 (:instance s260-tape-word-after-a-released-command
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil))))
           :expand ((:free (prior fixed) (s260-state-after-pins (cons '(0 1) history) prior fixed)))
           :in-theory (union-theories '(s260-known-tape-word-p s260-post-reset-state s260-command-invariant
                                       unsigned-byte-p integer-range-p natp nfix
                                       eql (:e eql) (:e equal) (:e expt) (:e bitp) (:e cdr) (:e car)
                                       car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-occupied-tape-word-matches-the-model-through-the-nonterminal-first-step
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref))
       (edge (+ 2 (len history)))
       (model (s260-reference-after-pins segment edge rom running))
       (actual (s260-state-after-pins segment launched fixed))
       (tape (acl2::tp-get :tape model)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment edge rom running) (consp (acl2::tp-get :plan model))
                  (unsigned-byte-p 11 probe) (< probe (len tape)))
             (equal (s260-physical-tape-word probe (s260-saved-tape actual fixed)) (nth probe tape))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-launch-preserves-each-known-tape-word
                 (:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-tape-agreement-persists-through-nonterminal-computation
                   (pins segment) (edge (+ 2 (len history))) (rom (s260-trained-tensors))
                   (prior (mv-nth 0 (s260-instrumented-rise
                            (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                            (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                   (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
           :in-theory (union-theories '(s260-known-tape-word-p nfix natp unsigned-byte-p integer-range-p (:e expt))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The reference keeps the same nine-bit command tokens between launch and DONE.

(defthmd s260-nonterminal-reference-tape-holds-at-a-binary-running-pin
  (b* (((mv next pre &) (s260-service-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (or (not (equal (s260-core-pin "done" pre) 1)) (consp (acl2::tp-get :plan ref))))
             (and (not commit) (s260-core-matches-running-model next fixed ref rom)
                  (equal (acl2::tp-get :tape ref) (acl2::tp-get :tape s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair s260-first-run-done-at-pair
                 (:instance s260-running-reference-effects-and-storage (rx (cadr p)))
                 (:instance s260-serial-engine-transaction-cursor (rx (cadr p))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-nonterminal-compute-prefix-keeps-the-reference-tape
  (b* ((ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (consp (acl2::tp-get :plan ref)))
             (equal (acl2::tp-get :tape ref) (acl2::tp-get :tape s))))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct s260-reference-after-pins endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-nonterminal-reference-tape-holds-at-a-binary-running-pin (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-reference-after-pins pins edge rom s)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(endp atom (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-the-reference-tape-through-first-step-contains-nine-bit-tokens
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref))
       (edge (+ 2 (len history)))
       (model (s260-reference-after-pins segment edge rom running)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment edge rom running) (consp (acl2::tp-get :plan model)))
             (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 s260-reset-establishes-command-invariant
                 (:instance s260-reference-launch-tape-and-serial-prefix
                   (edge (1+ (len history))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reference-tape-width-under-command-prefix
                   (pins history) (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset))
                   (g nil) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)))
                 (:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (edge (+ 2 (len history))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise
                            (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                            (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                   (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
           :in-theory (union-theories '(s260-command-invariant eql (:e eql) (:e acl2::unsigned-byte-listp)
                                       (:e acl2::tp-get) (:e acl2::tp-reset))
                                      (theory 'minimal-theory)))))

(defthmd s260-tape-positions-hold-nine-bit-tokens
  (implies (and (acl2::unsigned-byte-listp 9 tape) (natp pos) (< pos (len tape)))
           (unsigned-byte-p 9 (nth pos tape)))
  :hints (("Goal" :induct (nth pos tape) :in-theory (enable nth))))
