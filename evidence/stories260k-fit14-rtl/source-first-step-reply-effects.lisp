(in-package "SV")

(include-book "source-first-step-clear-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-root-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; The reference leaves the last instruction at age zero when it starts a reply.

(defthmd s260-reference-engine-commit-ends-at-age-zero
  (implies (mv-nth 2 (acl2::tp-engine rom s))
           (equal (acl2::tp-get :age (mv-nth 0 (acl2::tp-engine rom s))) 0))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply s260-reference-get-after-set
                 mv-nth (:e equal) (:e binary-+) (:e zp) endp atom car-cons cdr-cons)
               (theory 'minimal-theory)))))

(defthmd s260-a-running-edge-that-starts-a-reply-ends-at-age-zero
  (b* (((mv ref & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) (acl2::tp-get :tx ref))
             (equal (acl2::tp-get :age ref) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-cancel-means-the-parser-issued-clear
                 s260-reference-running-serial-fields
                 s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-commit-ends-at-age-zero (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-a-running-segment-that-ends-with-a-reply-ends-at-age-zero
  (b* ((ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (acl2::tp-get :tx ref))
             (equal (acl2::tp-get :age ref) 0)))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-first-run-done-at-pair (p (car pins)))
                 (:instance s260-binary-pin-is-a-pair (p (car pins)))
                 (:instance s260-aligned-engine-has-a-plan)
                 (:instance s260-a-running-edge-that-starts-a-reply-ends-at-age-zero (rx (cadar pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s) (s260-reference-after-pins pins edge rom s)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state s260-core-matches-running-model
                        endp atom car-cons cdr-cons (:e equal) (:e bitp)) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(s260-core-matches-running-model endp atom) (theory 'minimal-theory)))))

(defthmd s260-typed-idle-arithmetic-has-zero-busy
  (implies (s260-typed-idle-unit engine cold)
           (equal (car cold) 0))
  :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
           :in-theory (union-theories '(s260-typed-idle-unit s14-root-cold s14-div-cold car-cons)
               (theory 'minimal-theory)))))

(defund s260-reply-busy-paths ()
  '("busy" ("core" "divider" . "busy_q") ("core" "root" . "busy_q")))

; Check all observer work enables on the low sample and both engines on the high sample.

(defund s260-reply-idle-source-test ()
  (b* ((ports (cons "sending" (s260-reply-busy-paths)))
       (xs (s260-specialize-expressions (s260-port-rhses ports (s260-instrumented-ports))
                                       '(("clk" . 0) ("rst_n" . 1)))))
    (svex-call 'bitand (list 1 (s260-exact-word-tests xs '(1 0 0 0))))))

(defund s260-reply-quiet-expressions (paths highp)
  (let* ((xs (s260-port-rhses paths (s260-instrumented-ports)))
         (xs (if highp (s260-raised-expressions xs (car (s260-machine))) xs)))
    (s260-specialize-expressions xs '(("clk" . 0) ("rst_n" . 1)))))

(defund s260-reply-quiet-certificate-form (paths highp)
  (svex-rewrite-top
    (s260-when-words-match (s260-reply-idle-source-test)
       (s260-reply-quiet-expressions paths highp) (repeat (len paths) 0))))

(make-event (s260-lrat-equality-event '*s260-reply-quiet-work-lrat*
   (s260-reply-quiet-certificate-form (s260-cancel-pre-paths) nil) -1))

(make-event (s260-lrat-equality-event '*s260-reply-quiet-engines-lrat*
   (s260-reply-quiet-certificate-form (s260-parked-engines) t) -1))

(defthmd s260-reply-quiet-port-certificates
  (and (s260-projected-paths-known-p (s260-cancel-pre-paths) (s260-instrumented-ports))
       (s260-projected-paths-known-p (s260-parked-engines) (s260-instrumented-ports))
       (s260-checked-equality-p (s260-reply-quiet-certificate-form (s260-cancel-pre-paths) nil)
                                -1 *s260-reply-quiet-work-lrat*)
       (s260-checked-equality-p (s260-reply-quiet-certificate-form (s260-parked-engines) t)
                                -1 *s260-reply-quiet-engines-lrat*))
  :hints (("Goal" :in-theory (union-theories '((:e s260-reply-quiet-certificate-form) (:e s260-cancel-pre-paths)
        (:e s260-parked-engines) (:e s260-instrumented-ports) (:e s260-projected-paths-known-p)
        (:e s260-checked-equality-p)) (theory 'minimal-theory)))))

(defthmd s260-reply-quiet-test-is-exactly-the-idle-sample
  (implies (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1)) env)
           (equal (svex-eval (s260-reply-idle-source-test) env)
                  (if (equal (s260-port-values (cons "sending" (s260-reply-busy-paths))
                                 (svex-alist-eval (s260-instrumented-ports) env)) '(1 0 0 0)) 1 0)))
  :hints (("Goal" :do-not '(preprocess)
          :use ((:instance s260-projected-expressions-denote (paths (cons "sending" (s260-reply-busy-paths)))
                   (table (s260-instrumented-ports)))
                (:instance s260-specialized-expressions-denote
                   (xs (s260-port-rhses (cons "sending" (s260-reply-busy-paths)) (s260-instrumented-ports)))
                   (bindings '(("clk" . 0) ("rst_n" . 1)))))
          :in-theory (union-theories '(s260-reply-idle-source-test s260-exact-word-tests-denote
              (:e s260-reply-busy-paths) (:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e cons)
              s260-literal-word-evaluates svex-apply svex-eval-of-svex-call
              svexlist-eval-of-cons svexlist-eval-nil (:e 4vec-bitand) (:e fnsym-fix) (:e 4veclist-fix)
              (:e 4veclist-nth-safe) (:e 4vec-fix) (:e integer-listp) (:e equal) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-zeros-are-integer-list
  (integer-listp (repeat n 0))
  :hints (("Goal" :induct (repeat n 0) :in-theory (enable repeat integer-listp))))

(defthmd s260-zeros-are-all-zero-words
  (s260-all-zero-words-p (repeat n 0))
  :hints (("Goal" :induct (repeat n 0) :in-theory (enable repeat s260-all-zero-words-p))))

(defthmd s260-quiet-ports-from-the-released-reply-sample
  (b* ((lo (s260-driving-env prior 0 1 rx fixed)) (table (s260-instrumented-ports))
       (next (car (s260-machine))) (hi (s260-driving-env (svex-alist-eval next lo) 1 1 rx fixed))
       (pre (svex-alist-eval table lo)) (post (svex-alist-eval table hi)))
    (implies (and (4vec-p rx) (s260-projected-paths-known-p paths table)
                  (equal (s260-port-values (cons "sending" (s260-reply-busy-paths)) pre) '(1 0 0 0))
                  (s260-checked-equality-p (s260-reply-quiet-certificate-form paths highp) -1 proof))
             (equal (s260-port-values paths (if highp post pre)) (repeat (len paths) 0))))
  :hints (("Goal" :cases (highp) :do-not '(preprocess)
           :use ((:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-reply-quiet-test-is-exactly-the-idle-sample (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-certified-port-values (test (s260-reply-idle-source-test))
                   (lhs (s260-reply-quiet-expressions paths highp)) (rhs (repeat (len paths) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zeros-are-integer-list (n (len paths))))
           :in-theory (union-theories '(s260-reply-quiet-certificate-form s260-reply-quiet-expressions
                 s260-projected-expressions-denote s260-specialized-expressions-denote
                 s260-raised-expressions-denote (:e 4vec-p) (:e equal))
                                      (theory 'minimal-theory)))))

; Lift the electrical checks to one complete source record.

(defund s260-reply-engines-idle-p (prior fixed)
  (and (equal (car (s260-saved-engine :root prior fixed)) 0)
       (equal (car (s260-saved-engine :divider prior fixed)) 0)))

(defthmd s260-released-active-reply-with-idle-engines-supplies-the-quiet-sample
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s)
                  (s260-reply-engines-idle-p prior fixed))
             (and (equal (s260-port-values (cons "sending" (s260-reply-busy-paths)) pre) '(1 0 0 0))
                  (equal (s260-port-values '("sending" "busy") pre) '(1 0)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-samples-the-saved-busy-and-sending-bits
                 (:instance s260-live-unit-busy-on-each-side (engine :root))
                 (:instance s260-live-unit-busy-on-each-side (engine :divider))
                 (:instance s260-reference-busy-iff-sending (s (s260-saved-transmitter prior fixed))))
           :in-theory (union-theories '(s260-draining-reply-agrees s260-reply-engines-idle-p
                 s260-port-values s260-pin s260-engine-pin s260-arithmetic-prefix (:e s260-reply-busy-paths)
                 (:e member-equal) (:e binary-append) (:e car) (:e cdr) (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-zero-port-values-show-that-every-pin-is-zero
  (implies (equal (s260-port-values paths sample) (repeat (len paths) 0))
           (s260-zero-pins-p paths sample))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-all-zero-observed-pins (pre sample))
                 (:instance s260-zeros-are-all-zero-words (n (len paths))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-draining-a-reply-disables-all-work-and-leaves-the-engines-idle
  (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (s260-draining-reply-agrees prior fixed s g)
                  (acl2::tp-get :tx s) (s260-reply-engines-idle-p prior fixed))
             (and (s260-zero-pins-p (s260-cancel-pre-paths) pre)
                  (s260-zero-pins-p (s260-parked-engines) post)
                  (equal (s260-pin "clear" pre) 0)
                  (s260-reply-engines-idle-p next fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-active-reply-with-idle-engines-supplies-the-quiet-sample
                 s260-reply-quiet-port-certificates
                 s260-draining-port-values-are-quiet-on-the-service-edge
                 (:instance s260-quiet-ports-from-the-released-reply-sample (paths (s260-cancel-pre-paths))
                   (highp nil) (proof *s260-reply-quiet-work-lrat*))
                 (:instance s260-quiet-ports-from-the-released-reply-sample (paths (s260-parked-engines))
                   (highp t) (proof *s260-reply-quiet-engines-lrat*))
                 (:instance s260-live-unit-busy-on-each-side (engine :root))
                 (:instance s260-live-unit-busy-on-each-side (engine :divider)))
           :in-theory (union-theories '(s260-instrumented-rise s260-bit-pins-are-four-state
               s260-zero-port-values-show-that-every-pin-is-zero s260-reply-engines-idle-p
               s260-engine-pin s260-arithmetic-prefix s260-port-values s260-pin (:e s260-parked-engines)
               (:e member-equal) (:e binary-append) (:e consp) (:e equal) (:e len) (:e repeat) endp atom car-cons cdr-cons mv-nth (:e zp))
                (theory 'minimal-theory)))))

(defthmd s260-quiet-reply-clock-has-no-observed-effects
  (b* (((mv record &) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (s260-zero-pins-p (s260-cancel-pre-paths) pre)
                  (s260-zero-pins-p (s260-parked-engines) post)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0))
             (equal record (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) nil))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-observe-source-edge s260-disabled-memory-ports-have-no-rows s260-disabled-tape-and-rom-have-no-rows
                 s260-stopped-engines-have-no-issue s260-reorder-empty (:e s260-effect-rows)
                 (:e s260-issue-events) s260-effect-rows s260-issue-events (:e len) (:e unary--) (:e booleanp)
                 mv-nth (:e zp) (:e binary-+) (:e take) binary-append) (theory 's260-no-work-theory)))))

(defthmd s260-released-reply-edge-agrees-on-the-entire-record
  (b* ((p (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge owner))))
    (implies (and (bitp rx) (s260-draining-reply-agrees prior fixed s g)
                  (acl2::tp-get :tx s) (s260-reply-engines-idle-p prior fixed))
             (and (s260-draining-reply-agrees next fixed ref (s260-advance-draining-reply-ghost g))
                  (s260-reply-engines-idle-p next fixed)
                  (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) nil)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-released-physical-reply-clock-matches-the-reference-pin-and-transmitter
                 s260-draining-a-reply-disables-all-work-and-leaves-the-engines-idle
                 s260-parked-released-reset-pin
                 (:instance s260-quiet-reply-clock-has-no-observed-effects
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) (ghost owner)))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))

; Induct over the reply clocks and establish the invariant at the first commit.

(defthmd s260-entire-reply-record-is-correct-on-a-released-pin
  (b* (((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref effects commit) (acl2::tp-cycle p edge rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge owner))))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s)
                  (s260-reply-engines-idle-p prior fixed))
             (and (s260-draining-reply-agrees next fixed ref (s260-advance-draining-reply-ghost g))
                  (s260-reply-engines-idle-p next fixed)
                  (not effects) (not commit)
                  (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) nil)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair s260-reference-tx-advances-while-its-reply-is-pending
                 (:instance s260-released-reply-edge-agrees-on-the-entire-record (rx (cadr p))))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-while-a-reply-is-pending-the-entire-released-trace-satisfies-v2
  (b* ((after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s))
       (records (s260-observed-trace pins prior fixed edge owner)))
    (implies (and (natp edge) (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                  (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                  (s260-draining-reply-agrees prior fixed s g) (s260-reply-engines-idle-p prior fixed))
             (and (acl2::tp-v2-matches pins records edge rom s)
                  (s260-reply-engines-idle-p after fixed)
                  (s260-draining-reply-agrees after fixed ref (s260-draining-ghost-after-clocks (len pins) g)))))
  :hints (("Goal" :induct (s260-pending-reply-drain-induct pins prior fixed edge rom s g owner)
           :in-theory (union-theories '(s260-pending-reply-drain-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-entire-reply-record-is-correct-on-a-released-pin (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                    (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                    (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-observed-trace pins prior fixed edge owner)
                    (:free (r rs) (acl2::tp-v2-matches pins (cons r rs) edge rom s))
                    (len pins) (:free (n gg) (s260-draining-ghost-after-clocks (+ 1 n) gg)))
           :in-theory (union-theories '(endp atom car-cons cdr-cons cons-equal len natp nfix zp
                                       (:type-prescription len) (:e equal) (:e <) (:e unary--)
                                       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
                                       unicity-of-0 fix (:e bitp) (:e binary-+) (:e consp) (:e true-listp)
                                       (:e acl2::tp-v2-effects-okp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-observed-trace pins prior fixed edge owner) (acl2::tp-v2-matches pins nil edge rom s)
                    (len pins) (s260-draining-ghost-after-clocks 0 g))
           :in-theory (union-theories '(endp atom (:e zp)) (theory 'minimal-theory)))))

(defthmd s260-iterative-engines-are-idle-at-the-start-of-the-first-step-reply
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running)
                  (acl2::tp-get :tx ref))
             (s260-reply-engines-idle-p after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-first-run-matches-without-assumed-retirements
                 s260-all-matching-first-run-boundaries-have-idle-units
                 (:instance s260-a-running-segment-that-ends-with-a-reply-ends-at-age-zero
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-typed-idle-arithmetic-has-zero-busy (engine :root)
                   (cold (s260-saved-engine :root (s260-state-after-pins segment launched (s260-source-configuration))
                                            (s260-source-configuration))))
                 (:instance s260-typed-idle-arithmetic-has-zero-busy (engine :divider)
                   (cold (s260-saved-engine :divider (s260-state-after-pins segment launched (s260-source-configuration))
                                            (s260-source-configuration)))))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                        s260-idle-arithmetic-units-p s260-reply-engines-idle-p) (theory 'minimal-theory)))))

(defthmd s260-first-step-completion-reply-matches-the-full-v2-rule
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (records (s260-observed-trace reply after fixed edge owner)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p segment origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705))
             (acl2::tp-v2-matches reply records edge rom ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins segment))
                 s260-uninterrupted-first-step-completion-establishes-the-reply-draining-invariant
                 s260-iterative-engines-are-idle-at-the-start-of-the-first-step-reply
                 (:instance s260-the-reference-counts-all-and-only-reply-clocks
                   (pins reply) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-while-a-reply-is-pending-the-entire-released-trace-satisfies-v2
                   (pins reply) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration) origin
                         (s260-trained-tensors) running nil)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(natp (:type-prescription len) (:e equal)) (theory 'minimal-theory)))))

; Index the reply records within the complete observation starting at reset.

(defthm stories260k-rtl-every-released-record-of-the-first-step-completion-reply-satisfies-v2
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (p (list 1 rx)) (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle p owner rom before))
       (ref (s260-reference-after-pins compute origin rom running))
       (edge (+ origin (len compute)))
       (prefix (append history (cons p compute)))
       (records (s260-observed-from-reset (append prefix reply) powerup)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (s260-reference-running-input-p compute origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705))
             (acl2::tp-v2-matches reply (nthcdr edge records) edge rom ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-records-after-any-prefix-of-the-physical-history
                   (prefix (append history (cons (list 1 rx) compute))) (suffix reply))
                 (:instance s260-first-step-completion-reply-matches-the-full-v2-rule
                   (segment compute)
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))
                   (owner (s260-observer-after-pins (append history (cons (list 1 rx) compute))
                             (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (q f) (s260-state-after-pins (cons (list 1 rx) compute) q f))
                    (len (cons (list 1 rx) compute)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                          acl2::len-of-append associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                          (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory))))
  :rule-classes nil)
