(in-package "SV")

(include-book "source-cached-step-cache-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-next-step-ready" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The accepted launch starts with empty scratch-definition marks.

(defthmd s260-an-accepted-cached-launch-establishes-cold-scratch-and-tape-extent
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx)
                  (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (s260-cold-service-cursor model nil)
                  (s260-last-position-agrees-with-tape next fixed model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-launches-the-plan-from-the-cached-count
                 s260-reference-launch-tape-and-serial-prefix
                 s260-warm-step-loads-the-complete-reference-cursor
                 s260-accepted-nonrunning-step-has-a-tape-of-at-most-128
                 (:instance s260-cold-suffix-on-service-launch
                   (start (nfix (acl2::tp-get :cached s)))
                   (count (- (len (acl2::tp-get :tape s)) (nfix (acl2::tp-get :cached s))))))
           :in-theory (union-theories '(s260-cold-service-cursor s260-reference-coordinate
                         s260-last-position-agrees-with-tape s260-command-state-with-cache-p
                         s260-command-has-an-uncached-token-unless-empty natp posp nfix
                         (:type-prescription len) (:type-prescription nfix)
                         s260-run-nth-cons car-cons cdr-cons cons-equal
                         (:e equal) (:e zp) (:e binary-+) (:e binary--)
                         acl2::fold-consts-in-+ associativity-of-+ commutativity-of-+
                         unicity-of-0 fix)
                                      (theory 'minimal-theory)))))

; The physical cache holds a selected read through the idle clock.

(defthmd s260-a-cache-fetch-from-agreed-storage-has-no-issue-plane-mismatch
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       (plane (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx)))
    (implies (and (bitp fetch-rx) (bitp wait-rx)
                  (s260-cache-address-p addr) (s260-cache-fetch-and-wait-p addr fetch wait)
                  (implies plane (s260-cache-key-bit-agrees addr plane prior model)))
             (not plane)))
  :hints (("Goal" :use
             (s260-cache-issue-witness-is-an-index-with-a-reference-bit-mismatch
              (:instance stories260k-rtl-the-reached-cache-bit-survives-the-idle-clock-after-fetch
                (plane (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx))))
           :in-theory (union-theories '(s260-cache-issue-sample s260-cache-fetch-and-wait-p
                         s260-use-plane-zero-for-shared-cache-controls iff car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-a-cache-fetch-with-no-bit-mismatch-supplies-the-reference-word
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
    (implies (and (s260-cache-address-p addr) (bitp fetch-rx) (bitp wait-rx)
                  (s260-cache-fetch-and-wait-p addr fetch wait)
                  (not (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx)))
             (equal (s260-core-pin (s260-kv-word-output (car addr))
                      (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx))
                    (s260-cache-model-word addr model))))
  :hints (("Goal" :use
            (s260-in-range-cache-address-fits-the-physical-address-pins
             (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
              (a (s14-flat-address addr)) (b (s14-flat-address addr)))
             (:instance s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
              (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
              (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (pre (s260-cache-issue-sample prior
                                           fetch-rx wait-rx issue-rx))
              (word (s260-cache-model-word addr model)))
             (:instance stories260k-rtl-the-cache-fetch-half-survives-the-idle-clock
              (prior prior))
             (:instance s260-binary-cache-plane-vector-determines-the-measured-operand
              (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (word (s260-cache-model-word addr model))
              (fixed (s260-source-configuration)) (pins (list 1 issue-rx))
              (prior (mv-nth 0 (s260-instrumented-rise
                               (mv-nth 0 (s260-instrumented-rise
                                          prior
                                          (list 1 fetch-rx) (s260-source-configuration)))
                               (list 1 wait-rx) (s260-source-configuration))))))
           :in-theory (union-theories
             '(s260-cache-address-p s260-cache-issue-plane-witness s260-cache-issue-sample
               s260-cache-fetch-and-wait-p s260-cache-model-word acl2::unsigned-byte-p-loghead
               iff (:e natp) (:e nfix) (:e binary-+) car-cons cdr-cons)
             (theory 'minimal-theory)))))

; Match all valid cache bits, and take one physical cache word to issue.

(defun-sk s260-cached-prefix-agrees-p (prior model)
  (forall probe
    (implies (and (s260-cache-address-p (car probe))
                  (natp (cdr probe)) (< (cdr probe) 16))
             (s260-cached-key-bit-matches (car probe) (cdr probe) prior model))))

(defthmd s260-a-valid-bit-of-an-agreeing-cache-matches
  (implies (and (s260-cached-prefix-agrees-p prior model) (s260-cache-address-p addr)
                (natp plane) (< plane 16))
           (s260-cached-key-bit-matches addr plane prior model))
  :hints (("Goal" :use ((:instance s260-cached-prefix-agrees-p-necc (probe (cons addr plane))))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-matched-cached-plan-has-the-correct-word-at-the-cache-output
  (b* ((fixed (s260-source-configuration))
       (prior (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom s))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q)))
       (start (nfix (acl2::tp-get :cached s)))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
    (implies (and (s260-matching-running-prefix-p pins initial fixed edge rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                  (or (equal pc 43) (equal pc 51))
                  (s260-cache-address-p key) (s260-cached-prefix-agrees-p initial s)
                  (bitp fetch-rx) (bitp wait-rx)
                  (s260-cache-fetch-and-wait-p key fetch wait))
             (equal (s260-core-pin (s260-kv-word-output (car key))
                      (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx))
                    (s260-cache-model-word key model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cache-fetch-with-no-bit-mismatch-supplies-the-reference-word
                   (prior (s260-state-after-pins pins initial (s260-source-configuration)))
                   (model (s260-reference-after-pins pins edge rom s))
                   (addr (s260-attention-cache-key
                     (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration))))))
                 (:instance s260-a-cache-fetch-from-agreed-storage-has-no-issue-plane-mismatch
                   (prior (s260-state-after-pins pins initial (s260-source-configuration)))
                   (model (s260-reference-after-pins pins edge rom s))
                   (addr (s260-attention-cache-key
                     (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration))))))
                 (:instance s260-cache-issue-witness-is-an-index-with-a-reference-bit-mismatch
                   (prior (s260-state-after-pins pins initial (s260-source-configuration)))
                   (model (s260-reference-after-pins pins edge rom s))
                   (addr (s260-attention-cache-key
                     (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                     (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration))))))
                 (:instance s260-matched-cached-plan-has-the-correct-bit-for-every-attention-cache-fetch
                   (plane (s260-cache-issue-plane-witness
                     (s260-attention-cache-key
                       (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                       (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                       (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                       (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                       (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration))))
                     (s260-state-after-pins pins initial (s260-source-configuration))
                     (s260-reference-after-pins pins edge rom s) fetch-rx wait-rx issue-rx))))
           :in-theory (union-theories '(s260-a-valid-bit-of-an-agreeing-cache-matches)
                                      (theory 'minimal-theory)))))

; Sign-extend the cache word on the selected arithmetic argument bus.

(defthm stories260k-rtl-a-cached-step-issues-the-signed-reference-attention-cache-word
  (b* ((fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (arg (nth 2 (cadr (acl2::m5d-inflight rom model))))
       (value (cadr arg))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issued (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model)))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                  (s260-cached-prefix-agrees-p initial s)
                  (or (equal pc 43) (equal pc 51))
                  (equal (acl2::tp-get :age model) 0)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (signed-byte-p 16 value))
             (and (equal (s260-core-pin "age" issued) 2)
                  (equal (nth 2 (s260-port-values (s260-operand-outputs) issued)) (loghead 64 value)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-reached-attention-product-reads-an-in-range-key-in-its-cache-bank
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx fetch-rx)
                   (s (s260-reference-after-pins prefix origin rom s)))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin rom s)) (edge (+ origin (len prefix))))
                 (:instance s260-fetch-and-issue-share-the-instruction-and-index
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin rom s)) (edge (+ origin (len prefix))))
                 (:instance s260-a-reached-cache-fetch-and-wait-follow-the-reference
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin rom s))
                   (addr (car (nth 2 (cadr (acl2::m5d-inflight rom
                                         (s260-reference-after-pins prefix origin rom s)))))))
                 (:instance s260-matched-cached-plan-has-the-correct-word-at-the-cache-output
                   (pins prefix) (edge origin))
                 (:instance stories260k-rtl-the-two-attention-products-sign-extend-their-cache-word-onto-argument-two
                   (prior (mv-nth 0 (s260-service-rise
                                    (mv-nth 0 (s260-service-rise
                                              (s260-state-after-pins prefix initial (s260-source-configuration))
                                              (list 1 fetch-rx) (s260-source-configuration)))
                                    (list 1 wait-rx) (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (rx issue-rx))
                 (:instance s260-read-register-bits-encode-the-signed-argument
                   (width 16) (value (cadr (nth 2 (cadr (acl2::m5d-inflight rom
                                                      (s260-reference-after-pins prefix origin rom s))))))))
           :in-theory (union-theories '(s260-cache-issue-sample s260-cache-model-word
                         s260-same-service-state acl2::logext-identity (:e posp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Preserve the cache and arithmetic preconditions at a later launch.

(defthmd s260-an-accepted-cached-step-starts-the-exact-plan
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s))
       (start (nfix (acl2::tp-get :cached model)))
       (n (len (acl2::tp-get :tape model)))
       (count (- n start)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (posp count)
                  (equal (acl2::tp-get :plan model) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index model)) 0)
                  (equal (nth 9 (s260-saved-cursor next fixed)) (1- (+ start count))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-launches-the-plan-from-the-cached-count
                 s260-reference-launch-preserves-the-cache-count-and-ram
                 s260-reference-launch-tape-and-serial-prefix
                 s260-warm-step-loads-the-complete-reference-cursor
                 s260-accepted-nonrunning-step-has-a-tape-of-at-most-128)
           :in-theory (union-theories '(s260-reference-coordinate s260-command-state-with-cache-p
                         s260-command-has-an-uncached-token-unless-empty s260-run-nth-cons
                         natp posp nfix (:type-prescription len) (:type-prescription nfix)
                         car-cons cdr-cons cons-equal (:e equal) (:e zp) (:e binary-+) (:e binary--)
                         acl2::fold-consts-in-+ associativity-of-+ commutativity-of-+ unicity-of-0 fix)
                                      (theory 'minimal-theory)))))

(defthmd s260-launch-transfers-the-entire-cached-prefix
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1)
                  (s260-cached-prefix-agrees-p prior s))
             (s260-cached-prefix-agrees-p next model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-valid-bit-of-an-agreeing-cache-matches
                   (model s)
                   (addr (car (s260-cached-prefix-agrees-p-witness
                               (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                               (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                                (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))))
                 (:instance s260-an-accepted-warm-step-preserves-its-initial-cache-bit-agreement
                   (addr (car (s260-cached-prefix-agrees-p-witness
                               (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                               (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                                (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))))
           :expand ((s260-cached-prefix-agrees-p
                       (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                       (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-reached-attention-cache-argument-fits-after-any-pin-history
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (or (equal pc 43) (equal pc 51)))
             (signed-byte-p 16 (cadr (nth 2 (cadr (acl2::m5d-inflight rom model)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (edge 1) (pins history)
                   (q (s260-saved-cursor
                         (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                         (s260-source-configuration))))
                 (:instance s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                   (q (s260-saved-cursor
                         (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                         (s260-source-configuration)))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         member-equal (:e member-equal) (:e equal) (:e binary-+)
                         commutativity-of-+)
                                      (theory 'minimal-theory)))))

; Scalar registers and scratch RAM get their operands from this STEP.

(defthmd s260-a-matched-cold-safe-prefix-supplies-the-latest-stored-operand
  (b* ((prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (p (list 1 rx))
       (pre (mv-nth 1 (s260-service-rise prior p fixed)))
       (post (mv-nth 2 (s260-instrumented-rise prior p fixed)))
       (addr (car pair)) (bank (car addr)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (bitp rx) (s260-compute-edge-permitted-p pre)
                  (equal (acl2::tp-get :age model) 0)
                  (member-equal pair (cadr (acl2::m5d-inflight rom model)))
                  (s260-stored-operand-bank-p bank)
                  (implies (s260-scalar-key-p bank) (equal addr (list bank))))
             (equal (s260-stored-operand-pin bank post)
                    (loghead (s260-stored-operand-width bank) (cadr pair)))))
  :hints (("Goal" :do-not '(preprocess) :cases ((s260-scalar-key-p (caar pair)))
           :use ((:instance s260-scalar-fetch-since-a-cold-safe-launch
                   (pins prefix) (prior initial) (edge origin) (fetch-rx rx) (bank (caar pair)))
                 (:instance s260-the-last-store-to-a-read-register-matches-after-a-correct-retirement-prefix
                   (pins prefix) (prior initial) (edge origin) (addr (car pair)))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin rom s)))
                 (:instance s260-cold-inputs-preclude-an-unwritten-source-word
                   (pins prefix) (prior initial) (edge origin) (addr (car pair)))
                 (:instance s260-reference-pair-fields-for-ordinary-read
                   (s (s260-reference-after-pins prefix origin rom s)))
                 (:instance s260-read-value-at-measured-pin-compared-with-transaction
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin rom s)))
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (bank (caar pair))
                   (snapshot (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins prefix initial fixed)
                                                              (list 1 rx) fixed))))
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (bank (caar pair))
                   (snapshot (mv-nth 2 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                        (list 1 rx) fixed))))
                 (:instance s260-stored-operand-register-carries-between-samples
                   (bank (caar pair)) (prior (s260-state-after-pins prefix initial fixed)) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-most-recent-operand-store s260-matching-running-prefix-p
                         eq eql car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-cached-step-issues-scalar-and-scratch-operands-from-their-correct-stores
  (b* ((prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (bank (car (s260-source-operand-template pc index)))
       (width (s260-stored-operand-width bank))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-stored-argument-position-p pc index)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (and (equal (s260-core-pin "age" issue) 2)
                  (equal (nth index (s260-port-values (s260-operand-outputs) issue))
                         (loghead 64 (logext width (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-named-or-scratch-argument-of-the-current-instruction-identifies-the-reference-pair
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin rom s)))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin rom s)) (edge (+ origin (len prefix))))
                 (:instance s260-a-matched-cold-safe-prefix-supplies-the-latest-stored-operand
                   (rx fetch-rx) (pair (nth index (cadr (acl2::m5d-inflight rom
                                      (s260-reference-after-pins prefix origin rom s))))))
                 (:instance s260-fetched-stored-operand-drives-the-arithmetic-bus-at-its-instruction-position
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin rom s)) (edge (+ origin (len prefix)))
                   (value (cadr (nth index (cadr (acl2::m5d-inflight rom
                                               (s260-reference-after-pins prefix origin rom s))))))))
           :in-theory (union-theories '(s260-stored-position-selects-a-register) (theory 'minimal-theory))))
  :rule-classes nil)

; Establish the full entry conditions for the next STEP from the pins.

(defthmd s260-command-history-preserves-the-entire-cached-prefix
  (b* ((fixed (s260-source-configuration))
       (next (s260-state-after-pins pins prior fixed))
       (model (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                  (natp edge) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-cached-prefix-agrees-p prior s))
             (s260-cached-prefix-agrees-p next model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-valid-bit-of-an-agreeing-cache-matches
                   (model s)
                   (addr (car (s260-cached-prefix-agrees-p-witness
                               (s260-state-after-pins pins prior (s260-source-configuration))
                               (s260-reference-after-pins pins edge rom s))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                (s260-state-after-pins pins prior (s260-source-configuration))
                                (s260-reference-after-pins pins edge rom s)))))
                 (:instance s260-finite-command-history-preserves-each-valid-cache-bit
                   (addr (car (s260-cached-prefix-agrees-p-witness
                               (s260-state-after-pins pins prior (s260-source-configuration))
                               (s260-reference-after-pins pins edge rom s))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                (s260-state-after-pins pins prior (s260-source-configuration))
                                (s260-reference-after-pins pins edge rom s))))))
           :expand ((s260-cached-prefix-agrees-p
                      (s260-state-after-pins pins prior (s260-source-configuration))
                      (s260-reference-after-pins pins edge rom s)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-an-empty-reference-cache-imposes-no-source-memory-initialization
  (implies (equal (nfix (acl2::tp-get :cached model)) 0)
           (s260-cached-prefix-agrees-p prior model))
  :hints (("Goal" :use ((:instance s260-cache-time-is-natural
                          (addr (car (s260-cached-prefix-agrees-p-witness prior model)))))
           :in-theory (union-theories '(s260-cached-prefix-agrees-p s260-cached-key-bit-matches natp)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-next-accepted-step-establishes-the-cached-operand-invariants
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
       ((mv next-model & &) (acl2::tp-cycle launch-pin launch-edge rom model-next))
       (start (nfix (acl2::tp-get :cached next-model)))
       (count (- (len (acl2::tp-get :tape next-model)) start)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (and (s260-ready-slot-entry next fixed rom next-model)
                  (s260-cold-service-cursor next-model nil)
                  (s260-last-position-agrees-with-tape next fixed next-model)
                  (s260-cached-prefix-agrees-p next next-model)
                  (posp count)
                  (equal (acl2::tp-get :plan next-model) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index next-model)) 0)
                  (equal (nth 9 (s260-saved-cursor next fixed)) (1- (+ start count))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 s260-next-step-obtains-a-ready-slot-after-the-first-command-suffix
                 (:instance s260-an-accepted-cached-launch-establishes-cold-scratch-and-tape-extent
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
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
                 (:instance s260-an-accepted-cached-step-starts-the-exact-plan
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
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
                 (:instance stories260k-rtl-every-valid-cache-bit-matches-at-the-next-accepted-launch
                   (addr (car (s260-cached-prefix-agrees-p-witness
                               (mv-nth 0 (s260-instrumented-rise
                                 (s260-state-after-pins suffix
                                   (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                                   (s260-source-configuration))
                                 (list 1 next-rx) (s260-source-configuration)))
                               (mv-nth 0 (acl2::tp-cycle (list 1 next-rx)
                                 (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix))
                                 (s260-trained-tensors)
                                 (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                                   (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                         origin (s260-trained-tensors) running)))))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                (mv-nth 0 (s260-instrumented-rise
                                  (s260-state-after-pins suffix
                                    (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                                    (s260-source-configuration))
                                  (list 1 next-rx) (s260-source-configuration)))
                                (mv-nth 0 (acl2::tp-cycle (list 1 next-rx)
                                  (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix))
                                  (s260-trained-tensors)
                                  (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                                    (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                          origin (s260-trained-tensors) running)))))))))
           :expand ((s260-cached-prefix-agrees-p
                      (mv-nth 0 (s260-instrumented-rise
                        (s260-state-after-pins suffix
                          (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                          (s260-source-configuration))
                        (list 1 next-rx) (s260-source-configuration)))
                      (mv-nth 0 (acl2::tp-cycle (list 1 next-rx)
                        (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)) (s260-trained-tensors)
                        (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                          (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

; The argument width follows from the trained reference at the reached site.

(defthm stories260k-rtl-a-cached-step-from-the-pins-issues-the-reference-attention-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (launch-edge (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) launch-edge rom ref))
       (origin (1+ launch-edge))
       (prior (s260-state-after-pins prefix launched fixed))
       (model (s260-reference-after-pins prefix origin rom running))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (bitp rx) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-command-state-with-cache-p before fixed ref g)
                  (s260-command-has-an-uncached-token-unless-empty ref)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* before)
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1)
                  (s260-cached-prefix-agrees-p before ref)
                  (s260-matching-running-prefix-p prefix launched fixed origin rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 43) (equal pc 51))
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (and (equal (s260-core-pin "age" issue) 2)
                  (equal (nth 2 (s260-port-values (s260-operand-outputs) issue))
                         (loghead 64 (cadr (nth 2 (cadr (acl2::m5d-inflight rom model)))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-warm-launch-aligns-the-physical-controller-and-reference-plan
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history)))
                   (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)))
                 (:instance s260-an-accepted-cached-launch-establishes-cold-scratch-and-tape-extent
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history)))
                   (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)))
                 (:instance s260-an-accepted-cached-step-starts-the-exact-plan
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history)))
                   (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)))
                 (:instance s260-launch-transfers-the-entire-cached-prefix
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history)))
                   (rom (s260-trained-tensors)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (edge (1+ (1+ (len history))))
                   (pins prefix)
                   (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)))
                 (:instance s260-reached-attention-cache-argument-fits-after-any-pin-history
                   (history (append history (cons (list 1 rx) prefix))))
                 (:instance s260-state-after-two-pin-segments
                   (a history)
                   (b (cons (list 1 rx) prefix))
                   (prior (s260-post-reset-state powerup))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-a-cached-step-issues-the-signed-reference-attention-cache-word
                   (prefix prefix)
                   (initial (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (rom (s260-trained-tensors))
                   (origin (1+ (1+ (len history))))
                   (count (- (len (acl2::tp-get :tape (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (nfix (acl2::tp-get :cached (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))))
           :expand ((s260-state-after-pins (cons (list 1 rx) prefix) (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (s260-source-configuration)))
           :in-theory (union-theories '(s260-reference-after-the-launch-and-running-segment
                         s260-matching-running-prefix-p s260-ordinary-state-successor
                         natp posp (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
