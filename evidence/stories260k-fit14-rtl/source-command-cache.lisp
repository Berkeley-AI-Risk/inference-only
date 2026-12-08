(in-package "SV")

(include-book "source-command-continuation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-reply-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A parked edge can write the tape, but it cannot write the key or value cache.

(defthmd s260-a-parked-sample-disables-each-cache-key-plane
  (b* ((prefix (s260-cache-key-plane addr plane)))
    (implies (and (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-zero-pins-p (s260-parked-work) pre))
             (and (s260-plane-bank-controls-in-range prefix pre)
                  (not (s260-physical-plane-store-at-address prefix idx pre)))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal (car addr) :kc))
           :use (s260-cache-key-plane-and-offset-are-implemented)
           :in-theory (union-theories
               '(s260-plane-bank-controls-in-range s260-expected-cache-plane-inputs s260-physical-plane-store-at-address
                 s260-cache-plane-gate-inputs s260-cache-key-plane s260-plane-path s260-child-paths
                 s260-kv-field s260-kv-memory-unit s260-cache-write-enable-pin s260-cache-read-enable-pin
                 s260-first-observed-port-is-a-pin
                 s260-half-qualified-cache-enable (:e unsigned-byte-p) (:e bitp) (:e consp) (:e equal) (:e member-equal)
                 nth (:e zp) (:e binary-+) binary-append endp atom car-cons cdr-cons)
               (theory 's260-parked-observer-theory)))))

(defthmd s260-a-parked-edge-preserves-the-cache-bit
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-zero-pins-p (s260-parked-work) pre))
             (equal (s260-saved-cache-bit prefix idx next)
                    (s260-saved-cache-bit prefix idx prior))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-key-plane-and-offset-are-implemented
                 (:instance s260-a-parked-sample-disables-each-cache-key-plane
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (idx (s260-cache-key-offset addr)))
                 (:instance s260-saved-cache-bit-advances-by-the-physical-write
                   (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr))))
           :in-theory (theory 'minimal-theory))))

; CLEAR and reset drop the logical cache, regardless of the old RAM contents.
(defund s260-cached-key-bit-matches (addr plane prior s)
  (implies (< (nth 2 addr) (nfix (acl2::tp-get :cached s)))
           (s260-cache-key-bit-agrees addr plane prior s)))

(defthmd s260-cache-time-is-natural
  (implies (s260-cache-address-p addr) (natp (nth 2 addr)))
  :hints (("Goal" :in-theory (enable s260-cache-address-p unsigned-byte-p integer-range-p))))

(defthmd s260-a-released-command-preserves-each-valid-cache-bit
  (b* ((fixed (s260-source-configuration)) (pins (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior pins fixed))
       ((mv ref & &) (acl2::tp-cycle pins edge rom s)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-command-state-with-cache-p prior fixed s g)
                  (eql (nth 1 (s260-nonrunning-actions s)) 0)
                  (s260-cached-key-bit-matches addr plane prior s))
             (s260-cached-key-bit-matches addr plane next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-parked-edge-preserves-the-cache-bit s260-cache-time-is-natural
                 s260-reference-command-maintains-cached-ram-unless-cleared
                 (:instance s260-parked-work-is-silent (fixed (s260-source-configuration)))
                 (:instance s260-sampled-command-with-cache (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-cached-key-bit-matches
                         s260-command-next-cached s260-cache-key-bit-agrees s260-reference-cache-bit
                         natp (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-any-command-pin-preserves-each-valid-cache-bit-and-the-command-state
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-command-state-with-cache-p prior fixed s g)
                  (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0))
                  (s260-cached-key-bit-matches addr plane prior s))
             (and (s260-command-state-with-cache-p next fixed ref (s260-ghost-after-command-pin p prior fixed g))
                  (s260-cached-key-bit-matches addr plane next ref))))
  :hints (("Goal" :cases ((equal (car p) 1)) :do-not '(preprocess)
           :use (s260-cache-time-is-natural s260-binary-pin-is-a-pair
                 (:instance s260-a-released-command-preserves-each-valid-cache-bit (rx (cadr p)))
                 (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s))
                 (:instance s260-command-at-binary-pin-with-cache
                   (fixed (s260-source-configuration)) (ghost nil) (rest nil) (records nil)))
           :in-theory (union-theories '(s260-cached-key-bit-matches natp
                         (:e acl2::tp-get) (:e acl2::tp-reset) (:e nfix) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-finite-command-history-preserves-each-valid-cache-bit
  (b* ((fixed (s260-source-configuration))
       (after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                  (natp edge) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-command-state-with-cache-p prior fixed s g)
                  (s260-cached-key-bit-matches addr plane prior s))
             (s260-cached-key-bit-matches addr plane after ref)))
  :hints (("Goal" :induct (s260-induct-before-step pins prior (s260-source-configuration) edge rom s nil g)
           :in-theory (union-theories '(s260-induct-before-step endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s260-any-command-pin-preserves-each-valid-cache-bit-and-the-command-state (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
                    (s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(nfix natp acl2::car-cdr-elim endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; Connect preservation to the cache established on the observed first commit.

(defthmd s260-each-valid-cache-bit-matches-through-the-first-post-commit-command-prefix
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (s260-cached-key-bit-matches addr plane
               (s260-state-after-pins suffix after fixed)
               (s260-reference-after-pins suffix edge rom ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-restores-the-command-state-with-a-populated-cache
                 s260-the-first-commit-marks-exactly-the-input-tape-as-cached
                 s260-the-first-launch-schedules-the-cache-of-each-input-position
                 s260-first-step-commit-materializes-each-cache-bit-scheduled-at-launch
                 (:instance s260-finite-command-history-preserves-each-valid-cache-bit
                   (pins suffix) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-cached-key-bit-matches s260-exp-state-after-the-appended-pin
                         s260-exp-reference-after-the-appended-pin nfix natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-post-commit-command-prefix-preserves-every-valid-cache-bit
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (p (list 1 rx)) (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle p owner rom before))
       (finish (list 1 finish-rx)) (whole (append segment (list finish)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle finish (+ origin (len segment)) rom model))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (ending (s260-state-after-pins (append history (cons p (append whole suffix)))
                                    (s260-post-reset-state powerup) fixed))
       (final (s260-reference-after-pins suffix edge rom ref)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (< (nth 2 addr) (nfix (acl2::tp-get :cached final))))
             (s260-cache-key-bit-agrees addr plane ending final)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-each-valid-cache-bit-matches-through-the-first-post-commit-command-prefix
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :expand ((:free (q f seg) (s260-state-after-pins (cons (list 1 rx) seg) q f)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                         s260-cached-key-bit-matches endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
