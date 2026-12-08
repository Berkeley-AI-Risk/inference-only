(in-package "SV")

(include-book "source-first-step-commit-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Every scheduled cache key has been written by the commit.

(defthmd s260-the-first-launch-schedules-the-cache-of-each-input-position
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (count (len (acl2::tp-get :tape before))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-cache-address-p addr) (< (nth 2 addr) count))
             (s260-cache-key-in-remaining-plan-p addr running)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
                   (rom (s260-trained-tensors)))
                 (:instance s260-a-plan-at-index-zero-has-every-key-scheduled-in-the-plan (s running))
                 s260-cache-logical-key-is-a-four-tuple
                 (:instance s260-the-first-reference-plan-schedules-every-cache-key-in-the-tape
                    (bank (car addr)) (ell (nth 1 addr)) (time (nth 2 addr)) (coord (nth 3 addr))
                    (count (len (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-reference-coordinate
                  s260-cache-address-p unsigned-byte-p integer-range-p natp (:type-prescription len)
                  (:e expt) (:e equal) (:e integerp) (:e <) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reference-commit-leaves-no-pending-cache-stores
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit)
             (not (s260-cache-key-in-remaining-plan-p addr next))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-keeps-the-owner-and-empties-the-plan-at-commit
                   (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-cache-key-in-remaining-plan-p) (theory 'minimal-theory)))))

(defthmd s260-first-step-commit-materializes-each-cache-bit-scheduled-at-launch
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p))) (edge (+ origin (len segment)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running) commit
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-cache-key-in-remaining-plan-p addr running))
             (s260-cache-key-bit-agrees addr plane after final)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-first-run-origin-is-a-ready-slot-entry
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-first-run-matches-without-assumed-retirements (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-matching-source-compute-prefix-supplies-the-reference-running-conditions
                   (pins (append segment (list (list 1 finish-rx)))) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-reference-commit-leaves-no-pending-cache-stores
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-scheduled-cache-key-is-written-when-its-store-leaves-the-plan
                   (pins (append segment (list (list 1 finish-rx)))) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance stories260k-rtl-correct-retirements-preserve-cache-bits-and-establish-agreement-at-every-written-key
                   (pins (append segment (list (list 1 finish-rx)))) (prior launched)
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
               s260-core-matches-running-model s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

; The cached count names the input positions, excluding the new token.

(defthmd s260-first-launch-preserves-the-reference-input-tape
  (b* ((before (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
    (implies (s260-first-run-origin-p history rx powerup launched running origin)
             (equal (acl2::tp-get :tape running) (acl2::tp-get :tape before))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 (:instance s260-reference-launch-tape-and-serial-prefix
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (rom (s260-trained-tensors)) (edge (1+ (len history)))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-command-invariant eql)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-first-commit-marks-exactly-the-input-tape-as-cached
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p))) (edge (+ origin (len segment)))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins whole launched fixed))
       (n (len (acl2::tp-get :tape before))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running) commit)
             (and (equal (acl2::tp-get :cached final) n)
                  (equal (s260-saved-table after fixed) (list (1+ n) n)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-first-launch-preserves-the-reference-input-tape
                 (:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-reference-running-counts-advance-only-on-commit
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-first-step-counts-match-without-assumed-computation
                   (segment (append segment (list (list 1 finish-rx))))))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                  s260-core-matches-running-model s260-physical-counts-match-reference
                  s260-exp-reference-after-the-appended-pin nfix natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

; State the cache relation on the actual execution starting at reset.

(defthm stories260k-rtl-the-first-step-commits-every-key-and-value-cache-bit-for-the-cached-prefix
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (edge (+ origin (len segment)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins pins launched fixed))
       (n (len (acl2::tp-get :tape before))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running) commit)
             (and (equal (acl2::tp-get :cached final) n)
                  (equal (s260-saved-table after fixed) (list (1+ n) n))
                  (implies (and (s260-cache-address-p addr) (< (nth 2 addr) n) (natp plane) (< plane 16))
                           (s260-cache-key-bit-agrees addr plane after final)))))
  :hints (("Goal" :do-not '(preprocess eliminate-destructors generalize fertilize) :do-not-induct t
           :use ((:instance s260-the-first-launch-schedules-the-cache-of-each-input-position
                    (launched (mv-nth 0 (s260-instrumented-rise
                                  (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                  (list 1 rx) (s260-source-configuration))))
                    (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                   (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                    (origin (1+ (1+ (len history)))))
                 (:instance s260-first-step-commit-materializes-each-cache-bit-scheduled-at-launch
                    (launched (mv-nth 0 (s260-instrumented-rise
                                  (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                  (list 1 rx) (s260-source-configuration))))
                    (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                   (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                    (origin (1+ (1+ (len history)))))
                 (:instance s260-the-first-commit-marks-exactly-the-input-tape-as-cached
                    (launched (mv-nth 0 (s260-instrumented-rise
                                  (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                  (list 1 rx) (s260-source-configuration))))
                    (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                   (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                    (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)
