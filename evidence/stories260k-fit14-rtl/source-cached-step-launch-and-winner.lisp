(in-package "SV")

(include-book "source-cached-step-uart" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

; Transfer the parked tape, cache, and arithmetic facts through launch.

(defthmd s260-an-accepted-step-transfers-the-whole-tape-relation
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1)
                  (s260-tape-words-agree-p prior s))
             (s260-tape-words-agree-p next model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-tape-words-agree-p-necc
                   (model s)
                   (probe (s260-tape-words-agree-p-witness
                           (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                           (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
                 (:instance s260-warm-launch-preserves-every-known-tape-word
                   (probe (s260-tape-words-agree-p-witness
                           (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                           (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))))
           :expand ((s260-tape-words-agree-p
                      (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                      (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-accepted-cached-step-begins-with-matched-uart-and-winner-context
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (s260-cached-uart-entry-p next model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-nonrunning-facts-at-launch
                 (:instance s260-warm-step-loads-the-complete-reference-cursor (fixed (s260-source-configuration)))
                 (:instance s260-warm-fetch-cursor-fields
                   (cursor (s260-saved-cursor
                             (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))
                             (s260-source-configuration)))
                   (first (nfix (acl2::tp-get :cached s))) (last (1- (len (acl2::tp-get :tape s)))))
                 (:instance s260-matched-front-and-idle-uart-at-a-warm-launch (fixed (s260-source-configuration)))
                 (:instance s260-physical-command-effects-and-counts-with-cache (fixed (s260-source-configuration)) (ghost nil))
                 (:instance s260-legal-idle-length-and-cache-are-eight-bits
                   (tape (acl2::tp-get :tape s)) (cached (acl2::tp-get :cached s))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-cached-uart-entry-p
                                        s260-command-next-length s260-command-next-cached
                                        s260-saved-table-byte-counters-p s260-winning-scalar-agrees-at-finishing-site
                                        s260-run-nth-cons eql car-cons cdr-cons (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-warm-accepted-step-is-an-exponentially-safe-ready-slot-entry
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (s260-idle-arithmetic-units-p prior fixed)
                  (s260-saved-exp-quiet-p prior fixed)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (s260-cached-ready-slot-entry next fixed rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-warm-accepted-step-is-a-ready-slot-entry (fixed (s260-source-configuration)))
                 (:instance s260-parked-pin-preserves-the-saved-quiet-exponential-block
                   (fixed (s260-source-configuration)) (p (list 1 rx))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-cached-ready-slot-entry
                                        s260-saved-exp-quiet-p s260-exp-quiet-sample-p
                                        car-cons cdr-cons len endp (:e consp) (:e len) (:e true-listp) (:e bitp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))))

; Identify the accepted launch in the original reference pin history.

(defthm stories260k-rtl-an-accepted-step-establishes-the-cached-running-invariants
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (edge (1+ (len history)))
       (pin (list 1 rx))
       (through-launch (append history (list pin)))
       ((mv launched & &) (s260-instrumented-rise prior pin fixed))
       ((mv running & &) (acl2::tp-cycle pin edge rom before)))
    (implies (and (acl2::tp-pins-p history) (bitp rx)
                  (s260-command-state-with-cache-p prior fixed before g)
                  (s260-command-has-an-uncached-token-unless-empty before)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (s260-idle-arithmetic-units-p prior fixed)
                  (s260-saved-exp-quiet-p prior fixed)
                  (s260-tape-words-agree-p prior before)
                  (s260-cached-prefix-agrees-p prior before)
                  (equal (nth 1 (s260-nonrunning-actions before)) 1))
             (and (s260-cached-step-origin-p through-launch launched running (1+ edge))
                  (s260-cached-uart-entry-p launched running))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
                   (prefix (list (list 1 rx))) (origin (1+ (len history))))
                 (:instance s260-a-warm-accepted-step-is-an-exponentially-safe-ready-slot-entry
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-the-accepted-cached-step-begins-with-matched-uart-and-winner-context
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-an-accepted-cached-launch-establishes-cold-scratch-and-tape-extent
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (fixed (s260-source-configuration)) (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-an-accepted-cached-step-starts-the-exact-plan
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (fixed (s260-source-configuration)) (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-an-accepted-step-transfers-the-whole-tape-relation
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-launch-transfers-the-entire-cached-prefix
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history))) (rom (s260-trained-tensors))))
           :expand ((acl2::tp-pins-p (list (list 1 rx)))
                    (:free (edge rom s) (s260-reference-after-pins (list (list 1 rx)) edge rom s))
                    (:free (edge rom s) (s260-reference-after-pins nil edge rom s)))
           :in-theory (union-theories '(s260-cached-step-origin-p acl2::len-of-append
                                        atom endp len (:e consp) (:e endp) (:e equal)
                                        (:e bitp) (:e acl2::tp-pins-p) (:e binary-+) car-cons cdr-cons
                                        acl2::commutativity-of-+ acl2::associativity-of-+)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The exact physical winner implements the original reference commit.

(defthmd s260-the-cached-step-winner-agrees-at-any-permitted-commit
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre &) (s260-service-rise ending p fixed))
       ((mv & & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running)
                  commit)
             (equal (s260-pin "winner" pre) (loghead 9 (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-strict-prefix-ends-in-an-aligned-state
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-correct-retirements-keep-the-winner-matched-at-the-finishing-site
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-winner-pin-agrees-with-the-nine-commit-bits
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-cached-uart-entry-p s260-matching-running-prefix-p
                                       car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-reference-commit-is-the-nine-bit-fresh-greedy-token
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (commit (mv-nth 2 (acl2::tp-cycle p (+ origin (len segment)) rom model))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (acl2::tp-pins-p segment)
                  commit)
             (and (equal (cadr commit) (acl2::tp-greedy rom (car commit)))
                  (unsigned-byte-p 9 (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
                   (prefix segment))
                 (:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy
                   (acl2::history (append (append history segment) (list p)))
                   (acl2::rom (s260-trained-tensors)))
                 (:instance s260-fresh-reference-commit-on-the-edge-after-a-prefix
                   (pins (append history segment)) (edge 1) (s (acl2::tp-reset)) (rom (s260-trained-tensors)))
                 (:instance s260-reference-commit-fits-nine-bits-after-any-prefix
                   (pins (append history segment))))
           :in-theory (union-theories '(s260-cached-step-origin-p acl2::len-of-append
                                        acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+ (:e natp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-cached-step-commit-drives-the-fresh-greedy-token
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (pins (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre &) (s260-service-rise ending p fixed))
       ((mv & & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running)
                  commit)
             (and (equal (s260-pin "winner" pre) (cadr commit))
                  (equal (s260-pin "winner" pre) (acl2::tp-greedy rom (car commit))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-cached-step-winner-agrees-at-any-permitted-commit
                 (:instance s260-a-cached-reference-commit-is-the-nine-bit-fresh-greedy-token
                   (p (list 1 finish-rx)))
                 (:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock)
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx)))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-reference-running-input-p acl2::loghead-identity)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
