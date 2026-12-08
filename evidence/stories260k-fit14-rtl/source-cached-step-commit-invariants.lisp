(in-package "SV")

(include-book "source-cached-step-launch-and-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-command-continuation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover the matched prefix and the physical inputs on the finishing clock.

(defthmd s260-a-cached-finishing-edge-and-its-prefix-are-matched
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (pre (mv-nth 1 (s260-service-rise ending p fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (s260-core-matches-running-model launched fixed running rom)
                  (s260-core-matches-running-model ending fixed model rom)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-matching-running-prefix-p whole launched fixed origin rom running)
                  (s260-compute-edge-permitted-p pre)
                  (not (s260-reference-cancel-p model))
                  (not (acl2::tp-get :tx model))
                  (consp (acl2::tp-get :plan model)))))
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
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-an-accepted-cached-step-starts-with-the-reference-counts
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1))
             (and (s260-physical-counts-match-reference next fixed model)
                  (s260-reference-counts-fit-to-run model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-nonrunning-facts-at-launch
                 (:instance s260-physical-command-effects-and-counts-with-cache
                   (fixed (s260-source-configuration)) (ghost nil))
                 (:instance s260-legal-idle-length-and-cache-are-eight-bits
                   (tape (acl2::tp-get :tape s)) (cached (acl2::tp-get :cached s)))
                 (:instance s260-accepted-nonrunning-step-has-a-tape-of-at-most-128)
                 s260-reference-launch-tape-and-serial-prefix
                 s260-reference-launch-preserves-the-cache-count-and-ram)
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-physical-counts-match-reference
                                        s260-reference-counts-fit-to-run s260-command-next-cached s260-command-next-length
                                        eql (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-step-counts-match-through-any-reference-running-prefix
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running))
             (s260-physical-counts-match-reference after fixed ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-needs-only-reference-running-inputs (pins segment))
                 s260-cached-step-running-uart-contacts-agree-throughout
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 (:instance s260-reference-and-physical-counts-match-through-running-history
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (union-theories '(s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

; At completion every valid cache bit agrees with the reference, including newly written keys.

(defthmd s260-the-cached-launch-schedules-every-new-cache-key
  (b* ((start (nfix (acl2::tp-get :cached running)))
       (n (len (acl2::tp-get :tape running))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cache-address-p addr)
                  (<= start (nth 2 addr)) (< (nth 2 addr) n))
             (s260-cache-key-in-remaining-plan-p addr running)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-logical-key-is-a-four-tuple
                 (:instance s260-a-plan-at-index-zero-has-every-key-scheduled-in-the-plan (s running))
                 (:instance s260-a-cached-start-plan-schedules-every-new-cache-key
                   (bank (car addr)) (ell (nth 1 addr)) (time (nth 2 addr)) (coord (nth 3 addr))
                   (start (nfix (acl2::tp-get :cached running)))
                   (count (- (len (acl2::tp-get :tape running)) (nfix (acl2::tp-get :cached running))))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cache-address-p
                                        unsigned-byte-p integer-range-p natp posp
                                        (:type-prescription len) (:type-prescription nfix)
                                        (:e expt) (:e equal) (:e integerp) (:e <)
                                        acl2::commutativity-of-+ acl2::associativity-of-+
                                        acl2::fold-consts-in-+ acl2::unicity-of-0 fix
                                        cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-commit-materializes-each-key-scheduled-at-launch
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running) commit
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (and (implies (or (s260-cache-key-in-remaining-plan-p addr running)
                              (s260-cache-key-bit-agrees addr plane launched running))
                           (s260-cache-key-bit-agrees addr plane after final))
                  (equal (acl2::tp-get :cached final) (len (acl2::tp-get :tape running))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix segment) (p (list 1 finish-rx)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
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
                   (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-reference-running-counts-advance-only-on-commit
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-matching-running-prefix-p
                                        s260-exp-reference-after-the-appended-pin (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-each-cached-step-commit-agrees-with-every-valid-cache-bit
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running) commit
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (s260-cached-key-bit-matches addr plane after final)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-commit-materializes-each-key-scheduled-at-launch
                 s260-the-cached-launch-schedules-every-new-cache-key
                 (:instance s260-a-valid-bit-of-an-agreeing-cache-matches (prior launched) (model running)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-key-bit-matches nfix natp
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-cache
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running) commit)
             (s260-cached-prefix-agrees-p after final)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-each-cached-step-commit-agrees-with-every-valid-cache-bit
                   (addr (car (s260-cached-prefix-agrees-p-witness
                                (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                       launched (s260-source-configuration))
                                (mv-nth 0 (acl2::tp-cycle (list 1 finish-rx) (+ origin (len segment))
                                          (s260-trained-tensors)
                                          (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                   (plane (cdr (s260-cached-prefix-agrees-p-witness
                                 (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                        launched (s260-source-configuration))
                                 (mv-nth 0 (acl2::tp-cycle (list 1 finish-rx) (+ origin (len segment))
                                           (s260-trained-tensors)
                                           (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))))
           :expand ((s260-cached-prefix-agrees-p
                      (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                             launched (s260-source-configuration))
                      (mv-nth 0 (acl2::tp-cycle (list 1 finish-rx) (+ origin (len segment))
                                (s260-trained-tensors)
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

; The physical tape gains the winning token and preserves the preceding words.

(defthmd s260-the-tape-word-is-known-before-a-cached-finishing-edge
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx)))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (unsigned-byte-p 11 probe))
             (s260-known-tape-word-p probe ending model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-tape-words-agree-p-necc (prior launched) (model running))
                 (:instance s260-tape-agreement-persists-through-nonterminal-computation
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-finishing-pin-has-matched-core-contacts
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (s260-running-core-contacts-p p ending fixed (+ origin (len segment)) rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cached-step-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 (:instance s260-cached-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-read-the-last-running-contacts-after-a-matching-prefix
                   (p (list 1 finish-rx)) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-commit-writes-the-token-and-preserves-known-tape-words
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv next pre post) (s260-instrumented-rise ending p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (unsigned-byte-p 11 probe) commit)
             (and (s260-known-tape-word-p probe next ref)
                  (equal (s260-tape-row t pre post)
                         (list (list :tape (list :tape (len (acl2::tp-get :tape model))) (cadr commit)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-tape-word-is-known-before-a-cached-finishing-edge
                 s260-the-cached-finishing-pin-has-matched-core-contacts
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-cached-step-counts-match-through-any-reference-running-prefix
                 (:instance s260-on-reference-commit-the-source-writes-the-token-at-the-end-of-its-tape
                   (rx finish-rx) (rom (s260-trained-tensors))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-tape
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (next (mv-nth 0 (s260-instrumented-rise ending p fixed)))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  commit)
             (s260-tape-words-agree-p next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-commit-writes-the-token-and-preserves-known-tape-words
                   (probe (s260-tape-words-agree-p-witness
                           (mv-nth 0 (s260-instrumented-rise
                             (s260-state-after-pins segment launched (s260-source-configuration))
                             (list 1 finish-rx) (s260-source-configuration)))
                           (mv-nth 0 (acl2::tp-cycle
                             (list 1 finish-rx) (+ origin (len segment)) (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (union-theories '(s260-tape-words-agree-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The iterative units return to idle and the rest of the command state is ready for the reply.

(defthmd s260-the-final-cached-prefix-at-age-zero-has-idle-units
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (true-listp segment)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (<= (len following) (s260-next-instruction-size segment origin rom running))
                  (equal (acl2::tp-get :age ref) 0))
             (s260-idle-arithmetic-units-p after fixed)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp following))
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b following) (prior launched) (edge origin)
                   (s running) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-ready-cached-slot-executes-matching-arithmetic (slot following))
                 (:instance s260-nonempty-pin-count-positive (a following)))
           :in-theory (union-theories '(s260-slot-control-position s260-next-instruction-size
                                        s260-state-after-two-pin-segments s260-reference-physical-pins-join
                                        s260-cached-ready-slot-entry s260-ready-slot-entry
                                        endp atom posp (:e equal) (:e <))
                                      (theory 'minimal-theory)))
          ("Subgoal 2" :expand ((:free (prior fixed) (s260-state-after-pins following prior fixed)))
           :in-theory (union-theories '(s260-state-after-two-pin-segments
                                        s260-cached-ready-slot-entry s260-ready-slot-entry
                                        endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-continuations-end-with-idle-units-at-age-zero
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (true-listp segment)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (equal (acl2::tp-get :age ref) 0))
             (s260-idle-arithmetic-units-p after fixed)))
  :hints (("Goal" :induct (s260-instruction-history-induct following segment origin (s260-trained-tensors) running)
           :in-theory (union-theories '(s260-instruction-history-induct) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s260-next-cached-slot-is-ready-after-a-complete-instruction)
           :in-theory (theory 'minimal-theory))
          ("Subgoal *1/1" :use (s260-the-final-cached-prefix-at-age-zero-has-idle-units)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-step-ending-in-a-reply-has-idle-arithmetic-units
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (acl2::tp-get :tx ref))
             (s260-idle-arithmetic-units-p after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-needs-only-reference-running-inputs (pins segment))
                 (:instance s260-first-run-empty-prefix-matches
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 (:instance s260-a-running-segment-that-ends-with-a-reply-ends-at-age-zero
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-cached-continuations-end-with-idle-units-at-age-zero
                   (segment nil) (following segment)))
           :expand ((append nil segment)
                    (:free (launched fixed) (s260-state-after-pins nil launched fixed))
                    (:free (origin rom running) (s260-reference-after-pins nil origin rom running)))
           :in-theory (union-theories '(s260-matching-running-prefix-p
                                        (:e true-listp) (:e endp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-commit-establishes-the-reference-command-shape
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv final & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-reference-counts-fit-to-run running)
                  commit)
             (and (<= (len (acl2::tp-get :tape final)) 129)
                  (<= (nfix (acl2::tp-get :cached final)) (len (acl2::tp-get :tape final)))
                  (not (acl2::tp-get :plan final))
                  (acl2::tp-get :tx final))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-nonterminal-compute-prefix-keeps-the-reference-tape
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance s260-reference-running-counts-advance-only-on-commit
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-reference-commit-on-a-valid-running-edge-empties-the-plan
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-noncancelling-model-commit-starts-a-reply
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-matching-running-prefix-p s260-core-matches-running-model
                                        s260-reference-counts-fit-to-run nfix (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-step-ending-in-a-reply-has-parked-units
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (acl2::tp-get :tx ref))
             (and (s260-reply-engines-idle-p after fixed)
                  (equal (car (s260-saved-cursor after fixed)) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 s260-a-cached-step-ending-in-a-reply-has-idle-arithmetic-units
                 (:instance s260-a-running-segment-with-a-reply-at-its-end-leaves-core-busy-low
                   (pins segment) (prior launched) (fixed (s260-source-configuration)) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 (:instance s260-typed-idle-arithmetic-has-zero-busy (engine :root)
                   (cold (s260-saved-engine :root (s260-state-after-pins segment launched (s260-source-configuration))
                                            (s260-source-configuration))))
                 (:instance s260-typed-idle-arithmetic-has-zero-busy (engine :divider)
                   (cold (s260-saved-engine :divider (s260-state-after-pins segment launched (s260-source-configuration))
                                            (s260-source-configuration)))))
           :in-theory (union-theories '(s260-matching-running-prefix-p s260-idle-arithmetic-units-p
                                        s260-reply-engines-idle-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-commit-restores-the-command-state-with-cache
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
             (s260-command-state-with-cache-p after fixed final ghost)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-the-cached-commit-establishes-the-reference-command-shape
                 (:instance s260-a-cached-step-ending-in-a-reply-has-parked-units
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-cached-step-counts-match-through-any-reference-running-prefix
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-an-idle-core-and-engines-after-a-clock-establish-parked-keys
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-matched-serial-state
                                        s260-physical-counts-match-reference s260-exp-state-after-the-appended-pin
                                        s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

; The commit issues no exponential request and leaves the block quiet.

(defthmd s260-the-cached-commit-does-not-request-the-exponential-block
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (pre (mv-nth 1 (s260-instrumented-rise ending p fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (mv-nth 2 (acl2::tp-cycle p edge rom model)))
             (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-first-commit-is-the-last-clock-of-the-final-maximum
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance stories260k-rtl-the-running-exponential-request-is-exactly-the-age-one-lookup
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-sampled-exponential-control-ports-are-the-three-pins
                   (pre (mv-nth 1 (s260-instrumented-rise
                                    (s260-state-after-pins segment launched (s260-source-configuration))
                                    (list 1 finish-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-commit-leaves-the-exponential-block-quiet
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (after (mv-nth 0 (s260-instrumented-rise ending p fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (mv-nth 2 (acl2::tp-cycle p edge rom model)))
             (s260-saved-exp-quiet-p after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-cached-commit-does-not-request-the-exponential-block
                 (:instance stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-an-idle-exponential-edge-clears-valid-and-response-fault
                   (pins (list 1 finish-rx)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))))
                 (:instance stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample
                   (pins (list 1 finish-rx)) (fixed (s260-source-configuration)) (rx 1)
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin
                                        s260-saved-exp-quiet-p s260-exp-quiet-sample-p
                                        s260-port-values s260-pin s260-bit-pins-are-four-state (:e 4vec-p)
                                        (:e s260-exponential-response-carry-paths)
                                        cons-equal (:e endp) car-cons cdr-cons (:e car) (:e cdr))
                                      (theory 'minimal-theory)))))

; Collect the invariants needed after a successful STEP.

(defthm stories260k-rtl-a-cached-step-commit-restores-the-command-tape-cache-and-arithmetic-invariants
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv after pre post) (s260-instrumented-rise before p fixed))
       ((mv final & commit) (acl2::tp-cycle p edge rom model))
       (ghost (s260-compute-ghost-after-pins whole launched fixed origin rom running nil)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  commit)
             (and (s260-command-state-with-cache-p after fixed final ghost)
                  (s260-tape-words-agree-p after final)
                  (s260-cached-prefix-agrees-p after final)
                  (s260-idle-arithmetic-units-p after fixed)
                  (s260-saved-exp-quiet-p after fixed)
                  (equal (s260-tape-row t pre post)
                         (list (list :tape (list :tape (len (acl2::tp-get :tape model))) (cadr commit)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-a-cached-commit-restores-the-command-state-with-cache
                 s260-the-cached-commit-establishes-the-reference-command-shape
                 stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-tape
                 stories260k-rtl-a-cached-step-commit-establishes-the-entire-next-cache
                 (:instance s260-a-cached-commit-writes-the-token-and-preserves-known-tape-words (probe 0))
                 s260-a-cached-commit-leaves-the-exponential-block-quiet
                 (:instance s260-a-cached-step-ending-in-a-reply-has-idle-arithmetic-units
                   (segment (append segment (list (list 1 finish-rx))))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin
                                        s260-exp-reference-after-the-appended-pin (:e unsigned-byte-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
