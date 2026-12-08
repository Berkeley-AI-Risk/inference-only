(in-package "SV")

(include-book "source-cached-step-local-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/rev" :dir :system))

; Any reference history stores only nine-bit command tokens and winners.

(defthmd s260-the-fresh-greedy-token-fits-nine-bits
  (unsigned-byte-p 9 (acl2::tp-greedy (s260-trained-tensors) tape))
  :hints (("Goal" :use ((:instance s260-the-full-first-plan-has-a-nine-bit-reference-winner
                          (ram nil) (n (len tape))))
           :in-theory (union-theories '(acl2::tp-greedy acl2::tp-read natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-engine-preserves-tape-width-with-a-valid-commit
  (b* (((mv next & commit) (acl2::tp-engine rom s)))
    (implies (and (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (implies commit (unsigned-byte-p 9 (cadr commit))))
             (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape next))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine s260-reference-get-after-reply
                         s260-reference-get-after-set s260-token-list-append
                         mv-nth (:e equal) (:e zp) (:e binary-+) (:e not)
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reference-dispatch-preserves-tape-width-with-a-valid-commit
  (b* (((mv next & commit) (acl2::tp-dispatch rom packet edge s)))
    (implies (and (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (implies commit (unsigned-byte-p 9 (cadr commit))))
             (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape next))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-dispatch s260-reference-get-after-reply
                         s260-reference-get-after-set s260-token-list-append
                         s260-reference-engine-preserves-tape-width-with-a-valid-commit
                         acl2::tp-token nfix natp unsigned-byte-p integer-range-p
                         (:e expt) (:e equal) (:e eql) (:e not)
                         (:e acl2::tp-get) (:e acl2::unsigned-byte-listp)
                         mv-nth car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reference-clock-preserves-tape-width-with-a-valid-commit
  (b* (((mv next & commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (implies commit (unsigned-byte-p 9 (cadr commit))))
             (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape next))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-reference-dispatch-preserves-tape-width-with-a-valid-commit
                   (packet (mv-nth 0 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
                   (s (acl2::tp-set :partial (mv-nth 1 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))) (acl2::tp-set :rx (acl2::tp-rx (cadr p) (acl2::tp-get :rx s)) s)))))
           :in-theory (union-theories '(acl2::tp-cycle
                         s260-reference-get-after-set (:e acl2::tp-reset)
                         (:e acl2::tp-get) (:e acl2::unsigned-byte-listp)
                         mv-nth (:e zp) (:e equal) (:e eql) (:e not)
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-commit-fits-nine-bits-after-any-prefix
  (b* ((rom (s260-trained-tensors))
       (s (s260-reference-after-pins pins 1 rom (acl2::tp-reset)))
       (commit (mv-nth 2 (acl2::tp-cycle p (+ 1 (len pins)) rom s))))
    (implies commit (unsigned-byte-p 9 (cadr commit))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy
                   (acl2::history (append pins (list p))) (acl2::rom (s260-trained-tensors)))
                 (:instance s260-fresh-reference-commit-on-the-edge-after-a-prefix
                   (edge 1) (s (acl2::tp-reset)) (rom (s260-trained-tensors)))
                 (:instance s260-the-fresh-greedy-token-fits-nine-bits
                   (tape (car (mv-nth 2 (acl2::tp-cycle p (+ 1 (len pins)) (s260-trained-tensors)
                           (s260-reference-after-pins pins 1 (s260-trained-tensors) (acl2::tp-reset))))))))
           :in-theory (union-theories '((:e natp)) (theory 'minimal-theory)))))

(defthmd s260-the-reference-tape-stays-nine-bit-in-reverse-induction
  (acl2::unsigned-byte-listp 9
    (acl2::tp-get :tape (s260-reference-after-pins (acl2::rev back) 1 (s260-trained-tensors) (acl2::tp-reset))))
  :hints (("Goal" :induct (len back)
           :in-theory (union-theories '(len endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use ((:instance s260-reference-commit-fits-nine-bits-after-any-prefix
                   (pins (acl2::rev (cdr back))) (p (car back)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix (acl2::rev (cdr back))) (p (car back))
                   (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset)))
                 (:instance s260-a-reference-clock-preserves-tape-width-with-a-valid-commit
                   (p (car back)) (edge (+ 1 (len (acl2::rev (cdr back))))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins (acl2::rev (cdr back)) 1 (s260-trained-tensors) (acl2::tp-reset)))))
           :expand ((acl2::rev back))
           :in-theory (union-theories '(endp atom (:e natp) car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((acl2::rev back) (:free (rom s) (s260-reference-after-pins nil 1 rom s)))
           :in-theory (union-theories '(endp atom (:e s260-reference-after-pins)
                         (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::unsigned-byte-listp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-reference-tape-contains-nine-bit-tokens-after-any-binary-history
  (implies (acl2::tp-pins-p history)
           (acl2::unsigned-byte-listp 9
             (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
  :hints (("Goal" :use ((:instance s260-the-reference-tape-stays-nine-bit-in-reverse-induction
                          (back (acl2::rev history)))
                        (:instance s260-reference-pin-lists-are-proper (pins history)))
           :in-theory (union-theories '(acl2::rev-of-rev acl2::list-fix-when-true-listp)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Read and issue the physical tape operand on the token-copy slot.

(defthmd s260-a-token-copy-with-a-matching-tape-supplies-its-fast-issue-sample
  (b* ((fixed (s260-source-configuration))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       (slot (list* p0 p1 p2 tail))
       (st1 (mv-nth 0 (s260-service-rise prior p0 fixed)))
       (st2 (mv-nth 0 (s260-service-rise st1 p1 fixed)))
       (q (s260-saved-cursor prior fixed)) (pos (nth 8 q))
       (sample (mv-nth 1 (s260-instrumented-rise st2 p2 fixed)))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (s260-known-tape-word-p pos prior s)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom s))
             (and (s260-fast-third-clock-p slot prior fixed tx)
                  (equal (car tx) :copy)
                  (equal (s260-core-pin "arg0" sample) (nth pos (acl2::tp-get :tape s))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-running-token-copy-feeds-the-current-tape-word-to-issue
                 (:instance s260-a-matched-token-copy-uses-the-current-reference-tape-position
                   (fixed (s260-source-configuration)))
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (fixed (s260-source-configuration)))
                 (:instance s260-three-released-pins-observed-at-start-of-a-slot
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-known-nine-bit-token-denotes-the-copy-argument
                   (tok (nth (nth 8 (s260-saved-cursor prior (s260-source-configuration)))
                             (acl2::tp-get :tape s)))
                   (key (list :tape (nth 8 (s260-saved-cursor prior (s260-source-configuration)))))
                   (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                                       (list 1 wait-rx) (s260-source-configuration)))
                         (list 1 issue-rx) (s260-source-configuration)))))
                   (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                                       (list 1 wait-rx) (s260-source-configuration)))
                         (list 1 issue-rx) (s260-source-configuration)))))
                   (d (s260-core-pin "arg3" (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                                       (list 1 wait-rx) (s260-source-configuration)))
                         (list 1 issue-rx) (s260-source-configuration)))))
                   (weight (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                                       (list 1 wait-rx) (s260-source-configuration)))
                         (list 1 issue-rx) (s260-source-configuration)))))
                   (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                                                       (list 1 wait-rx) (s260-source-configuration)))
                         (list 1 issue-rx) (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-fast-third-clock-p s260-short-issue-status-p
                         atom eq (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-prefix-of-a-token-copy-with-a-matching-tape-supplies-its-issue
  (b* ((fixed (s260-source-configuration))
       (q (s260-saved-cursor prior fixed)) (pos (nth 8 q))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (s260-known-tape-word-p pos prior s)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom s))
             (s260-fast-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs
                   (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight rom s)))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-token-copy-with-a-matching-tape-supplies-its-fast-issue-sample
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

; Prove retirement of the copy after a matched cached-running prefix.

(defthm stories260k-rtl-a-cached-token-copy-retires-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q)) (pos (nth 8 q))
       (tx (acl2::m5d-inflight rom model))
       (end (s260-state-after-pins slot prior fixed))
       (ref (s260-reference-after-pins slot edge rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (acl2::tp-pins-p history)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-known-tape-word-p pos initial s)
                  (equal (acl2::tp-get :age model) 0) (equal pc 0)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx end fixed rom ref)
                  (implies (<= 3 (len slot))
                           (equal (s260-saved-simple-result end fixed)
                                  (loghead 64 (nth pos (acl2::tp-get :tape model))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-reference-tape-contains-nine-bit-tokens-after-any-binary-history
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration))
                                         (s260-source-configuration)))
                   (n (len (acl2::tp-get :tape (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))
                 (:instance s260-tape-agreement-persists-through-nonterminal-computation
                   (pins prefix) (prior initial) (rom (s260-trained-tensors)) (edge origin)
                   (probe (nth 8 (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration))
                                                   (s260-source-configuration)))))
                 (:instance s260-a-matched-token-copy-uses-the-current-reference-tape-position
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-every-prefix-of-a-token-copy-with-a-matching-tape-supplies-its-issue
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))))
                 (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
                   (pins slot) (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         s260-matching-running-prefix-p (:e s260-fast-op-p) (:e consp)
                         (:e car) (:e equal) (:e zp) (:e binary-+) s260-run-nth-cons car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-every-cached-ordinary-alu-slot-retires-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q)) (pos (nth 8 q))
       (tx (acl2::m5d-inflight rom model))
       (end (s260-state-after-pins slot prior fixed))
       (ref (s260-reference-after-pins slot edge rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (acl2::tp-pins-p history)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-cold-service-cursor s nil)
                  (implies (equal pc 0) (s260-known-tape-word-p pos initial s))
                  (equal (acl2::tp-get :age model) 0)
                  (< 0 (s260-fast-register-arity (car tx)))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-matching-running-prefix-p slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx end fixed rom ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-a-cached-token-copy-retires-the-reference-word
                 (:instance stories260k-rtl-every-cached-alu-slot-with-local-operands-retires-correctly
                   (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-matching-running-prefix-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Connect the tape invariant to the next accepted launch after a commit.

(defthm stories260k-rtl-every-occupied-tape-word-matches-at-the-next-accepted-launch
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
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1)
                  (unsigned-byte-p 11 probe))
             (s260-known-tape-word-p probe next next-model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 s260-tape-remains-known-from-first-commit-through-the-command-prefix
                 (:instance s260-warm-launch-preserves-every-known-tape-word
                   (rom (s260-trained-tensors)) (rx next-rx)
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
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
