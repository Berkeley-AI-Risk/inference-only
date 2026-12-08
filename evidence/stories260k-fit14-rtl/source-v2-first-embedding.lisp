(in-package "SV")

(include-book "source-v2-embedding-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s260-copy-reference-plan (s n) (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 n)))
(defthmd s260-reference-fetch-keeps-plan
 (implies (equal (acl2::tp-get :age s) 0)
   (equal (acl2::tp-get :plan (mv-nth 0 (acl2::tp-engine rom s))) (acl2::tp-get :plan s)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine acl2::tp-slot s260-reference-get-after-set (:e nfix) (:e zp) (:e equal)
      (:e unary--) (:e binary-+) mv-nth car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-fetch-keeps-reference-plan
 (implies (and (equal (acl2::tp-get :age s) 0) (not (acl2::tp-get :tx s)) (consp (acl2::tp-get :plan s)) (not (nth 6 (acl2::tp-get :rx s))))
   (equal (acl2::tp-get :plan (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))) (acl2::tp-get :plan s)))
 :hints (("Goal" :use (s260-copy-cycle-without-a-received-byte (:instance s260-reference-fetch-keeps-plan (s (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-copy-engine-plan-before-store
 (implies (and (unsigned-byte-p 3 age) (< 0 age) (< age 7) (s260-copy-reference-slot s age owner token))
   (equal (acl2::tp-get :plan (mv-nth 0 (acl2::tp-engine rom s))) (acl2::tp-get :plan s)))
 :hints (("Goal" :in-theory (union-theories '(s260-copy-reference-slot acl2::tp-engine s260-reference-get-after-set nfix natp zp unsigned-byte-p integer-range-p
        (:e expt) (:e <) (:e eql) (:e member-equal) (:e acl2::tp-slot) mv-nth nth (:e zp) (:e unary--) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-model-keeps-plan-before-store
 (implies (and (unsigned-byte-p 3 age) (< 0 age) (< age 7) (s260-copy-reference-slot s age owner token) (not (nth 6 (acl2::tp-get :rx s))))
   (equal (acl2::tp-get :plan (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))) (acl2::tp-get :plan s)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-cycle-without-a-received-byte
        (:instance s260-copy-receiving-a-bit-keeps-slot (partial (acl2::tp-get :partial s)) (regs (acl2::tp-rx rx (acl2::tp-get :rx s))))
        (:instance s260-copy-engine-plan-before-store (s (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
    :in-theory (union-theories '(s260-copy-reference-slot s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-reference-final-copy-enters-embedding
 (implies (and (posp n) (unsigned-byte-p 9 token) (s260-copy-reference-slot s 7 owner token) (s260-copy-reference-plan s n))
   (s260-embedding-reference-slot (mv-nth 0 (acl2::tp-engine (s260-trained-tensors) s)) 0 0 owner token))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-reference-instruction-block s260-embedding-block-in-model-plan)
   :in-theory (union-theories '(s260-embedding-reference-slot s260-copy-reference-slot s260-copy-reference-plan
      acl2::tp-engine s260-reference-get-after-set s260-embedding-read-under-logical-writes ifix unsigned-byte-p integer-range-p (:e expt)
      (:e acl2::tp-block) (:e acl2::tp-count) (:e acl2::tp-slot) (:e member-equal) (:e nfix) (:e integerp) (:e <) (:e eql) (:e equal)
      (:e zp) (:e unary--) (:e binary-+) nth mv-nth endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-last-copy-clock-enters-embedding
 (implies (and (posp n) (unsigned-byte-p 9 token) (s260-copy-reference-slot s 7 owner token) (s260-copy-reference-plan s n) (not (nth 6 (acl2::tp-get :rx s))))
    (s260-embedding-reference-slot (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge (s260-trained-tensors) s)) 0 0 owner token))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-copy-cycle-without-a-received-byte (rom (s260-trained-tensors)))
       (:instance s260-copy-receiving-a-bit-keeps-slot (age 7) (partial (acl2::tp-get :partial s)) (regs (acl2::tp-rx rx (acl2::tp-get :rx s))))
       (:instance s260-reference-final-copy-enters-embedding (s (acl2::tp-set :partial (acl2::tp-get :partial s) (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
   :in-theory (union-theories '(s260-copy-reference-slot s260-copy-reference-plan s260-reference-get-after-set (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-copy-hardware-initializes-embedding
 (implies (s260-copy-hardware-agrees prior 8 limit token) (s260-embedding-live prior 8 limit token))
 :hints (("Goal" :in-theory (union-theories '(s260-embedding-live s260-copy-hardware-agrees s260-embedding-stage-zero-only-needs-token
    s260-copy-and-embedding-share-token-register s260-copy-stage-agrees (:e loghead) (:e s260-embedding-index) (:e equal) (:e <)) (theory 'minimal-theory)))))

(defund s260-copy-to-embedding (prior s age limit token owner n)
 (and (s260-copy-rx-agrees prior s (- 520 age)) (s260-copy-hardware-agrees prior age limit token)
      (s260-copy-reference-slot s age owner token) (s260-copy-reference-plan s n)))
(defthmd s260-smaller-receiver-window
 (implies (and (s260-copy-rx-agrees prior s n) (<= k n)) (s260-copy-rx-agrees prior s k))
 :hints (("Goal" :in-theory (enable s260-copy-rx-agrees))))
(defthmd s260-copy-ghost-owns-the-next-slot
 (s260-embedding-ghost-p (s260-copy-ghost owner token) 0 owner token 0)
 :hints (("Goal" :in-theory (enable s260-copy-ghost s260-embedding-ghost-p))))
(defthmd s260-copy-rx-room-before-embedding
 (implies (and (unsigned-byte-p 3 age) (< 0 age))
   (and (< 0 (- 520 age)) (<= (- 8 age) (- 520 age)) (equal (- 520 (1+ age)) (1- (- 520 age))) (implies (not (equal age 7)) (< age 7))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-copy-extended-window
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) ((mv model & &) (acl2::tp-cycle (list 1 rx) edge (s260-trained-tensors) s)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (< 0 age) (posp n) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-to-embedding prior s age limit token owner n))
    (and (not (nth 6 (acl2::tp-get :rx s))) (equal (s260-pin "clear" pre) 0)
         (s260-copy-rx-agrees prior s (- 8 age)) (s260-copy-rx-agrees next model (- 520 (1+ age))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-rx-room-before-embedding
    (:instance s260-reference-copy-ticks (rom (s260-trained-tensors)))
    (:instance s260-smaller-receiver-window (k (- 8 age)) (n (- 520 age)))
    (:instance s260-copy-rx-window (left (- 520 age)) (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge (s260-trained-tensors) s)))))
   :in-theory (union-theories '(s260-copy-to-embedding) (theory 'minimal-theory)))))
(defthmd s260-copy-advances-to-embedding
 (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) ((mv model & &) (acl2::tp-cycle (list 1 rx) edge (s260-trained-tensors) s)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (< 0 age) (posp n) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-to-embedding prior s age limit token owner n)) (if (equal age 7) (s260-embedding-agrees next model (s260-copy-ghost owner token) 8 limit token owner) (s260-copy-to-embedding next model (1+ age) limit token owner n))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 7))
    :use (s260-copy-extended-window s260-copy-rx-room-before-embedding (:instance s260-copy-tick-together (rom (s260-trained-tensors)))
      (:instance s260-copy-model-keeps-plan-before-store (rom (s260-trained-tensors))) s260-reference-last-copy-clock-enters-embedding
      (:instance s260-copy-hardware-initializes-embedding (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))) s260-copy-ghost-owns-the-next-slot)
    :in-theory (union-theories '(s260-copy-to-embedding s260-embedding-agrees s260-copy-reference-plan (:e s260-embedding-index) (:e loghead)
         (:e binary-+) (:e unary--) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-extended-on-input
 (b* (((mv next & &) (s260-instrumented-rise prior p (s260-source-configuration))) ((mv model & &) (acl2::tp-cycle p edge (s260-trained-tensors) s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (unsigned-byte-p 3 age) (< 0 age) (posp n)
      (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (s260-copy-to-embedding prior s age limit token owner n))
    (and (s260-copy-rx-agrees prior s (- 8 age)) (if (equal age 7) (s260-embedding-agrees next model (s260-copy-ghost owner token) 8 limit token owner) (s260-copy-to-embedding next model (1+ age) limit token owner n)))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-copy-extended-window (rx (cadr p))) (:instance s260-copy-advances-to-embedding (rx (cadr p))))
    :in-theory (union-theories '((:e bitp) (:e equal) eql) (theory 'minimal-theory)))))

(defthmd s260-eight-clock-split
 (implies (and (natp k) (posp age) (equal (+ age (1+ k)) 8))
   (and (unsigned-byte-p 3 age) (< 0 age) (posp (1+ age)) (equal (+ (1+ age) k) 8)
        (iff (equal age 7) (equal (1+ age) 8)))))
(defthmd s260-v2-from-copy-through-embedding
 (b* ((pins (append seven rest)))
  (implies (and (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (posp age) (equal (+ age (len seven)) 8) (natp edge)
      (acl2::tp-pins-p rest) (s260-released-inputs-p rest) (<= (len rest) 512) (posp n) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token)
      (if (equal age 8) (s260-embedding-agrees prior s (s260-copy-ghost owner token) 8 limit token owner) (s260-copy-to-embedding prior s age limit token owner n)))
    (acl2::tp-v2-matches pins (s260-observed-trace pins prior (s260-source-configuration) edge (s260-copy-ghost owner token)) edge (s260-trained-tensors) s)))
 :hints (("Goal" :induct (s260-copy-history-induct seven prior age edge (s260-trained-tensors) s)
    :in-theory (union-theories '(s260-copy-history-induct endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-eight-clock-split (k (len (cdr seven)))) (:instance s260-copy-extended-on-input (p (car seven)))
        (:instance s260-v2-consume-one-copy-clock (p (car seven)) (pins (append (cdr seven) rest)) (rom (s260-trained-tensors))))
    :expand ((acl2::tp-pins-p seven) (s260-released-inputs-p seven) (len seven) (append seven rest))
    :in-theory (union-theories '(s260-copy-to-embedding natp posp (:type-prescription len) (:e <) car-cdr-elim endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use ((:instance stories260k-rtl-every-released-embedding-prefix-satisfies-v2-from-slot-entry (pins rest) (tick 8) (g (s260-copy-ghost owner token))))
    :expand ((len seven) (append seven rest))
    :in-theory (union-theories '(natp posp unicity-of-0 fix (:type-prescription len) (:e natp) (:e <) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embedding-window-at-first-fetch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx)) (s260-copy-rx-agrees (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration))) (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) 519))
 :hints (("Goal" :do-not '(preprocess) :use (s260-receiver-lead-after-first-launch s260-copy-rx-window-at-launch s260-copy-reference-after-first-fetch
      (:instance s260-copy-rx-window (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (rx fetch-rx) (left 520) (ref (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
      s260-copy-launch-clock-is-quiet s260-first-launch-context-from-reset s260-first-launch-after-reset-has-no-cached-tokens
      (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (:instance s260-reference-at-launch-is-quiet (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
      (:instance s260-launched-reference-plan (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))) (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
      (:instance s260-first-reference-fetch-initializes-copy (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (rx fetch-rx) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (owner (1+ (len history))) (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) s260-first-command-token-fits)
   :in-theory (union-theories '(s260-copy-rx-agrees s260-command-invariant s260-reference-coordinate nfix natp posp (:type-prescription len)
       (:e <) (:e binary-+) (:e nfix) (:e cons) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-plan-at-first-fetch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx)) (and (posp (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (s260-copy-reference-plan (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-context-from-reset s260-first-launch-after-reset-has-no-cached-tokens s260-copy-launch-clock-is-quiet
      (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (:instance s260-reference-at-launch-is-quiet (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
      (:instance s260-launched-reference-plan (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))) (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))) (:instance s260-first-reference-instruction-block (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
      (:instance s260-first-fetch-keeps-reference-plan (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (rx fetch-rx)))
    :in-theory (union-theories '(s260-copy-reference-plan s260-command-invariant s260-reference-coordinate nfix natp posp (:type-prescription len)
       (:e <) (:e binary-+) (:e nfix) (:e cons) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-copy-through-embedding-after-first-fetch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx)) (s260-copy-to-embedding (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration))) (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))) 1 (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) (1+ (len history)) (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
 :hints (("Goal" :use (s260-copy-hardware-after-first-fetch s260-copy-reference-after-first-fetch s260-embedding-plan-at-first-fetch s260-embedding-window-at-first-fetch)
    :in-theory (union-theories '(s260-copy-to-embedding (:e binary-+) (:e unary--)) (theory 'minimal-theory)))))

(defthmd s260-full-v2-through-reachable-embedding-slots
 (b* ((rom (s260-trained-tensors)) (seq (append history (cons (list 1 rx) (cons (list 1 fetch-rx) (append seven rest))))) (records (s260-observed-from-reset seq powerup)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (and (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7)) (and (acl2::tp-pins-p rest) (s260-released-inputs-p rest) (<= (len rest) 512)))
    (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :do-not '(preprocess)
  :use ((:instance s260-embedding-plan-at-first-fetch (rom (s260-trained-tensors))) (:instance s260-copy-through-embedding-after-first-fetch (rom (s260-trained-tensors)))
        (:instance s260-first-command-token-fits (rom (s260-trained-tensors)))
        (:instance s260-v2-from-copy-through-embedding (prior (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (age 1) (edge (1+ (1+ (1+ (len history)))))
             (owner (1+ (len history))) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))) (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
        (:instance s260-first-fetch-continues-with-matched-reads (rom (s260-trained-tensors)) (launch-rx rx) (suffix (append seven rest)))
        (:instance stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner (rom (s260-trained-tensors)) (suffix (cons (list 1 fetch-rx) (append seven rest)))))
  :in-theory (union-theories '(s260-copy-ghost natp (:e posp) (:e binary-+) (:e unary--) (:e <) (:type-prescription len)) (theory 'minimal-theory)))))
(defthmd s260-released-pin-prefix-split
 (implies (and (natp n) (<= n (len pins)) (acl2::tp-pins-p pins) (s260-released-inputs-p pins))
   (and (equal (append (take n pins) (nthcdr n pins)) pins) (acl2::tp-pins-p (take n pins)) (acl2::tp-pins-p (nthcdr n pins))
        (s260-released-inputs-p (take n pins)) (s260-released-inputs-p (nthcdr n pins))
        (equal (len (take n pins)) n) (equal (len (nthcdr n pins)) (- (len pins) n))))
 :hints (("Goal" :induct (nthcdr n pins) :in-theory (enable acl2::tp-pins-p s260-released-inputs-p take nthcdr))))
(defthmd s260-released-input-first-edge
 (implies (and (consp compute) (acl2::tp-pins-p compute) (s260-released-inputs-p compute))
    (and (equal (car compute) (list 1 (cadar compute))) (bitp (cadar compute)) (acl2::tp-pins-p (cdr compute)) (s260-released-inputs-p (cdr compute))))
 :hints (("Goal" :use ((:instance s260-binary-pin-is-a-pair (p (car compute)))) :expand ((acl2::tp-pins-p compute) (s260-released-inputs-p compute))
     :in-theory (union-theories '(eql (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-520-through-fetch-and-tail
 (b* ((rom (s260-trained-tensors)) (seq (append history (cons (list 1 rx) (cons (list 1 fetch-rx) tail)))) (records (s260-observed-from-reset seq powerup)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p tail) (s260-released-inputs-p tail) (<= (len tail) 519))
    (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :cases ((<= (len tail) 7)) :do-not '(preprocess)
   :use ((:instance stories260k-rtl-the-first-copy-instruction-satisfies-v2-on-every-prefix (rom (s260-trained-tensors)))
         (:instance s260-released-pin-prefix-split (n 7) (pins tail))
         (:instance s260-full-v2-through-reachable-embedding-slots (seven (take 7 tail)) (rest (nthcdr 7 tail))))
   :in-theory (union-theories '(natp (:e natp) (:type-prescription len) (:e unary--) (:e binary-+)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-first-520-compute-clocks-satisfy-v2-on-every-input-prefix
 (b* ((rom (s260-trained-tensors)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (seq (append history (cons (list 1 rx) compute))) (records (s260-observed-from-reset seq powerup)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                (acl2::tp-pins-p compute) (s260-released-inputs-p compute) (<= (len compute) 520))
    (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :cases ((consp compute)) :do-not '(preprocess)
   :use (s260-released-input-first-edge (:instance s260-first-520-through-fetch-and-tail (fetch-rx (cadar compute)) (tail (cdr compute)))
       (:instance stories260k-rtl-command-history-through-the-first-accepted-step-satisfies-v2 (rom (s260-trained-tensors))))
   :expand ((len compute) (acl2::tp-pins-p compute))
   :in-theory (union-theories '(car-cdr-elim endp atom (:e len) (:type-prescription len) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
(defthm stories260k-rtl-raw-board-first-step-through-all-64-embedding-writes-satisfies-v2
 (b* ((rom (s260-trained-tensors)) (pins (s260-expected-service-pins rows 0 0)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
  (implies (and (consp rows) (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock)
                (equal (cdr pins) (append history (cons (list 1 rx) compute)))
                (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p compute) (s260-released-inputs-p compute) (<= (len compute) 520))
      (acl2::tp-v2-matches pins (s260-observed-board-trace rows fall-first before-button before-lock powerup) 0 rom state0)))
 :hints (("Goal" :use ((:instance stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix (rom (s260-trained-tensors)))
       stories260k-rtl-the-first-520-compute-clocks-satisfy-v2-on-every-input-prefix) :in-theory (theory 'minimal-theory))) :rule-classes nil)
