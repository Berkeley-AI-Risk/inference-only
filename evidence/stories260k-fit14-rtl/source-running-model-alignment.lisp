(in-package "SV")

(include-book "source-v2-first-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-opening-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-engine/cursor-engine" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-incoming-packet (s)
 (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s)))
(defund s260-reference-cancel-p (s)
 (b* (((mv frame &) (s260-incoming-packet s)))
   (and (equal (acl2::tp-kind frame) 2) (equal (acl2::tp-token frame) 0))))
(defund s260-receiving-reference (s rx)
 (b* (((mv & partial) (s260-incoming-packet s)))
   (acl2::tp-set :partial partial (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s))))
(defthmd s260-reference-executes-the-engine-on-any-running-noncancel-clock
 (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
     (equal (acl2::tp-cycle (list 1 rx) edge rom s) (acl2::tp-engine rom (s260-receiving-reference s rx))))
 :hints (("Goal" :in-theory (union-theories '(s260-receiving-reference s260-reference-cancel-p s260-incoming-packet
     acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-set mv-nth (:e eql) eql (:e equal) (:e zp) (:e binary-+)
     car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-receiving-keeps-engine-field
 (implies (and (not (eq key :rx)) (not (eq key :partial)))
     (equal (acl2::tp-get key (s260-receiving-reference s rx)) (acl2::tp-get key s)))
 :hints (("Goal" :in-theory (enable s260-receiving-reference s260-reference-get-after-set))))
(defthmd s260-reference-engine-commutes-with-serial-fields
 (b* ((before (s260-receiving-reference s rx)))
  (and (equal (acl2::m5d-reference-cursor before) (acl2::m5d-reference-cursor s))
       (equal (acl2::m5d-engine-valid rom before) (acl2::m5d-engine-valid rom s))
       (equal (acl2::m5d-inflight rom before) (acl2::m5d-inflight rom s))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-reference-cursor acl2::m5d-engine-valid acl2::m5d-inflight s260-receiving-keeps-engine-field eq eql (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-validated-engine-has-a-plan
 (implies (acl2::m5d-engine-valid rom s) (and (consp (acl2::tp-get :plan s)) (natp (acl2::tp-get :age s)) (natp (acl2::tp-get :index s))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-engine-valid) (theory 'minimal-theory)))))
(defthmd s260-serial-engine-transaction-cursor
 (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
    (and (equal (acl2::m5d-reference-cursor next) (acl2::m5d-next-program-cursor (acl2::m5d-reference-cursor s)))
         (iff commit (not (consp (acl2::tp-get :plan next))))
         (implies (not commit) (acl2::m5d-engine-valid rom next)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
      s260-reference-engine-commutes-with-serial-fields
      (:instance acl2::m5d-actual-engine-projected-one-clock (s (s260-receiving-reference s rx)) (acl2::rom rom))
      (:instance acl2::m5d-pipeline-numerical-step (s (s260-receiving-reference s rx)) (acl2::rom rom))
      (:instance s260-validated-engine-has-a-plan (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-reference-enqueues-no-bytes-before-commit
 (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
   (and (equal (acl2::tp-get :rx next) (acl2::tp-rx rx (acl2::tp-get :rx s)))
        (equal (acl2::tp-get :owner next) (acl2::tp-get :owner s))
        (implies (not commit) (not (acl2::tp-get :tx next))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock)
   :in-theory (union-theories '(s260-receiving-reference acl2::tp-engine acl2::tp-reply s260-reference-get-after-set
     mv-nth (:e equal) eql (:e eql) (:e zp) (:e binary-+) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-progress-vector-fields
 (and (equal (nth 0 counters) (car counters))
     (equal (nth 1 counters) (car (cdr counters)))
     (equal (nth 2 counters) (car (cdr (cdr counters))))
     (equal (nth 3 counters) (car (cdr (cdr (cdr counters)))))
     (equal (nth 4 counters) (car (cdr (cdr (cdr (cdr counters))))))
     (equal (nth 5 counters) (car (cdr (cdr (cdr (cdr (cdr counters)))))))
     (equal (nth 6 counters) (car (cdr (cdr (cdr (cdr (cdr (cdr counters))))))))
     (equal (nth 7 counters) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr counters)))))))))
     (equal (nth 8 counters) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr counters))))))))))
     (equal (nth 9 counters) (car (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr (cdr counters))))))))))))
 :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-counter-tuple-of-running-state
 (implies (s14-progress-domain counters)
    (and (equal (car counters) 1)
      (acl2::m5d-hardware-coordinate-p (nth 2 counters) (nth 7 counters) (nth 8 counters) (nth 9 counters))))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain acl2::m5d-hardware-coordinate-p
      s260-progress-vector-fields zp natp unsigned-byte-p integer-range-p (:e expt) (:e zp) (:e binary-+) eql (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cursor-before-and-after-terminal
 (and (implies (s14-progress-domain counters) (consp (car (acl2::m5d-logical-cursor counters))))
      (implies (equal (car counters) 0) (equal (car (acl2::m5d-logical-cursor counters)) nil)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-counter-tuple-of-running-state
       (:instance acl2::m5d-source-current-block-and-extents (acl2::pc (nth 2 counters)) (acl2::ell (nth 7 counters))
             (acl2::pos (nth 8 counters)) (acl2::limit (nth 9 counters))))
      :expand ((nth 0 counters)) :in-theory (union-theories '(acl2::m5d-logical-cursor (:e zp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-equal-cursors-have-equal-plans (implies (equal a b) (equal (car a) (car b))))
(defthm s260-hardware-and-model-terminal-equivalence
 (implies (and (equal (acl2::m5d-logical-cursor counters) (acl2::m5d-reference-cursor model))
        (iff commit (not (consp (acl2::tp-get :plan model))))
        (equal done (s14-b (equal (car counters) 0))) (implies (not (equal done 1)) (s14-progress-domain counters)))
     (equal done (if commit 1 0)))
 :rule-classes nil
 :hints (("Goal" :do-not '(preprocess) :cases ((equal (car counters) 0) commit) :use (s260-cursor-before-and-after-terminal
      (:instance s260-equal-cursors-have-equal-plans (a (acl2::m5d-logical-cursor counters)) (b (acl2::m5d-reference-cursor model))))
    :in-theory (union-theories '(s14-b acl2::m5d-reference-cursor (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-core-matches-running-model (prior fixed s rom)
 (and (s14-progress-domain (s260-saved-cursor prior fixed)) (acl2::m5d-engine-valid rom s)
      (not (acl2::tp-get :tx s)) (equal (acl2::m5d-logical-cursor (s260-saved-cursor prior fixed)) (acl2::m5d-reference-cursor s))))
(defthm stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
 (b* (((mv next pre &) (s260-service-rise prior (list 1 rx) fixed)) ((mv model & commit) (acl2::tp-cycle (list 1 rx) edge rom s))
      (cursor (acl2::m5d-logical-cursor (s260-saved-cursor next fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)))
   (and (equal cursor (acl2::m5d-reference-cursor model)) (equal (s260-core-pin "done" pre) (if commit 1 0))
        (implies (not commit) (s260-core-matches-running-model next fixed model rom)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-serial-engine-transaction-cursor s260-reference-enqueues-no-bytes-before-commit
    (:instance stories260k-rtl-running-clock-advances-the-reference-program-cursor-and-remaining-clock-count (pins (list 1 rx)))
    (:instance s260-hardware-and-model-terminal-equivalence (counters (s260-saved-cursor (mv-nth 0 (s260-service-rise prior (list 1 rx) fixed)) fixed)) (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))
         (commit (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))) (done (s260-core-pin "done" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-bit-pins-are-four-state (:e 4vec-p) car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-model-with-a-fresh-plan-is-valid
 (implies (and (consp plan) (acl2::m5d-positive-blocks plan) (equal (acl2::tp-get :plan s) plan)
               (equal (acl2::tp-get :age s) 0) (equal (acl2::tp-get :index s) 0))
    (acl2::m5d-engine-valid rom s))
 :hints (("Goal" :expand ((acl2::m5d-positive-blocks plan) (acl2::m5d-positive-blocks (acl2::tp-get :plan s))) :in-theory (union-theories '(acl2::m5d-engine-valid acl2::tp-slot (:e nfix) (:e natp) (:e zp) posp
    (:e equal) (:e <) eql endp atom) (theory 'minimal-theory)))))
(defthmd s260-launched-reference-cursor-is-the-actual-cursor
 (implies (and (equal (acl2::tp-get :age s) 0) (equal (acl2::tp-get :index s) 0))
    (equal (acl2::m5d-reference-cursor s) (s260-reference-coordinate s)))
 :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor s260-reference-coordinate))))
(defthmd s260-first-step-establishes-actual-model-agreement
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx))
     (s260-core-matches-running-model (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) rom))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
       s260-first-launch-context-from-reset
       (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
       (:instance s260-reference-at-launch-is-quiet (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history))))
       (:instance s260-launched-reference-cursor-is-the-actual-cursor (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
       (:instance acl2::m5d-generated-plan-contains-only-live-blocks (acl2::pos 0) (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
       (:instance s260-model-with-a-fresh-plan-is-valid (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (plan (acl2::tp-plan 0 (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
     :in-theory (union-theories '(s260-core-matches-running-model s260-command-invariant s260-reference-coordinate (:e nfix) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-no-published-byte-excludes-clear
 (implies (not (nth 6 (acl2::tp-get :rx s))) (not (s260-reference-cancel-p s)))
 :hints (("Goal" :in-theory (enable s260-reference-cancel-p s260-incoming-packet acl2::tp-packet))))
(defthmd s260-complete-receiver-lead-at-launch
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx))
    (s260-copy-rx-agrees (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1872))
 :hints (("Goal" :use (s260-receiver-lead-after-first-launch (:instance s260-copy-rx-window-at-launch (fetch-rx 1)))
    :in-theory (union-theories '(s260-copy-rx-agrees (:e bitp) (:e <)) (theory 'minimal-theory)))))

(defun s260-core-done-bits (pins prior fixed)
 (if (endp pins) nil
  (b* (((mv next pre &) (s260-service-rise prior (car pins) fixed)))
   (cons (s260-core-pin "done" pre) (s260-core-done-bits (cdr pins) next fixed)))))
(defun s260-model-commit-bits (pins edge rom s)
 (if (endp pins) nil
  (b* (((mv next & commit) (acl2::tp-cycle (car pins) edge rom s)))
    (cons (if commit 1 0) (s260-model-commit-bits (cdr pins) (1+ (nfix edge)) rom next)))))
(defun s260-model-without-cancel (pins edge rom s)
 (if (endp pins) t
  (b* (((mv next & &) (acl2::tp-cycle (car pins) edge rom s)))
   (and (not (s260-reference-cancel-p s)) (s260-model-without-cancel (cdr pins) (1+ (nfix edge)) rom next)))))
(defun s260-compute-model-induct (pins prior fixed edge rom s)
 (if (endp pins) (list prior edge s)
  (b* (((mv next & &) (s260-service-rise prior (car pins) fixed)) ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
   (s260-compute-model-induct (cdr pins) next fixed (1+ (nfix edge)) rom model))))
(defthmd s260-first-run-done-at-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) ((mv model & commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s260-core-matches-running-model prior fixed s rom)
       (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)))
     (and (equal (s260-core-pin "done" pre) (if commit 1 0))
          (implies (not commit) (s260-core-matches-running-model next fixed model rom)))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair
       (:instance stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit (rx (cadr p))))
     :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-source-done-and-model-commit-streams
 (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
      (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
  (equal (s260-core-done-bits pins prior fixed) (s260-model-commit-bits pins edge rom s)))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
     :in-theory (union-theories '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel
               s260-core-done-bits s260-model-commit-bits endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use ((:instance s260-first-run-done-at-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
       (s260-core-done-bits pins prior fixed) (s260-model-commit-bits pins edge rom s)
       (s260-core-done-bits (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed) (s260-model-commit-bits (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
    :in-theory (union-theories '(endp atom car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-after-the-first-step-every-done-bit-on-an-uninterrupted-fault-free-run-equals-the-model-commit-bit
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running))
     (equal (s260-core-done-bits segment launched fixed) (s260-model-commit-bits segment (1+ owner) rom running))))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement
      (:instance s260-source-done-and-model-commit-streams (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-opening-model-alignment (tick limit owner prior rom s)
 (b* ((fixed (s260-source-configuration)))
  (and (s260-core-matches-running-model prior fixed s rom)
       (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
       (s260-copy-rx-agrees prior s (- 1872 tick)) (equal (acl2::tp-get :owner s) owner))))
(defthmd s260-binary-tick-has-receiver-room
 (implies (and (natp tick) (< tick 1048))
   (and (unsigned-byte-p 11 tick) (< 0 (- 1872 tick)) (equal (1- (- 1872 tick)) (- 1872 (1+ tick)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))))
(defthmd s260-opening-model-next-clock
 (b* ((fixed (s260-source-configuration)) ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv model & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (bitp rx) (natp tick) (< tick 1048) (unsigned-byte-p 7 limit) (s260-opening-model-alignment tick limit owner prior rom s))
       (and (not commit) (s260-opening-model-alignment (1+ tick) limit owner next rom model))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-tick-has-receiver-room s260-no-published-byte-excludes-clear
       (:instance s260-copy-rx-window (left (- 1872 tick)) (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
       (:instance s260-one-opening-clock-from-the-source (fixed (s260-source-configuration)))
       (:instance stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit (fixed (s260-source-configuration)))
       s260-reference-enqueues-no-bytes-before-commit)
    :in-theory (union-theories '(s260-opening-model-alignment s260-core-matches-running-model s260-same-service-state
          s260-same-command-contact (:e s260-original-name-p) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-opening-model-next-pin
 (b* ((fixed (s260-source-configuration)) ((mv next & &) (s260-instrumented-rise prior p fixed))
      ((mv model & commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                (natp tick) (< tick 1048) (unsigned-byte-p 7 limit) (s260-opening-model-alignment tick limit owner prior rom s))
    (and (not commit) (s260-opening-model-alignment (1+ tick) limit owner next rom model))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-opening-model-next-clock (rx (cadr p))))
   :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))
(defun s260-opening-model-induction (pins prior s edge tick rom)
 (if (endp pins) (list prior s edge tick)
  (b* (((mv next & &) (s260-instrumented-rise prior (car pins) (s260-source-configuration)))
       ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
    (s260-opening-model-induction (cdr pins) next model (1+ (nfix edge)) (1+ (nfix tick)) rom))))
(defthmd s260-opening-model-whole-prefix
 (implies (and (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (unsigned-byte-p 7 limit)
      (natp tick) (<= (+ tick (len pins)) 1048) (s260-opening-model-alignment tick limit owner prior rom s))
   (s260-opening-model-alignment (+ tick (len pins)) limit owner (s260-state-after-pins pins prior (s260-source-configuration))
         rom (s260-reference-after-pins pins edge rom s)))
 :hints (("Goal" :induct (s260-opening-model-induction pins prior s edge tick rom)
    :in-theory (union-theories '(s260-opening-model-induction s260-state-after-pins s260-reference-after-pins
         acl2::tp-pins-p s260-released-inputs-p endp atom len) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-opening-model-next-pin (p (car pins))) (:instance s260-opening-index-bounds (k (len (cdr pins)))))
    :expand ((s260-state-after-pins pins prior (s260-source-configuration)) (s260-reference-after-pins pins edge rom s) (len pins)
       (acl2::tp-pins-p pins) (s260-released-inputs-p pins))
    :in-theory (union-theories '(nfix natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((s260-state-after-pins pins prior (s260-source-configuration)) (s260-reference-after-pins pins edge rom s) (len pins))
     :in-theory (union-theories '(endp atom natp unicity-of-0 commutativity-of-+ fix) (theory 'minimal-theory)))))
(defthmd s260-opening-actual-model-from-first-step
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (acl2::tp-pins-p segment) (s260-released-inputs-p segment) (<= (len segment) 1048))
  (s260-opening-model-alignment (len segment) (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (1+ (len history))
     (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) rom (s260-reference-after-pins segment (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-step-establishes-actual-model-agreement s260-complete-receiver-lead-at-launch
     stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count s260-first-command-token-fits
     (:instance s260-opening-model-whole-prefix (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (tick 0) (edge (1+ (1+ (len history)))) (owner (1+ (len history))) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
   :in-theory (union-theories '(s260-opening-model-alignment s260-opening-cursor-at-zero (:e binary-+) (:e unary--) (:e natp)
       unicity-of-0 fix (:type-prescription len)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-at-every-prefix-through-clock-1048-the-running-model-and-source-have-the-same-current-plan-index-and-age
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (owner (1+ (len history))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
      (state-now (s260-state-after-pins segment launched fixed))
      (model-now (s260-reference-after-pins segment (1+ owner) rom running)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
     (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment) (s260-released-inputs-p segment)
     (<= (len segment) 1048))
   (and (acl2::m5d-engine-valid rom model-now)
      (equal (acl2::m5d-logical-cursor (s260-saved-cursor state-now fixed)) (acl2::m5d-reference-cursor model-now))
      (equal (acl2::tp-get :owner model-now) owner) (not (acl2::tp-get :tx model-now)))))
 :hints (("Goal" :use (s260-opening-actual-model-from-first-step) :in-theory (union-theories '(s260-opening-model-alignment
       s260-core-matches-running-model eql) (theory 'minimal-theory)))) :rule-classes nil)
