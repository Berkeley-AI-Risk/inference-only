(in-package "SV")

(include-book "source-step-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-selected-unit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s260-opening-cursor (tick limit)
 (let* ((slot (ash (nfix tick) -3)) (age (loghead 3 tick))
        (pc (cond ((zp slot) 0) ((<= slot 64) 1) ((eql slot 65) 2) ((<= slot 129) 3) ((eql slot 130) 4) (t 5)))
        (i (case pc (1 (1- slot)) (3 (- slot 66)) (otherwise 0))))
    (list 1 0 pc age i 0 0 0 0 limit)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-opening-clock-equations
 (implies (and (unsigned-byte-p 11 tick) (< tick 1048) (unsigned-byte-p 7 limit))
    (let* ((s (s260-opening-cursor tick limit)) (row (s14-progress-row s 91))
           (op (car (s14-progress-decode (nth 2 s) 0))))
      (and (s14-progress-domain s) (member-equal op '(0 1 6)) (equal (nth 4 (car row)) 0)
           (equal (cadr row) (s260-opening-cursor (1+ tick) limit)))))
 :rule-classes nil)

(defthmd s260-cursor-decode-observables
 (let ((s (s260-port-values (s260-cursor-outputs t) pre)) (coords (s260-port-values (s260-decode-inputs) pre)))
  (and (equal (nth 2 s) (car coords)) (equal (nth 8 s) (cadr coords))
       (equal (car (s260-port-values (s260-decode-outputs) pre)) (s260-core-pin "op" pre))))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthmd s260-opening-position-is-zero
 (equal (nth 8 (s260-opening-cursor tick limit)) 0)
 :hints (("Goal" :in-theory (enable s260-opening-cursor))))
(defthmd s260-opening-opcodes-need-no-handshake
 (implies (member-equal (s260-core-pin "op" pre) '(0 1 6)) (s260-required-unit-ready-p pre))
 :hints (("Goal" :in-theory (enable s260-required-unit-ready-p member-equal))))
(defthmd s260-one-opening-clock-from-the-source
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-service-rise prior p fixed)) (state0 (s260-saved-cursor prior fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 11 tick) (< tick 1048) (unsigned-byte-p 7 limit)
                (equal state0 (s260-opening-cursor tick limit)) (equal (s260-pin "clear" pre) 0))
      (and (equal (s260-saved-cursor next fixed) (s260-opening-cursor (1+ tick) limit))
           (equal (s260-core-pin "done" pre) 0) (s260-compute-edge-permitted-p pre))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-opening-clock-equations
      (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-service-decode-is-the-progress-decode (pins (list 1 rx)))
      (:instance s260-cursor-decode-observables (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-selected-unit-suffices-for-program-progress (pins (list 1 rx)))
      (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-row-control-and-fault-flags (pins (list 1 rx))))
   :in-theory (union-theories '(s260-opening-opcodes-need-no-handshake s260-opening-position-is-zero s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p)
          car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-released-before-clear-p (pins prior fixed)
 (if (endp pins) t
   (b* ((p (car pins)) ((mv next pre &) (s260-service-rise prior p fixed)))
     (and (equal (car p) 1) (bitp (cadr p)) (equal (s260-pin "clear" pre) 0)
          (s260-released-before-clear-p (cdr pins) next fixed)))))
(defun s260-opening-induct (pins prior fixed tick)
 (if (endp pins) (list prior fixed tick)
   (b* (((mv next & &) (s260-service-rise prior (car pins) fixed)))
      (s260-opening-induct (cdr pins) next fixed (1+ (nfix tick))))))
(defthmd s260-opening-index-bounds
 (implies (and (natp tick) (natp k) (<= (+ tick (+ 1 k)) 1048))
    (and (natp (1+ tick)) (< tick 1048) (unsigned-byte-p 11 tick)
         (equal (+ (1+ tick) k) (+ tick (+ 1 k))))))
(defthmd s260-released-pin-opening-step
 (b* (((mv next pre &) (s260-service-rise prior p fixed)))
   (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
       (natp tick) (< tick 1048) (unsigned-byte-p 7 limit)
       (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit)) (equal (s260-pin "clear" pre) 0))
    (and (equal (s260-saved-cursor next fixed) (s260-opening-cursor (1+ tick) limit))
         (equal (s260-core-pin "done" pre) 0) (s260-compute-edge-permitted-p pre))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-one-opening-clock-from-the-source (rx (cadr p))))
     :in-theory (e/d (unsigned-byte-p integer-range-p natp)
          (s260-service-rise s260-pin s260-core-pin s260-saved-cursor s260-opening-cursor s260-compute-edge-permitted-p)))))
(defthmd s260-opening-segment-without-handshake-hypotheses
 (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
          (natp tick) (<= (+ tick (len pins)) 1048) (unsigned-byte-p 7 limit)
          (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit)))
     (and (equal (s260-saved-cursor (s260-state-after-pins pins prior fixed) fixed) (s260-opening-cursor (+ tick (len pins)) limit))
          (s260-compute-segment-p pins prior fixed)))
 :hints (("Goal" :induct (s260-opening-induct pins prior fixed tick)
       :in-theory (union-theories '(s260-opening-induct s260-released-before-clear-p acl2::tp-pins-p s260-compute-segment-p
            s260-state-after-pins s260-same-service-state len endp atom) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance s260-released-pin-opening-step (p (car pins))) (:instance s260-opening-index-bounds (k (len (cdr pins)))))
     :expand ((acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (s260-state-after-pins pins prior fixed)
              (s260-compute-segment-p pins prior fixed) (len pins))
     :in-theory (union-theories '(s260-same-service-state nfix natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
    ("Subgoal *1/1" :expand ((s260-compute-segment-p pins prior fixed) (s260-state-after-pins pins prior fixed) (len pins))
      :in-theory (union-theories '(endp atom natp unicity-of-0 commutativity-of-+ fix) (theory 'minimal-theory)))))

; Conservative minimum clocks before the receiver may expose a byte.
; In DATA, the current bit, the remaining data bits and the stop bit must finish.
(defund s260-uart-lead (s)
 (b* (((list phase count idx & & & valid &) s))
   (if (eql valid 1) 0
       (case phase (2 (min 1872 (+ 1 (loghead 8 (4vec->lower count)) (* 234 (- 8 (loghead 3 (4vec->lower idx)))))))
              (3 (1+ (loghead 8 (4vec->lower count)))) (otherwise 1872)))))
(defund s260-uart-valid-after-stop-p (s)
 (or (not (equal (nth 6 s) 1)) (equal (nth 0 s) 0)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-receiver-byte-spacing
 (let ((s (list phase count idx shift meta sync valid byte)))
  (implies (and (s14-rx-widths s) (bitp pin) (bitp rst))
    (let ((next (s14-rx-next s pin rst))) (and (s260-uart-valid-after-stop-p next)
         (implies (equal rst 1) (<= (1- (s260-uart-lead s)) (s260-uart-lead next)))
         (implies (and (equal rst 1) (equal phase 0)) (equal (s260-uart-lead next) 1872))
         (implies (< 0 (s260-uart-lead s)) (equal valid 0))))))
 :rule-classes nil)
(defthmd s260-spacing-for-a-typed-receiver
 (let ((next (s14-rx-next s pin rst)))
  (implies (and (s14-rxp s) (bitp pin) (bitp rst))
   (and (s260-uart-valid-after-stop-p next)
        (implies (equal rst 1) (<= (1- (s260-uart-lead s)) (s260-uart-lead next)))
        (implies (and (equal rst 1) (equal (nth 0 s) 0)) (equal (s260-uart-lead next) 1872))
        (implies (< 0 (s260-uart-lead s)) (equal (nth 6 s) 0)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-receiver-byte-spacing (phase (nth 0 s)) (count (nth 1 s)) (idx (nth 2 s))
          (shift (nth 3 s)) (meta (nth 4 s)) (sync (nth 5 s)) (valid (nth 6 s)) (byte (nth 7 s))))
     :in-theory (union-theories '(s14-rxp s14-canonical-rx) (theory 'minimal-theory)))))
(defthmd s260-physical-rx-step-on-release
 (b* ((p (list 1 rx)) ((mv next & &) (s260-service-rise prior p fixed)))
  (implies (bitp rx)
      (equal (s260-rx-reg-state next fixed) (s14-rx-next (s260-rx-reg-state prior fixed) rx 1))))
 :hints (("Goal" :use ((:instance s260-source-rx-rising-edge (pins (list 1 rx))) (:instance s260-rx-carry (pins (list 1 rx))))
   :in-theory (union-theories '(car-cons cdr-cons (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-source-uart-on-binary-clock
 (b* (((mv next & &) (s260-instrumented-rise prior p fixed)) (s (s260-rx-reg-state prior fixed)) (new (s260-rx-reg-state next fixed)))
  (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p)) (s14-rxp s))
     (and (s14-rxp new) (s260-uart-valid-after-stop-p new)
          (implies (eql (car p) 1) (<= (1- (s260-uart-lead s)) (s260-uart-lead new))))))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair s260-reset-includes-rx-state
        (:instance s260-spacing-for-a-typed-receiver (s (s260-rx-reg-state prior fixed)) (pin (cadr p)) (rst 1))
        (:instance s14-rx-step-correspondence (s (s260-rx-reg-state prior fixed)) (pin (cadr p)) (reset 1))
        (:instance s260-reset-saves-receiver (rx (cadr p))) (:instance s260-physical-rx-step-on-release (rx (cadr p))))
    :in-theory (union-theories '(s260-same-service-state (:e bitp) (:e s260-uart-valid-after-stop-p) (:e s260-rx-after-reset)) (theory 'minimal-theory)))))

(defthmd s260-valid-byte-follows-stop-after-history
 (let ((s (s260-rx-reg-state prior fixed)) (final (s260-rx-reg-state (s260-state-after-pins pins prior fixed) fixed)))
  (implies (and (acl2::tp-pins-p pins) (s14-rxp s) (s260-uart-valid-after-stop-p s))
     (and (s14-rxp final) (s260-uart-valid-after-stop-p final))))
 :hints (("Goal" :induct (s260-state-after-pins pins prior fixed) :in-theory (union-theories '(s260-state-after-pins acl2::tp-pins-p endp atom) (theory 'minimal-theory)))
         ("Subgoal *1/2" :use ((:instance s260-source-uart-on-binary-clock (p (car pins))))
          :expand ((s260-state-after-pins pins prior fixed) (acl2::tp-pins-p pins))
          :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
(defthmd s260-valid-after-stop-from-arbitrary-powerup
 (let ((regs (s260-rx-reg-state (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (s260-source-configuration))))
   (implies (acl2::tp-pins-p history) (and (s14-rxp regs) (s260-uart-valid-after-stop-p regs))))
 :hints (("Goal" :use ((:instance s260-valid-byte-follows-stop-after-history (pins history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)))
          (:instance s260-reset-saves-receiver (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1) (fixed (s260-source-configuration)))
          s260-reset-includes-rx-state)
     :in-theory (union-theories '(s260-same-service-state s260-post-reset-state (:e s260-uart-valid-after-stop-p) (:e s260-rx-after-reset)) (theory 'minimal-theory)))))
(defthmd s260-received-byte-to-launch
 (implies (eql (nth 1 (s260-nonrunning-actions s)) 1) (nth 6 (acl2::tp-get :rx s)))
 :hints (("Goal" :use (s260-nonrunning-facts-at-launch)
     :in-theory (union-theories '(s260-nonrunning-frame s260-no-byte-keeps-prefix mv-nth (:e zp) car-cons (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-registers-in-saved-front
 (equal (car (s260-saved-front prior fixed)) (s260-rx-reg-state prior fixed))
 :hints (("Goal" :in-theory (enable s260-saved-front s260-rx-reg-state))))
(defthmd s260-receiver-valid-index
 (equal (nth 6 regs) (caddr (cddddr regs)))
 :hints (("Goal" :expand ((nth 6 regs) (nth 5 (cdr regs)) (nth 4 (cddr regs)) (nth 3 (cdddr regs)) (nth 2 (cddddr regs)) (nth 1 (cdr (cddddr regs))) (nth 0 (cddr (cddddr regs)))))
         ))
(defthmd s260-reference-byte-requires-valid-register
 (implies (nth 6 (s14-rx-decode regs)) (equal (nth 6 regs) 1))
 :hints (("Goal" :in-theory (union-theories '(s260-receiver-valid-index s14-rx-decode nth (:e binary-+) (:e zp) (:e eql) eql car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-command-agreement-includes-receiver
 (implies (s260-command-invariant prior fixed s g)
   (equal (s14-rx-decode (s260-rx-reg-state prior fixed)) (acl2::tp-get :rx s)))
 :hints (("Goal"
          :in-theory (union-theories '(s260-command-invariant s14-front-view s260-nonrunning-view s260-registers-in-saved-front car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-freshly-launched-receiver
 (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)) (regs (s260-rx-reg-state prior fixed)) (new (s260-rx-reg-state next fixed)))
  (implies (and (bitp rx) (s14-rxp regs) (s260-uart-valid-after-stop-p regs) (s260-command-invariant prior fixed s g)
                (eql (nth 1 (s260-nonrunning-actions s)) 1))
       (and (s14-rxp new) (equal (s260-uart-lead new) 1872))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-command-agreement-includes-receiver s260-received-byte-to-launch s260-physical-rx-step-on-release
        (:instance s260-reference-byte-requires-valid-register (regs (s260-rx-reg-state prior fixed)))
        (:instance s14-rx-step-correspondence (s (s260-rx-reg-state prior fixed)) (pin rx) (reset 1))
        (:instance s260-spacing-for-a-typed-receiver (s (s260-rx-reg-state prior fixed)) (pin rx) (rst 1)))
      :in-theory (union-theories '(s260-same-service-state s260-uart-valid-after-stop-p (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-valid-in-parser-env
 (equal (svex-env-lookup "rx_valid" (s14-front-env f i)) (4vec-fix (nth 6 (car f))))
 :hints (("Goal" :in-theory (enable s14-front-env s14-parser-env svex-env-lookup))))
(defthmd s260-no-byte-no-clear
 (implies (equal (nth 6 (car f)) 0) (equal (car (s14-clear-step f i)) 0))
 :hints (("Goal" :use ((:instance s260-normalize-tape-preserves-value (x *s14-clear-eq*) (env (s14-front-env f i)) (bindings '(("rx_valid" . 0)))))
  :in-theory (union-theories '(s14-clear-step s260-valid-in-parser-env s260-binding-agrees-p
        (:e s260-normalize-tape) (:e 4vec-fix) (:e svar-p) (:e consp) (:e integerp) (:e car) (:e cdr)
        (:e s260-binding-agrees-p) s260-integer-svex-eval return-last car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-no-valid-rx-means-no-clear
 (b* ((p (list 1 rx)) ((mv & pre &) (s260-service-rise prior p fixed)))
  (implies (and (bitp rx) (equal (nth 6 (s260-rx-reg-state prior fixed)) 0)) (equal (s260-pin "clear" pre) 0)))
 :hints (("Goal" :use ((:instance s260-carry-front (pins (list 1 rx))) (:instance s260-actual-front-step (pins (list 1 rx)))
         (:instance s260-no-byte-no-clear (f (s260-front-sample (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                    (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
     :in-theory (union-theories '(s260-registers-in-saved-front (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-released-inputs-p (pins)
 (if (endp pins) t (and (equal (caar pins) 1) (s260-released-inputs-p (cdr pins)))))
(defthmd s260-wait-before-next-byte-on-one-edge
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (regs (s260-rx-reg-state prior fixed)) (new (s260-rx-reg-state next fixed)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s14-rxp regs)
                (< 0 (s260-uart-lead regs)))
       (and (s14-rxp new) (<= (1- (s260-uart-lead regs)) (s260-uart-lead new)) (equal (s260-pin "clear" pre) 0))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair s260-source-uart-on-binary-clock (:instance s260-no-valid-rx-means-no-clear (rx (cadr p)))
       (:instance s260-spacing-for-a-typed-receiver (s (s260-rx-reg-state prior fixed)) (rst 1) (pin (cadr p))))
    :in-theory (union-theories '(s260-same-service-state (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-lead-sufficient-for-tail
 (implies (and (natp k) (<= (1+ k) lead) (<= (1- lead) new)) (and (< 0 lead) (<= k new))))
(defthmd s260-enough-time-before-next-byte
 (implies (and (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
          (s14-rxp (s260-rx-reg-state prior fixed)) (<= (len pins) (s260-uart-lead (s260-rx-reg-state prior fixed))))
    (s260-released-before-clear-p pins prior fixed))
 :hints (("Goal" :induct (s260-state-after-pins pins prior fixed)
       :in-theory (union-theories '(s260-same-service-state s260-state-after-pins s260-released-before-clear-p acl2::tp-pins-p s260-released-inputs-p len endp atom) (theory 'minimal-theory)))
      ("Subgoal *1/2" :use ((:instance s260-wait-before-next-byte-on-one-edge (p (car pins)))
             (:instance s260-lead-sufficient-for-tail (k (len (cdr pins))) (lead (s260-uart-lead (s260-rx-reg-state prior fixed)))
                  (new (s260-uart-lead (s260-rx-reg-state (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)))))
       :expand ((acl2::tp-pins-p pins) (s260-released-inputs-p pins) (s260-released-before-clear-p pins prior fixed) (len pins))
       :in-theory (union-theories '(s260-same-service-state (:type-prescription len) natp endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-receiver-lead-after-first-launch
 (let ((new (s260-rx-reg-state (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx))
     (and (s14-rxp new) (equal (s260-uart-lead new) 1872))))
 :hints (("Goal" :use (s260-first-launch-context-from-reset s260-valid-after-stop-from-arbitrary-powerup
       (:instance s260-freshly-launched-receiver (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil))))
       :in-theory (theory 'minimal-theory))))
(defthmd s260-opening-cursor-at-zero
 (equal (s260-opening-cursor 0 limit) (list 1 0 0 0 0 0 0 0 0 limit))
 :hints (("Goal" :in-theory (enable s260-opening-cursor))))
(defthm stories260k-rtl-first-1048-compute-clocks-follow-the-reference-schedule-for-arbitrary-rx
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (n (len (acl2::tp-get :tape ref))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv next & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref))
       (final (s260-saved-cursor (s260-state-after-pins segment launched fixed) fixed))
       (finish (acl2::m5d-logical-cursor final)) (clocks (len segment)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                (acl2::tp-pins-p segment) (s260-released-inputs-p segment) (<= clocks 1048))
      (and (s260-compute-segment-p segment launched fixed)
           (equal final (s260-opening-cursor clocks (1- n)))
           (equal finish (s260-program-after-clocks clocks (s260-reference-coordinate next)))
           (equal (acl2::m5d-clock-budget finish) (- (+ 284832 (* 2656040 n) (* 6080 n (1- n))) clocks)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-receiver-lead-after-first-launch s260-first-launch-context-from-reset
          stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
          stories260k-rtl-compute-clocks-after-the-first-step-follow-its-reference-plan
          (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
          (:instance s260-last-position-width (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
          (:instance s260-enough-time-before-next-byte (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
          (:instance s260-opening-segment-without-handshake-hypotheses (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
                      (fixed (s260-source-configuration)) (tick 0) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
       :in-theory (union-theories '(s260-command-invariant s260-opening-cursor-at-zero posp natp (:e natp) (:type-prescription len)
                    (:e <) unicity-of-0 fix) (theory 'minimal-theory)))) :rule-classes nil)
