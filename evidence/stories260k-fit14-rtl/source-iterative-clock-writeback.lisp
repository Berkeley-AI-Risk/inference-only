(in-package "SV")

(include-book "source-iterative-response-wires" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-typed-idle-unit (engine cold)
 (if (eq engine :root)
     (and (equal cold (s14-root-cold (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 6 cold) (nth 7 cold)))
          (s14-root-idle-inputsp (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 6 cold) (nth 7 cold) 0))
   (and (equal cold (s14-div-cold (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 5 cold) (nth 6 cold) (nth 7 cold) (nth 9 cold) (nth 10 cold)))
        (s14-div-idle-inputsp (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 5 cold) (nth 6 cold) (nth 7 cold) (nth 9 cold) (nth 10 cold) 0 0))))
(defund s260-legal-iterative-request (engine x d)
 (if (eq engine :root) (unsigned-byte-p 45 x)
     (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))))
(defund s260-slot-registers-at-age (engine age x d cold)
 (if (eq engine :root) (s14-root-slot-state age x cold) (s14-div-slot-state age x d cold)))
(defthmd s260-idle-unit-and-legal-request-satisfy-the-slot-hypotheses
 (implies (and (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d))
  (if (eq engine :root)
   (and (equal (s14-root-cold (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 6 cold) (nth 7 cold)) cold)
        (s14-root-idle-inputsp (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 6 cold) (nth 7 cold) x))
   (and (equal (s14-div-cold (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 5 cold) (nth 6 cold) (nth 7 cold) (nth 9 cold) (nth 10 cold)) cold)
        (s14-div-idle-inputsp (nth 1 cold) (nth 2 cold) (nth 3 cold) (nth 4 cold) (nth 5 cold) (nth 6 cold) (nth 7 cold) (nth 9 cold) (nth 10 cold) x d) (posp d))))
 :hints (("Goal" :in-theory (e/d (s260-typed-idle-unit s260-legal-iterative-request s14-root-idle-inputsp s14-div-idle-inputsp)
                                 (s14-div-cold s14-root-cold s14-div-wordsp s14-root-wordsp nth unsigned-byte-p)))))
(defthmd s260-scheduled-state-before-first-clock
 (equal (s260-slot-registers-at-age engine 0 x d cold) cold)
 :hints (("Goal" :in-theory (enable s260-slot-registers-at-age s14-root-slot-state s14-div-slot-state))))
(defthmd s260-typed-slot-state-has-a-ready-request-and-a-successor
 (implies (and (unsigned-byte-p 7 age) (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d))
  (equal (s260-slot-edge engine age x d (s260-slot-registers-at-age engine age x d cold))
         (cons (if (<= age 2) 1 0) (s260-slot-registers-at-age engine (1+ age) x d cold))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
    :use (s260-idle-unit-and-legal-request-satisfy-the-slot-hypotheses
        (:instance s14-root-fitted-clock-at-every-slot-age (rad x) (iter (nth 1 cold)) (shift (nth 2 cold)) (remn (nth 3 cold)) (root (nth 4 cold)) (value (nth 6 cold)) (fault (nth 7 cold)))
        (:instance s14-div-fitted-clock-at-every-slot-age (iter (nth 1 cold)) (neg (nth 2 cold)) (zero (nth 3 cold)) (divisor (nth 4 cold)) (shift (nth 5 cold)) (q (nth 6 cold)) (remn (nth 7 cold)) (value (nth 9 cold)) (fault (nth 10 cold))))
    :in-theory (union-theories '(s260-slot-edge s260-slot-registers-at-age unsigned-byte-p integer-range-p natp
          (:e expt) (:e <) eq eql) (theory 'minimal-theory)))))

(defund s260-iterative-reference-result (engine x d)
 (if (eq engine :root) (acl2::tp-value :isqrt (list (list :immediate x)))
     (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
(defthmd s260-divider-signed-answer-fits-physical-lanes
 (unsigned-byte-p 64 (s14-div-signed-result x d ds))
 :hints (("Goal" :in-theory (e/d (s14-div-signed-result acl2::rmq-div-rounded) (unsigned-byte-p loghead)))))
(defthmd s260-square-root-terminal-fields-have-physical-widths
 (implies (unsigned-byte-p 45 x) (s14-root-wordsp (s14-root-digits 23 x)))
 :hints (("Goal" :use ((:instance s14-root-invariant-at-every-digit (i 23) (rad x)))
   :in-theory (e/d (s14-root-wordsp s14-root-invariant s14-root-shift)
                   (s14-root-digits s14-root-correct-p loghead unsigned-byte-p s14-root-prefix)))))
(defthmd s260-positive-divider-terminal-fields-have-physical-widths
 (implies (and (unsigned-byte-p 64 d) (posp d))
    (s14-div-wordsp (s14-div-digits 64 (s14-div-magnitude x) d)))
 :hints (("Goal" :use ((:instance s14-div-invariant-at-every-digit (i 64) (m (s14-div-magnitude x))))
   :in-theory (e/d (s14-div-wordsp s14-div-invariant s14-div-shift s14-div-magnitude)
                   (s14-div-digits s14-div-correct-p s14-div-prefix loghead unsigned-byte-p logext)))))
(defthmd s260-terminal-register-widths
 (b* ((st (s260-slot-registers-at-age engine 127 x d cold)))
 (implies (s260-legal-iterative-request engine x d)
   (if (eq engine :root) (unsigned-byte-p 23 (nth 6 st)) (unsigned-byte-p 64 (nth 9 st)))))
 :hints (("Goal" :use (s260-square-root-terminal-fields-have-physical-widths
        (:instance s260-divider-signed-answer-fits-physical-lanes (ds (s14-div-digits 64 (s14-div-magnitude x) d))))
    :in-theory (union-theories '(s260-slot-registers-at-age s260-legal-iterative-request s14-root-slot-state s14-div-slot-state
      s14-root-answer s14-div-answer s14-root-wordsp s260-run-nth-cons (:e eql) (:e equal) (:e <) (:e binary-+) (:e zp) eq eql
      car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-slot-registers-hold-the-reference-on-retirement
 (b* ((st (s260-slot-registers-at-age engine 127 x d cold)))
 (implies (and (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d))
   (if (eq engine :root)
      (and (equal (nth 5 st) 1) (equal (nth 7 st) 0) (equal (nth 6 st) (s260-iterative-reference-result engine x d)))
      (and (equal (nth 8 st) 1) (equal (nth 10 st) 0) (equal (logext 64 (nth 9 st)) (s260-iterative-reference-result engine x d))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
      :use (s260-idle-unit-and-legal-request-satisfy-the-slot-hypotheses
        (:instance s14-root-every-physical-prefix-of-the-slot (edges 127) (age 0) (rad x) (iter (nth 1 cold)) (shift (nth 2 cold)) (remn (nth 3 cold)) (root (nth 4 cold)) (value (nth 6 cold)) (fault (nth 7 cold)))
        (:instance s14-root-returns-m1-before-consume-and-retires-on-the-last-clock (rad x) (iter (nth 1 cold)) (shift (nth 2 cold)) (remn (nth 3 cold)) (root (nth 4 cold)) (value (nth 6 cold)) (fault (nth 7 cold)))
        (:instance s14-div-every-physical-prefix-of-the-slot (edges 127) (age 0) (iter (nth 1 cold)) (neg (nth 2 cold)) (zero (nth 3 cold)) (divisor (nth 4 cold)) (shift (nth 5 cold)) (q (nth 6 cold)) (remn (nth 7 cold)) (value (nth 9 cold)) (fault (nth 10 cold)))
        (:instance s14-divider-returns-the-rounded-m1-integer-or-zero-divisor-fault (iter (nth 1 cold)) (neg (nth 2 cold)) (zero (nth 3 cold)) (divisor (nth 4 cold)) (shift (nth 5 cold)) (q (nth 6 cold)) (remn (nth 7 cold)) (value (nth 9 cold)) (fault (nth 10 cold))))
      :expand ((s14-root-slot-state 0 x cold) (s14-div-slot-state 0 x d cold))
      :in-theory (union-theories '(s260-slot-registers-at-age s260-iterative-reference-result eq eql posp
              (:e binary-+) (:e <) (:e natp) (:e equal) (:e integerp))
              (theory 'minimal-theory)))))

(defthmd s260-retired-unit-registers-are-typed-idle-for-the-next-instruction
 (implies (s260-legal-iterative-request engine x d)
    (s260-typed-idle-unit engine (s260-slot-registers-at-age engine 128 x d cold)))
 :hints (("Goal" :cases ((eq engine :root) (logbitp 63 x)) :do-not '(preprocess)
     :use (s260-positive-divider-terminal-fields-have-physical-widths s260-square-root-terminal-fields-have-physical-widths)
     :in-theory (union-theories '(s260-legal-iterative-request s260-typed-idle-unit s260-slot-registers-at-age s14-root-slot-state
       s14-div-slot-state s14-root-answer s14-div-answer s14-root-cold s14-div-cold s14-root-idle-inputsp s14-div-idle-inputsp
       s14-root-wordsp s14-div-wordsp s260-run-nth-cons (:e equal) (:e eql) (:e <) (:e unsigned-byte-p) (:e bitp)
       (:e integerp) (:e binary-+) (:e zp) eq eql posp car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-responsive-engine-register-fields
 (b* ((regs (s260-port-values (s260-engine-all-paths engine) sample)))
  (implies (member-eq engine '(:root :divider))
   (and (equal (s260-engine-pin engine "response_valid_o" sample) (nth (if (eq engine :root) 5 8) regs))
        (equal (s260-engine-pin engine "response_result_o" sample) (nth (if (eq engine :root) 6 9) regs))
        (equal (s260-engine-pin engine "response_fault_o" sample) (nth (if (eq engine :root) 7 10) regs)))))
 :hints (("Goal" :cases ((eq engine :root)) :in-theory (enable s260-engine-pin s260-port-values s260-engine-all-paths s260-arithmetic-prefix))))
(defthmd s260-numerical-writeback-after-sign-decoding
 (and (implies (unsigned-byte-p 23 word) (equal (loghead 64 word) word))
      (implies (unsigned-byte-p 64 word) (equal (loghead 64 (logext 64 word)) word)))
 :hints (("Goal" :in-theory (e/d () (loghead logext unsigned-byte-p)))))
(defthmd s260-typed-slot-response-at-consumption
 (b* ((pins (list 1 rx)) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (res (s260-engine-pin engine "response_result_o" sample)))
  (implies (and (member-eq engine '(:root :divider)) (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d)
                (equal (s260-saved-engine engine prior fixed) (s260-slot-registers-at-age engine 127 x d cold)))
    (and (equal (s260-engine-pin engine "response_valid_o" sample) 1)
         (equal (s260-engine-pin engine "response_fault_o" sample) 0)
         (unsigned-byte-p (if (eq engine :root) 23 64) res)
         (equal res (loghead 64 (s260-iterative-reference-result engine x d))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
  :use (s260-slot-registers-hold-the-reference-on-retirement s260-terminal-register-widths
       (:instance s260-numerical-writeback-after-sign-decoding (word (nth 6 (s260-slot-registers-at-age engine 127 x d cold))))
       (:instance s260-numerical-writeback-after-sign-decoding (word (nth 9 (s260-slot-registers-at-age engine 127 x d cold))))
       (:instance s260-responsive-engine-register-fields (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
       (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx))))
   :in-theory (union-theories '(eq eql (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-ready-and-next-registers-on-a-scheduled-unit-clock
 (b* ((pins (list 1 rx)) ((mv next sample &) (s260-instrumented-rise prior pins fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 7 age) (member-eq engine '(:root :divider))
        (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d)
        (equal (s260-saved-engine engine prior fixed) (s260-slot-registers-at-age engine age x d cold))
        (s260-slot-sample-p engine age x d sample))
    (and (equal (s260-engine-pin engine "request_ready_o" sample) (if (<= age 2) 1 0))
         (equal (s260-saved-engine engine next fixed) (s260-slot-registers-at-age engine (1+ age) x d cold)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-typed-slot-state-has-a-ready-request-and-a-successor
          (:instance s260-source-unit-step-in-the-slot (pins (list 1 rx))))
    :in-theory (union-theories '(cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-slot-samples-identify-the-iterative-core-strobes
 (b* ((pins (list 1 rx)) (snap (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (orig (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (unsigned-byte-p 7 age) (member-eq engine '(:root :divider)) (s260-slot-sample-p engine age x d snap))
      (and (equal (s260-core-pin "op" orig) (s260-engine-op engine))
           (equal (s260-core-pin "issue" orig) (if (equal age 2) 1 0))
           (equal (s260-core-pin "store" orig) (if (equal age 127) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
   :use ((:instance s260-handshake-and-result-are-original-observations (pins (list 1 rx)))
    (:instance s260-issue-and-store-are-timed-independently-of-the-unit-responses (pins (list 1 rx)) (op (s260-engine-op engine)))
    (:instance s260-slot-contact-values (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-slot-sample-p s260-engine-op (:e s260-encoded-store-age) (:e unsigned-byte-p) eq eql
                   cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-core-accepts-the-active-units-own-healthy-handshake
 (b* ((pins (list 1 rx)) (snap (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (orig (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (member-eq engine '(:root :divider)) (equal (s260-core-pin "op" orig) (s260-engine-op engine))
      (or (equal (s260-core-pin "issue" orig) 0) (equal (s260-engine-pin engine "request_ready_o" snap) 1))
      (or (equal (s260-core-pin "store" orig) 0) (and (equal (s260-engine-pin engine "response_valid_o" snap) 1)
                                                      (equal (s260-engine-pin engine "response_fault_o" snap) 0))))
     (s260-required-unit-ready-p orig)))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
  :use ((:instance s260-handshake-and-result-are-original-observations (pins (list 1 rx)))
        (:instance s260-source-unit-status-wires-on-the-low-phase (pins (list 1 rx))))
  :in-theory (union-theories '(s260-required-unit-ready-p s260-engine-op member-equal eq eql
                 (:e member-equal) (:e equal) endp atom (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-a-scheduled-iterative-clock-is-fault-free-and-writes-the-reference-answer-on-the-last-edge
 (b* ((pins (list 1 rx)) ((mv next sample &) (s260-instrumented-rise prior pins fixed)) (orig (mv-nth 1 (s260-service-rise prior pins fixed))))
  (implies (and (bitp rx) (equal (s260-pin "clear" orig) 0) (unsigned-byte-p 7 age) (member-eq engine '(:root :divider))
        (s260-typed-idle-unit engine cold) (s260-legal-iterative-request engine x d)
        (equal (s260-saved-engine engine prior fixed) (s260-slot-registers-at-age engine age x d cold))
        (s260-slot-sample-p engine age x d sample))
    (and (s260-compute-edge-permitted-p orig)
         (equal (s260-engine-pin engine "request_ready_o" sample) (if (<= age 2) 1 0))
         (equal (s260-saved-engine engine next fixed) (s260-slot-registers-at-age engine (1+ age) x d cold))
         (implies (equal age 127)
           (and (equal (s260-core-pin "store" orig) 1)
                (equal (s260-core-pin "result" orig) (loghead 64 (s260-iterative-reference-result engine x d)))
                (s260-typed-idle-unit engine (s260-saved-engine engine next fixed)))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 2) (equal age 127) (eq engine :root))
   :use (s260-ready-and-next-registers-on-a-scheduled-unit-clock s260-slot-samples-identify-the-iterative-core-strobes
         s260-core-accepts-the-active-units-own-healthy-handshake s260-typed-slot-response-at-consumption
         s260-retired-unit-registers-are-typed-idle-for-the-next-instruction
         stories260k-rtl-a-selected-divider-or-root-response-drives-the-writeback-bus-even-with-unknowns-on-the-other-inputs
         (:instance s260-selected-unit-suffices-for-program-progress (pins (list 1 rx))))
   :in-theory (union-theories '(s260-engine-op member-equal endp atom (:e car) (:e cdr) (:e consp) eq eql
                      (:e equal) (:e <) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
