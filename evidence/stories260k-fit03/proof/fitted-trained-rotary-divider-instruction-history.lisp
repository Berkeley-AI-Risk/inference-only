; Follow each rotary divider from its single original instruction entry through all 128 clocks and scalar writeback.
(in-package "SV")
(include-book "fitted-trained-rotary-instruction-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-rdiv-phase-p (pc i env)
 (and (ts-factor-clock-p pc i env)
   (cond ((equal i 2) (ts-rd-request-p pc env))
         ((equal i 66) (and (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)))
         ((and (< 2 i) (< i 66)) (ts-qn-running-p env))
         ((and (< 66 i) (< i 127)) (ts-qn-hold-p env))
         ((equal i 127) (ts-rd-retire-p pc env)) (t t))))
(local (fgl::def-fgl-thm ts-rdiv-four-opcodes
 (let ((pos (loghead 7 pos)))
   (and (equal (car (s14-progress-decode 26 pos)) 9)
        (equal (car (s14-progress-decode 27 pos)) 9)
        (equal (car (s14-progress-decode 34 pos)) 9)
        (equal (car (s14-progress-decode 35 pos)) 9))) :rule-classes nil))
(local (defthmd ts-rdiv-active
 (implies (and (member-equal pc *ts-rd-sites*) (unsigned-byte-p 7 pos))
   (ts-iter-model-active-p nil (ts-rwalk-point pc i row ell pos limit)))
 :hints (("Goal" :use ts-rdiv-four-opcodes
   :in-theory (union-theories '(ts-iter-model-active-p ts-rwalk-point member-equal acl2::loghead-identity nth car-cons cdr-cons
    (:e endp) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-domain
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (natp i) (< i 128))
   (and (equal (ts-ri-length pc) 128) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 i) (<= i 128)))
 :hints (("Goal" :in-theory (union-theories '(ts-ri-entry-p ts-rwalk-legal ts-rwalk-domain ts-ri-length ts-rwalk-slow natp unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rdiv-coordinate
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (natp i) (< i 128))
   (equal (ts-body-state (ts-mp-env-at i pins prior)) (ts-rwalk-point pc i row ell pos limit)))
 :hints (("Goal" :use (ts-rdiv-domain ts-ri-all-instruction-boundaries-are-the-original-rotary-time-slices
   (:instance ts-ri-every-rotary-instruction-entry-determines-the-registers-through-its-last-clock (n i)))
   :in-theory (union-theories '(ts-ri-entry-p ts-resreg-state-p ts-ri-layout ts-mp-env-at (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-rdiv-age-interval
 (implies (unsigned-byte-p 7 i)
  (and (implies (equal i 66) (equal (- i 3) 63))
       (implies (and (< 2 i) (<= i 66)) (and (not (< (- i 3) 0)) (< (- i 3) 64)))
       (implies (< 66 i) (not (< (- i 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-rdiv-body-contacts
 (implies (and (member-equal pc *ts-rd-sites*) (unsigned-byte-p 7 pos)
      (equal (ts-body-state env) (ts-rwalk-point pc i row ell pos limit)))
   (and (ts-iter-model-active-p nil (ts-body-state env)) (equal (nth 3 (ts-body-state env)) i)))
 :hints (("Goal" :use (ts-rdiv-active) :in-theory (union-theories '(ts-rwalk-point nth car-cons cdr-cons (:e zp) (:e endp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-current-phase
 (implies (and (member-equal pc *ts-rd-sites*) (unsigned-byte-p 7 i) (unsigned-byte-p 7 pos)
     (equal (ts-body-state env) (ts-rwalk-point pc i row ell pos limit))
     (ts-factor-clock-p pc i env) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))
   (ts-rdiv-phase-p pc i env))
 :hints (("Goal" :use (ts-rdiv-age-interval ts-rdiv-body-contacts)
    :in-theory (union-theories '(ts-rdiv-phase-p ts-rd-request-p ts-rd-retire-p ts-factor-clock-p ts-qn-running-p ts-qn-hold-p
     ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-div-safe-flags-p
     ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag ts-rwalk-point nth car-cons cdr-cons
     (:e member-equal) (:e endp) (:e zp) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-rdiv-phase-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-rdiv-domain ts-rdiv-coordinate ts-ri-the-original-entry-fixes-the-instruction-age-pair-and-position-on-every-clock
    (:instance ts-rdiv-current-phase (env (ts-mp-env-at i pins prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rdiv-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-rdiv-interval
 (implies (and (natp k) (natp n) (not (zp n)) (<= (+ k n) end) (<= start k) (integerp end) (integerp start))
  (and (< k end) (natp (1+ k)) (natp (1- n)) (<= start (1+ k)) (<= (+ (1+ k) (1- n)) end)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defthmd ts-rdiv-digits-at
 (implies (and (member-equal pc *ts-rd-sites*) (ts-ri-entry-p pc row ell pos limit pins prior) (natp k) (<= 3 k) (< k 66))
    (and (ts-qn-bits-p (nth k pins)) (ts-qn-running-p (ts-mp-env-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i k)))
   :in-theory (union-theories '(ts-rdiv-phase-p natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-digits-interval
 (implies (and (member-equal pc *ts-rd-sites*) (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (natp k) (<= 3 k) (<= (+ k n) 66))
   (ts-qn-running-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (union-theories '((:induction ts-fb-ticks) ts-qn-running-pins-p ts-fb-ticks zp natp endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-rdiv-digits-at (:instance ts-rdiv-interval (start 3) (end 66)))
    :expand ((ts-fb-ticks n k pins) (:free (a b st) (ts-qn-running-pins-p (cons a b) st)))
    :in-theory (union-theories '(ts-rdiv-next ts-mp-env-at ts-qn-bits-p ts-qn-env car-cons cdr-cons (:e consp) (:e endp) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-answer-at
 (implies (and (member-equal pc *ts-rd-sites*) (ts-ri-entry-p pc row ell pos limit pins prior) (natp k) (<= 67 k) (< k 127))
    (and (ts-qn-bits-p (nth k pins)) (ts-qn-hold-p (ts-mp-env-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i k)))
   :in-theory (union-theories '(ts-rdiv-phase-p natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-answer-interval
 (implies (and (member-equal pc *ts-rd-sites*) (ts-ri-entry-p pc row ell pos limit pins prior) (natp n) (natp k) (<= 67 k) (<= (+ k n) 127))
   (ts-qn-held-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (union-theories '((:induction ts-fb-ticks) ts-qn-held-pins-p ts-fb-ticks zp natp endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-rdiv-answer-at (:instance ts-rdiv-interval (start 67) (end 127)))
    :expand ((ts-fb-ticks n k pins) (:free (a b st) (ts-qn-held-pins-p (cons a b) st)))
    :in-theory (union-theories '(ts-rdiv-next ts-mp-env-at ts-qn-bits-p ts-qn-env car-cons cdr-cons (:e consp) (:e endp) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rdiv-base
 (and (equal (ts-mp-state-at 0 pins prior) prior)
      (equal (ts-row-state-after prior (nth 0 pins)) (ts-mp-state-at 1 pins prior))
      (equal (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior) (ts-mp-state-at 2 pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 2 pins prior))
  :in-theory (union-theories '(ts-pr-fetch-state (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rdiv-fetch
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*))
   (ts-rd-fetch-p pc (nth 0 pins) (nth 1 pins) prior))
 :hints (("Goal" :use ((:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i 0)) (:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i 1)))
    :in-theory (union-theories '(ts-rd-fetch-p ts-rdiv-phase-p ts-mp-env-at ts-factor-rising-env ts-rdiv-base (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-window
 (let ((start (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior)))
 (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*))
   (ts-rd-window-p pc (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins) (ts-fb-ticks 60 67 pins) (nth 127 pins) start)))
 :hints (("Goal" :use ( (:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i 2))
      (:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i 66))
      (:instance ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase (i 127))
      (:instance ts-rdiv-digits-interval (n 63) (k 3)) (:instance ts-rdiv-answer-interval (n 60) (k 67)))
    :in-theory (union-theories '(ts-rd-window-p ts-rdiv-phase-p ts-mp-env-at ts-rdiv-base ts-rdiv-next ts-range-length
        ts-fb-replaying-any-interval-reaches-the-same-physical-state (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rdiv-window-end
 (let* ((start (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior))
   (ticks (ts-qn-window-pins (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins) (ts-fb-ticks 60 67 pins) (nth 127 pins))))
    (equal (ts-row-replay ticks start) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
    :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history ts-rdiv-base ts-rdiv-next
          ts-fb-replaying-any-interval-reaches-the-same-physical-state endp car-cons cdr-cons (:e consp) (:e endp) (:e natp) (:e <) (:e binary-+) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rdiv-one-rotary-instruction-entry-writes-the-rounded-original-scalar-after-128-clocks
 (let* ((raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env (nth 0 pins) prior)))
        (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future (ts-mp-state-at 128 pins prior)))))
  (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (unsigned-byte-p 64 raw))
    (and (equal word (s14-div-result-word raw 16384)) (unsigned-byte-p 64 word)
     (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 raw)) (list :immediate 16384)))))))
 :hints (("Goal" :use (ts-rdiv-fetch ts-rdiv-window
       (:instance ts-rd-the-rotary-divisions-write-the-original-scalar-rounded-by-16384
           (read (nth 0 pins)) (hold (nth 1 pins)) (issue (nth 2 pins)) (digits (ts-fb-ticks 63 3 pins))
           (terminal (nth 66 pins)) (held (ts-fb-ticks 60 67 pins)) (store (nth 127 pins))))
     :in-theory (union-theories '(ts-rdiv-window-end (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
