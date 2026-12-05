; Establish the complete 136-clock score scaling and the frame for all other RAM rows from one original instruction entry.
(in-package "SV")
(include-book "fitted-trained-attention-score-scaling-division" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(defun ts-scw-entry (pc head col ell pos limit pins prior)
 (and (ts-scale-p pc 0 head col ell pos limit)
      (ts-resreg-state-p (ts-scale-point pc 0 head col ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-scale-clocks pc) pins prior)))
(defun ts-scw-slot (pc i head col ell pos limit)
 (if (< i (ts-scale-clocks pc)) (ts-scale-point pc i head col ell pos limit)
     (ts-scale-next pc (1- (ts-scale-clocks pc)) head col ell pos limit)))
(local (defthmd ts-scw-fields
 (let ((s (ts-scale-point pc age head col ell pos limit)))
  (and (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 4 s) head) (equal (nth 5 s) col) (equal (nth 7 s) ell)
       (equal (nth 8 s) pos) (equal (nth 9 s) limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-scale-point ts-awalk-point nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-start
 (implies (ts-scale-p pc 0 head col ell pos limit)
  (let* ((s (ts-scale-point pc 0 head col ell pos limit)) (from (ts-scale-at-time s)) (length (ts-scale-clocks pc)))
   (and (ts-scale-running-p s ell pos limit) (natp from) (posp length) (<= (+ from length) (ts-scale-span pos)))))
 :hints (("Goal" :cases ((equal head 0) (equal head 1) (equal head 2) (equal head 3) (equal head 4) (equal head 5) (equal head 6) (equal head 7)) :in-theory (e/d (ts-scale-p ts-rwalk-domain ts-scale-running-p ts-scale-at-time ts-scale-span ts-scale-time ts-scale-before
      ts-scale-clocks ts-scw-fields unsigned-byte-p integer-range-p) (ts-scale-point))))))
(local (defthmd ts-scw-step
 (implies (and (posp i) (<= i (ts-scale-clocks pc)))
   (equal (ts-scale-successor (ts-scw-slot pc (1- i) head col ell pos limit)) (ts-scw-slot pc i head col ell pos limit)))
 :hints (("Goal" :in-theory (e/d (ts-scale-successor ts-scw-slot ts-scale-next ts-scw-fields ts-scale-clocks posp) (ts-scale-point))))))
(local (defun ts-scw-count (n) (if (zp n) 0 (1+ (ts-scw-count (1- n))))))
(local (defthmd ts-scw-at
 (implies (and (natp i) (<= i (ts-scale-clocks pc)))
   (equal (ts-scale-at i (ts-scale-point pc 0 head col ell pos limit)) (ts-scw-slot pc i head col ell pos limit)))
 :hints (("Goal" :induct (ts-scw-count i) :in-theory (union-theories '((:induction ts-scw-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :expand ((ts-scale-at i (ts-scale-point pc 0 head col ell pos limit)))
    :in-theory (union-theories '(ts-scw-step ts-scale-clocks natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-scale-at 0 (ts-scale-point pc 0 head col ell pos limit)))
    :in-theory (union-theories '(natp zp ts-scw-slot ts-scale-clocks (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-time-bound
 (implies (and (natp i) (natp from) (posp length) (<= i length) (<= (+ from length) end))
          (and (natp length) (<= (+ from i) end)))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (natp i) (<= i (ts-scale-clocks pc)))
   (and (ts-resreg-state-p (ts-scw-slot pc i head col ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
        (implies (< i (ts-scale-clocks pc))
          (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))))
 :hints (("Goal" :use (ts-scw-start ts-scw-at
    (:instance ts-scw-time-bound (from (ts-scale-at-time (ts-scale-point pc 0 head col ell pos limit))) (length (ts-scale-clocks pc)) (end (ts-scale-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-clocks pc)))
    (:instance ts-scale-every-live-clock-visits-the-required-head-position-and-instruction (n i) (start (ts-scale-point pc 0 head col ell pos limit))))
   :in-theory (union-theories '(ts-scw-entry) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-scw-domain
 (implies (and (ts-scale-p pc 0 head col ell pos limit) (natp i) (< i (ts-scale-clocks pc)))
   (and (unsigned-byte-p 8 pc) (unsigned-byte-p 10 head) (unsigned-byte-p 7 i) (<= i (ts-scale-clocks pc))
        (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 7 pos)))
 :hints (("Goal" :in-theory (enable ts-scale-p ts-scale-clocks ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthmd ts-scw-decode
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-scale-point pc i head col ell pos limit) pin prior)
       (ts-scale-p pc 0 head col ell pos limit) (natp i) (< i (ts-scale-clocks pc)) (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p pc i env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
       (implies (and (bitp i) (member-equal pc '(44 46))) (ts-ard-clock-p :score pc i head col 0 env))
       (implies (and (equal pc 45) (equal i 127)) (ts-aw-addr-p 45 head col 0 env)))))
 :hints (("Goal" :use (ts-scw-domain) :cases ((equal pc 44) (equal pc 45) (equal pc 46))
   :in-theory (union-theories '(ts-resreg-state-p ts-scale-point ts-awalk-point ts-body-state ts-factor-clock-p ts-qa-clock-p
        ts-gain-row ts-scale-p ts-ard-clock-p ts-ard-coordinates-p ts-aw-addr-p ts-aw-coord-p acl2::cons-equal car-cons cdr-cons
        member-equal (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e ts-aw-slot) (:e ts-aw-site)
        (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (natp i) (< i (ts-scale-clocks pc)))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
       (implies (and (bitp i) (member-equal pc '(44 46))) (ts-ard-clock-p :score pc i head col 0 env))
       (implies (and (equal pc 45) (equal i 127)) (ts-aw-addr-p 45 head col 0 env)))))
 :hints (("Goal" :use (ts-scw-domain ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement
   (:instance ts-scw-decode (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-scw-entry ts-scw-slot ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-scw-window
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (natp n) (<= n (ts-scale-clocks pc)))
   (ts-ssm-window-p n pc pins prior))
 :hints (("Goal" :induct (ts-scw-count n) :in-theory (union-theories '((:induction ts-scw-count) natp zp ts-ssm-window-p) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((ts-ssm-window-p n pc pins prior)) :use ((:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (i (1- n))))
    :in-theory (union-theories '(ts-scale-clocks natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-read-base
 (and (equal (ts-mp-state-at 0 pins prior) prior) (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (union-theories '((:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-score-read
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (member-equal pc '(44 46)))
  (ts-ard-read-p :score pc head col 0 (nth 0 pins) (nth 1 pins) prior))
 :hints (("Goal" :use ((:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (i 0))
        (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (i 1)))
  :in-theory (union-theories '(ts-ard-read-p ts-mp-env-at ts-factor-rising-env ts-scw-read-base ts-scale-clocks member-equal
      (:e natp) (:e bitp) (:e <) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-scw-from-its-original-instruction-entry-the-multiply-scales-the-selected-score
 (let ((word (ts-ard-word :score (logapp 7 col head) prior)))
 (implies (and (ts-scw-entry 44 head col ell pos limit pins prior) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 8 pins prior)) (ts-scm-product word))))
 :hints (("Goal" :use ((:instance ts-scw-window (pc 44) (n 8)) (:instance ts-scw-score-read (pc 44))
   ts-scm-the-score-scaling-multiply-writes-11585-times-the-original-signed-score-after-eight-clocks)
  :in-theory (union-theories '(ts-scm-window-p (:e ts-scale-clocks) (:e member-equal) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defun ts-scw-div-phase-p (i env)
 (and (ts-factor-clock-p 45 i env)
   (cond ((equal i 2) (ts-scd-request-p env))
         ((equal i 66) (and (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)))
         ((and (< 2 i) (< i 66)) (ts-qn-running-p env))
         ((and (< 66 i) (< i 127)) (ts-qn-hold-p env))
         ((equal i 127) (ts-scd-retire-p env)) (t t))))

(local (fgl::def-fgl-thm ts-scw-div-op (equal (car (s14-progress-decode 45 (loghead 7 pos))) 9) :rule-classes nil))
(local (defthmd ts-scw-div-active
 (implies (unsigned-byte-p 7 pos) (ts-iter-model-active-p nil (ts-scale-point 45 i head col ell pos limit)))
 :hints (("Goal" :use ts-scw-div-op
   :in-theory (union-theories '(ts-iter-model-active-p ts-scale-point ts-awalk-point acl2::loghead-identity nth car-cons cdr-cons
      (:e endp) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-scw-div-age-interval
 (implies (unsigned-byte-p 7 i)
  (and (implies (equal i 66) (equal (- i 3) 63))
       (implies (and (< 2 i) (<= i 66)) (and (not (< (- i 3) 0)) (< (- i 3) 64)))
       (implies (< 66 i) (not (< (- i 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-scw-div-body-contacts
 (implies (and (unsigned-byte-p 7 pos)
      (equal (ts-body-state env) (ts-scale-point 45 i head col ell pos limit)))
   (and (ts-iter-model-active-p nil (ts-body-state env)) (equal (nth 3 (ts-body-state env)) i)))
 :hints (("Goal" :use (ts-scw-div-active) :in-theory (union-theories '(ts-scale-point ts-awalk-point nth car-cons cdr-cons (:e zp) (:e endp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-div-current-phase
 (implies (and (unsigned-byte-p 7 i) (unsigned-byte-p 7 pos)
     (equal (ts-body-state env) (ts-scale-point 45 i head col ell pos limit))
     (ts-factor-clock-p 45 i env) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))
   (ts-scw-div-phase-p i env))
 :hints (("Goal" :use (ts-scw-div-age-interval ts-scw-div-body-contacts)
    :in-theory (union-theories '(ts-scw-div-phase-p ts-scd-request-p ts-scd-retire-p ts-factor-clock-p ts-qn-running-p ts-qn-hold-p
     ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-div-safe-flags-p
     ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag ts-scale-point ts-awalk-point nth car-cons cdr-cons
     (:e member-equal) (:e endp) (:e zp) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-scw-the-score-division-entry-determines-every-divider-phase
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-scw-div-phase-p i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-scw-domain (pc 45)) (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 45))
   (:instance ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement (pc 45))
   (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
   (:instance ts-scw-div-current-phase (env (ts-mp-env-at i pins prior))))
   :in-theory (union-theories '(ts-scw-slot ts-scw-entry ts-resreg-state-p ts-ff-frame-aux-p ts-mp-env-at (:e ts-scale-clocks) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-scw-div-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-scw-div-interval
 (implies (and (natp k) (natp n) (not (zp n)) (<= (+ k n) end) (<= start k) (integerp end) (integerp start))
  (and (< k end) (natp (1+ k)) (natp (1- n)) (<= start (1+ k)) (<= (+ (1+ k) (1- n)) end)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defthmd ts-scw-div-digits-at
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp k) (<= 3 k) (< k 66))
    (and (ts-qn-bits-p (nth k pins)) (ts-qn-running-p (ts-mp-env-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i k)))
   :in-theory (union-theories '(ts-scw-div-phase-p natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-div-digits-interval
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp n) (natp k) (<= 3 k) (<= (+ k n) 66))
   (ts-qn-running-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (union-theories '((:induction ts-fb-ticks) ts-qn-running-pins-p ts-fb-ticks zp natp endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-scw-div-digits-at (:instance ts-scw-div-interval (start 3) (end 66)))
    :expand ((ts-fb-ticks n k pins) (:free (a b st) (ts-qn-running-pins-p (cons a b) st)))
    :in-theory (union-theories '(ts-scw-div-next ts-mp-env-at ts-qn-bits-p ts-qn-env car-cons cdr-cons (:e consp) (:e endp) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-div-answer-at
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp k) (<= 67 k) (< k 127))
    (and (ts-qn-bits-p (nth k pins)) (ts-qn-hold-p (ts-mp-env-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i k)))
   :in-theory (union-theories '(ts-scw-div-phase-p natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-div-answer-interval
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp n) (natp k) (<= 67 k) (<= (+ k n) 127))
   (ts-qn-held-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (union-theories '((:induction ts-fb-ticks) ts-qn-held-pins-p ts-fb-ticks zp natp endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-scw-div-answer-at (:instance ts-scw-div-interval (start 67) (end 127)))
    :expand ((ts-fb-ticks n k pins) (:free (a b st) (ts-qn-held-pins-p (cons a b) st)))
    :in-theory (union-theories '(ts-scw-div-next ts-mp-env-at ts-qn-bits-p ts-qn-env car-cons cdr-cons (:e consp) (:e endp) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scw-div-base
 (and (equal (ts-mp-state-at 0 pins prior) prior)
      (equal (ts-row-state-after prior (nth 0 pins)) (ts-mp-state-at 1 pins prior))
      (equal (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior) (ts-mp-state-at 2 pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 2 pins prior))
  :in-theory (union-theories '(ts-pr-fetch-state (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-div-fetch
 (implies (ts-scw-entry 45 head col ell pos limit pins prior)
   (ts-scd-fetch-p (nth 0 pins) (nth 1 pins) prior))
 :hints (("Goal" :use ((:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i 0)) (:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i 1)))
    :in-theory (union-theories '(ts-scd-fetch-p ts-scw-div-phase-p ts-mp-env-at ts-factor-rising-env ts-scw-div-base (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scw-div-window
 (let ((start (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior)))
 (implies (ts-scw-entry 45 head col ell pos limit pins prior)
   (ts-scd-window-p (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins) (ts-fb-ticks 60 67 pins) (nth 127 pins) start)))
 :hints (("Goal" :use ( (:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i 2))
      (:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i 66))
      (:instance ts-scw-the-score-division-entry-determines-every-divider-phase (i 127))
      (:instance ts-scw-div-digits-interval (n 63) (k 3)) (:instance ts-scw-div-answer-interval (n 60) (k 67)))
    :in-theory (union-theories '(ts-scd-window-p ts-scw-div-phase-p ts-mp-env-at ts-scw-div-base ts-scw-div-next ts-range-length
        ts-fb-replaying-any-interval-reaches-the-same-physical-state (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-scw-before-store
 (implies (and (member-equal pc '(44 45 46)) (ts-scw-entry pc head col ell pos limit pins prior)
           (natp n) (<= n (ts-scale-clocks pc)) (or (not (equal pc 45)) (< n 128)) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at n pins prior)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-scw-count n) :in-theory (union-theories '((:induction ts-scw-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (i (1- n)))
   (:instance ts-scd-scaling-clocks-outside-the-quotient-store-preserve-all-1024-score-rows (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(ts-mp-env-at ts-scale-clocks natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-retiring
 (let* ((start (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior))
    (last (ts-scd-retiring (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins) (ts-fb-ticks 60 67 pins) start)))
  (and (equal last (ts-mp-state-at 127 pins prior)) (equal (ts-row-state-after last (nth 127 pins)) (ts-mp-state-at 128 pins prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-scd-retiring ts-scw-div-base ts-scw-div-next ts-fb-replaying-any-interval-reaches-the-same-physical-state
          (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-scw-from-its-original-entry-the-divider-rewrites-one-score-and-preserves-every-other-row-for-all-128-clocks
 (let ((raw (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (unsigned-byte-p 64 raw) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 128 pins prior))
      (if (equal probe (logapp 7 col head)) (loghead 40 (s14-div-result-word raw 8388608)) (ts-ard-word :score probe prior)))))
 :hints (("Goal" :use (ts-scw-div-fetch ts-scw-div-window ts-scw-retiring
    (:instance ts-scw-before-store (pc 45) (n 127))
    (:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 45) (i 127))
    (:instance ts-scd-the-original-numerator-divided-by-8388608-is-written-into-its-score-memory-row
       (read (nth 0 pins)) (hold (nth 1 pins)) (issue (nth 2 pins)) (digits (ts-fb-ticks 63 3 pins))
       (terminal (nth 66 pins)) (held (ts-fb-ticks 60 67 pins)) (store (nth 127 pins))))
   :in-theory (union-theories '(ts-scw-div-base ts-mp-env-at ts-ard-index (:e ts-ard-grid-p) (:e ts-scale-clocks) (:e member-equal) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-scw-pair-entry (head col ell pos limit pins prior)
 (and (ts-scale-p 44 0 head col ell pos limit)
      (ts-resreg-state-p (ts-scale-point 44 0 head col ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 136 pins prior)))
(local (defthmd ts-scw-mul-entry
 (implies (ts-scw-pair-entry head col ell pos limit pins prior) (ts-scw-entry 44 head col ell pos limit pins prior))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 136) (i 8)))
   :in-theory (union-theories '(ts-scw-pair-entry ts-scw-entry (:e ts-scale-clocks) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scw-div-entry
 (implies (ts-scw-pair-entry head col ell pos limit pins prior)
    (ts-scw-entry 45 head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (ts-scw-mul-entry
    (:instance ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement (pc 44) (i 8))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 128)))
  :in-theory (union-theories '(ts-scw-pair-entry ts-scw-entry ts-scale-p ts-scw-slot ts-scale-next acl2::nth-of-nthcdr
     (:e ts-scale-clocks) (:e member-equal) (:e nfix) (:e zp) (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defun ts-scw-scaled (word) (loghead 40 (s14-div-result-word (ts-scm-product word) 8388608)))
(local (defthmd ts-scw-product-sized (unsigned-byte-p 64 (ts-scm-product word))
 :hints (("Goal" :in-theory (enable ts-scm-product bitops::unsigned-byte-p-of-loghead)))))
(defthmd ts-scw-the-136-fitted-clocks-scale-the-original-score-and-preserve-all-other-1023-rows
 (let ((row (logapp 7 col head)))
 (implies (and (ts-scw-pair-entry head col ell pos limit pins prior) (unsigned-byte-p 40 (ts-ard-word :score row prior)) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 136 pins prior))
      (if (equal probe row) (ts-scw-scaled (ts-ard-word :score row prior)) (ts-ard-word :score probe prior)))))
 :hints (("Goal" :use (ts-scw-mul-entry ts-scw-div-entry ts-scw-from-its-original-instruction-entry-the-multiply-scales-the-selected-score
    (:instance ts-scw-before-store (n 8) (pc 44)) (:instance ts-scw-product-sized (word (ts-ard-word :score (logapp 7 col head) prior)))
    (:instance ts-scw-from-its-original-entry-the-divider-rewrites-one-score-and-preserves-every-other-row-for-all-128-clocks
      (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior))))
  :in-theory (union-theories '(ts-scw-scaled ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e ts-scale-clocks) (:e natp) (:e member-equal)
      (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
