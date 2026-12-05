; A single traced pin history executes the complete 192-clock trained activation row from its entry.
(in-package "SV")
(include-book "fitted-swiglu-row-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
; Select actual input samples by clock number. These intervals form the digit
; iterations, the held-result clocks, and the final store of a single divide.
(defun ts-fb-ticks (n k pins)
 (if (zp n) nil (cons (nth k pins) (ts-fb-ticks (1- n) (1+ k) pins))))
(local (defthmd ts-fb-addition
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n)) (equal (1- (1+ k)) k) (not (zp (1+ k)))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-fb-next-state
 (implies (natp k)
    (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-fb-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))
(defthmd ts-fb-replaying-any-interval-reaches-the-same-physical-state
 (implies (and (natp n) (natp k))
   (equal (ts-row-replay (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k n) pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
    :in-theory (e/d (ts-fb-ticks ts-row-replay ts-fb-next-state ts-fb-addition natp posp zp) (nth ts-mp-state-at ts-row-state-after)))))
(local (defthmd ts-fb-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(defun ts-fb-row-record (pins)
 (list pins (ts-fb-ticks 63 59 pins) (nth 122 pins) (ts-fb-ticks 60 123 pins) (nth 183 pins) (nthcdr 184 pins)))
(local (defthmd ts-fb-divider-window-on-the-same-pins
 (equal (ts-qn-window-pins (nth 58 pins) (ts-fb-ticks 63 59 pins) (nth 122 pins) (ts-fb-ticks 60 123 pins) (nth 183 pins)) (ts-fb-ticks 126 58 pins))
 :hints (("Goal" :use ((:instance ts-fb-join (a 60) (b 1) (k 123)) (:instance ts-fb-join (a 63) (b 62) (k 59)))
   :expand ((ts-fb-ticks 126 58 pins) (ts-fb-ticks 62 122 pins) (ts-fb-ticks 1 183 pins) (ts-fb-ticks 0 184 pins))
   :in-theory (union-theories '(ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fb-the-activation-record-finishes-at-the-192nd-clock
 (equal (ts-fz-row-out (ts-fb-row-record pins) prior) (ts-mp-state-at 192 pins prior))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 126) (k 58)))
   :in-theory (union-theories '(ts-fz-row-out ts-fb-row-record ts-fy-preclip ts-fb-divider-window-on-the-same-pins
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state nth car-cons cdr-cons
      (:e binary-+) (:e zp) (:e natp) (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-fb-divider-decode (equal (car (s14-progress-decode 82 pos)) 9)))
(local (defthmd ts-fb-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
  (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
  (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp)
    (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fb-active-divider
 (implies (ts-factor-clock-p 82 age env) (ts-iter-model-active-p nil (ts-body-state env)))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-clock-p ts-iter-model-active-p ts-fb-cursor-fields ts-fb-divider-decode (:e equal)) (theory 'minimal-theory))))))
(local (defthm ts-fb-age-arithmetic
 (implies (unsigned-byte-p 7 age)
   (and (implies (equal age 66) (equal (- age 3) 63))
     (implies (and (< 2 age) (<= age 66)) (and (not (< (- age 3) 0)) (< (- age 3) 64)))
     (implies (< 66 age) (not (< (- age 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-fb-divider-controls
 (implies (and (unsigned-byte-p 7 age) (ts-factor-clock-p 82 age env) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))
  (and (implies (equal age 2) (ts-fd-request-p 82 env))
       (implies (and (< 2 age) (<= age 66)) (ts-qn-running-p env))
       (implies (equal age 66) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
       (implies (and (< 66 age) (< age 127)) (ts-qn-hold-p env))
       (implies (equal age 127) (ts-fd-retire-p 82 env))))
 :hints (("Goal" :use (ts-fb-active-divider ts-fb-age-arithmetic
      (:instance (:definition ts-factor-clock-p) (pc 82)))
    :in-theory (union-theories '(ts-fd-request-p ts-fd-retire-p ts-qn-running-p ts-qn-hold-p
      ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-div-safe-flags-p
      ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag ts-fb-cursor-fields member-equal car-cons cdr-cons
      (:e member-equal) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-fb-offset-arithmetic
 (implies (and (natp i) (<= 58 i) (< i 184))
   (and (unsigned-byte-p 7 (- i 56)) (equal (ts-fk-pc i) 82) (equal (ts-fk-age i) (- i 56)) (< i 192)
      (iff (equal (- i 56) 2) (equal i 58)) (iff (equal (- i 56) 66) (equal i 122))
      (iff (equal (- i 56) 127) (equal i 183)) (iff (< 2 (- i 56)) (< 58 i))
      (iff (<= (- i 56) 66) (<= i 122)) (iff (< 66 (- i 56)) (< 122 i)) (iff (< (- i 56) 127) (< i 183))))
 :rule-classes nil :hints (("Goal" :in-theory (enable ts-fk-pc ts-fk-age natp unsigned-byte-p integer-range-p)))))
(defthmd ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
          (natp i) (<= 58 i) (< i 184))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-launch-observe :pc) env) 82)
      (implies (equal i 58) (ts-fd-request-p 82 env)) (implies (and (< 58 i) (<= i 122)) (ts-qn-running-p env))
      (implies (equal i 122) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63))
      (implies (and (< 122 i) (< i 183)) (ts-qn-hold-p env))
      (implies (equal i 183) (ts-fd-retire-p 82 env)))))
 :hints (("Goal" :use (ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
          ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule
          ts-fb-offset-arithmetic (:instance ts-fb-divider-controls (age (- i 56)) (env (ts-mp-env-at i pins prior)))
          (:instance (:definition ts-factor-clock-p) (pc 82) (age (- i 56)) (env (ts-mp-env-at i pins prior))))
       :in-theory (union-theories '(ts-fk-aligned-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fb-induction-bounds
 (implies (and (posp n) (natp k) (integerp hi) (<= (+ k n) hi))
    (and (natp (1+ k)) (natp (1- n)) (< k hi) (<= (+ (1+ k) (1- n)) hi)))
 :hints (("Goal" :in-theory (enable natp posp)))))

(defmacro ts-fb-collect-interval (name pred lo hi)
 `(local (defthmd ,name
    (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
         (natp k) (natp n) (<= ,lo k) (<= (+ k n) ,hi))
      (,pred (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
    :hints (("Goal" :induct (ts-fb-ticks n k pins)
       :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ,pred zp natp endp car-cons cdr-cons
          (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
      ("Subgoal *1/2" :use ((:instance ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets (i k))
                             (:instance ts-fb-induction-bounds (hi ,hi)))
       :in-theory (e/d (ts-fb-ticks ,pred ts-fb-next-state ts-mp-env-at ts-qn-env ts-qn-bits-p endp natp posp zp)
                   (ts-fo-entry-p ts-nc-live-window-p ts-row-state-after ts-mp-state-at nth ts-slow-field ts-qn-running-p ts-qn-hold-p
                     ts-fd-request-p ts-fd-retire-p svex-eval ts-launch-observe ts-row-edge-env ts-fk-pc ts-fk-age))
        :do-not '(preprocess) :do-not-induct t)))))
(ts-fb-collect-interval ts-fb-all-63-digits ts-qn-running-pins-p 59 122)
(ts-fb-collect-interval ts-fb-hold-the-quotient ts-qn-held-pins-p 123 183)
(ts-fb-collect-interval ts-fb-all-divider-pcs ts-fl-divider-pins-p 58 184)

(local (defthmd ts-fb-next-divider-state
 (and (equal (ts-row-state-after (ts-mp-state-at 58 pins prior) (nth 58 pins)) (ts-mp-state-at 59 pins prior))
      (equal (ts-row-state-after (ts-mp-state-at 122 pins prior) (nth 122 pins)) (ts-mp-state-at 123 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-next-state (k 58)) (:instance ts-fb-next-state (k 122)))
     :in-theory (union-theories '((:e natp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-fb-divider-window
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (ts-fd-window-p 82 (nth 58 pins) (ts-fb-ticks 63 59 pins) (nth 122 pins) (ts-fb-ticks 60 123 pins) (nth 183 pins)
       (ts-mp-state-at 58 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-all-63-digits (n 63) (k 59)) (:instance ts-fb-hold-the-quotient (n 60) (k 123))
      (:instance ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets (i 58))
      (:instance ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets (i 122))
      (:instance ts-fb-the-actual-divider-loads-runs-holds-and-retires-at-its-specified-offsets (i 183)))
    :in-theory (union-theories '(ts-fd-window-p ts-fb-next-divider-state ts-fb-length ts-fb-replaying-any-interval-reaches-the-same-physical-state
        ts-mp-env-at (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-fb-known-row-width
 (implies (ts-fo-entry-p row ell pos limit pins ram tape prior) (unsigned-byte-p 8 row))
 :hints (("Goal" :in-theory (union-theories '(ts-fo-entry-p ts-fk-start-p ts-fk-site-p) (theory 'minimal-theory))))))
(local (defthmd ts-fb-clip-edges
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
       (natp i) (<= 184 i) (< i 192))
   (and (ts-qn-bits-p (nth i pins))
      (ts-gw-clock-p (ts-fc-gate-bank-p 83) 83 (ts-fk-age i) row (ts-mp-env-at i pins prior))
      (ts-fc-ready-p 83 (ts-fk-age i) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fb-known-row-width ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
         ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule)
   :cases ((equal i 184) (equal i 185) (equal i 186) (equal i 187) (equal i 188) (equal i 189) (equal i 190))
   :in-theory (e/d (ts-fc-ready-p ts-gw-clock-p natp)
     (ts-fo-entry-p ts-nc-live-window-p ts-fo-row-data-p ts-fk-aligned-p ts-fs-run-p ts-fd-operands-p ts-factor-clock-p
       ts-fk-pc ts-fk-age ts-qn-bits-p nth ts-mp-env-at svex-eval ts-gain-row))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fb-entire-clip
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
   (ts-fc-window-p 8 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-clip-edges (i 184))
      (:instance ts-fb-clip-edges (i 185))
      (:instance ts-fb-clip-edges (i 186))
      (:instance ts-fb-clip-edges (i 187))
      (:instance ts-fb-clip-edges (i 188))
      (:instance ts-fb-clip-edges (i 189))
      (:instance ts-fb-clip-edges (i 190))
      (:instance ts-fb-clip-edges (i 191)))
   :expand ((ts-fc-window-p 8 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 7 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 6 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 5 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 4 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 3 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 2 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 1 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior))
      (ts-fc-window-p 0 83 row (nthcdr 184 pins) (ts-mp-state-at 184 pins prior)))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-its-observations acl2::nth-of-nthcdr
       (:e ts-fk-age) (:e natp) (:e zp) (:e nfix) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fb-nth-cons (equal (nth j (cons a b)) (if (zp j) a (nth (1- j) b))) :hints (("Goal" :expand ((nth j (cons a b)))))))
(local (defthmd ts-fb-record-fields
 (and (equal (nth 0 (ts-fb-row-record pins)) pins)
      (equal (nth 1 (ts-fb-row-record pins)) (ts-fb-ticks 63 59 pins))
      (equal (nth 2 (ts-fb-row-record pins)) (nth 122 pins))
      (equal (nth 3 (ts-fb-row-record pins)) (ts-fb-ticks 60 123 pins))
      (equal (nth 4 (ts-fb-row-record pins)) (nth 183 pins))
      (equal (nth 5 (ts-fb-row-record pins)) (nthcdr 184 pins)))
 :hints (("Goal" :in-theory (union-theories '(ts-fb-row-record ts-fb-nth-cons (:e zp) (:e nfix) (:e binary-+) (:e equal))
      (theory 'minimal-theory))))))
(defthmd ts-fb-one-reached-row-establishes-every-control-condition-in-the-trained-arithmetic-proof
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (ts-fz-row-p row (ts-fb-row-record pins) prior))
 :hints (("Goal" :use (ts-fb-divider-window ts-fb-entire-clip (:instance ts-fb-all-divider-pcs (k 58) (n 126))
       ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
       (:instance ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule (i 0)))
   :in-theory (union-theories '(ts-fz-row-p ts-fy-row-window-p ts-fb-record-fields ts-fy-preclip ts-fb-divider-window-on-the-same-pins
          ts-fb-replaying-any-interval-reaches-the-same-physical-state car-cons cdr-cons
          (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history
 (let ((out (ts-mp-state-at 192 pins prior)) (v (ts-fy-model-cell row ell pos ram tape)))
  (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
          (booleanp gatep) (unsigned-byte-p 9 probe))
    (and (equal (ts-gw-word gatep probe out)
          (if (and gatep (equal probe row)) (loghead 40 v) (ts-gw-word gatep probe prior)))
         (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
         (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 192 pins prior))
                (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior))))))
 :hints (("Goal" :use (ts-fb-one-reached-row-establishes-every-control-condition-in-the-trained-arithmetic-proof
        ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch
        (:instance ts-fl-the-complete-physical-row-only-replaces-its-own-gate-cell
          (digits (ts-fb-ticks 63 59 pins)) (terminal (nth 122 pins)) (held (ts-fb-ticks 60 123 pins))
          (store (nth 183 pins)) (clips (nthcdr 184 pins)))
        ts-fb-the-activation-record-finishes-at-the-192nd-clock)
    :in-theory (union-theories '(ts-fo-entry-p ts-fb-record-fields ts-fz-row-p ts-fz-row-out car-cons cdr-cons
          (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
