; Establish every multiplication, divide, clipping and RAM-address contact from one controller entry on the same 152 original pin samples.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-controller" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-midflat-next-state
 (implies (natp k)
    (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-midflat-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))
(local (defthmd ts-midflat-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-midflat-induction-bounds
 (implies (and (posp n) (natp k) (integerp hi) (<= (+ k n) hi))
    (and (natp (1+ k)) (natp (1- n)) (< k hi) (<= (+ (1+ k) (1- n)) hi)))
 :hints (("Goal" :in-theory (enable natp posp)))))

(defmacro ts-midflat-collect-interval (name pred lo hi)
 `(local (defthmd ,name
    (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
         (natp k) (natp n) (<= ,lo k) (<= (+ k n) ,hi))
      (,pred (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
    :hints (("Goal" :induct (ts-fb-ticks n k pins)
       :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ,pred zp natp endp car-cons cdr-cons
          (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
      ("Subgoal *1/2" :use ((:instance ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient (i k))
                             (:instance ts-midflat-induction-bounds (hi ,hi)))
       :in-theory (e/d (ts-fb-ticks ,pred ts-midflat-next-state ts-mp-env-at ts-qn-env ts-qn-bits-p endp natp posp zp)
                   (ts-midslot-entry-p ts-midslot-contacts-p ts-middiv-clock-p ts-row-state-after ts-mp-state-at nth ts-slow-field ts-qn-running-p ts-qn-hold-p
                     ts-fd-request-p ts-fd-retire-p svex-eval ts-launch-observe ts-row-edge-env ts-fk-pc ts-fk-age))
        :do-not '(preprocess) :do-not-induct t)))))
(ts-midflat-collect-interval ts-midflat-all-63-digits ts-qn-running-pins-p 19 82)
(ts-midflat-collect-interval ts-midflat-hold-the-quotient ts-qn-held-pins-p 83 143)

(local (defthmd ts-midflat-next-divider-state
 (and (equal (ts-row-state-after (ts-mp-state-at 18 pins prior) (nth 18 pins)) (ts-mp-state-at 19 pins prior))
      (equal (ts-row-state-after (ts-mp-state-at 82 pins prior) (nth 82 pins)) (ts-mp-state-at 83 pins prior)))
 :hints (("Goal" :use ((:instance ts-midflat-next-state (k 18)) (:instance ts-midflat-next-state (k 82)))
     :in-theory (union-theories '((:e natp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-midflat-divider-window
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior))
    (ts-middiv-window-p (+ 2 base) (nth 18 pins) (ts-fb-ticks 63 19 pins) (nth 82 pins) (ts-fb-ticks 60 83 pins) (nth 143 pins)
       (ts-mp-state-at 18 pins prior)))
 :hints (("Goal" :use ((:instance ts-midflat-all-63-digits (n 63) (k 19)) (:instance ts-midflat-hold-the-quotient (n 60) (k 83))
      (:instance ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient (i 18))
      (:instance ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient (i 82))
      (:instance ts-midslot-the-row-schedule-launches-exactly-64-divider-digits-and-retires-the-quotient (i 143)))
    :in-theory (union-theories '(ts-middiv-window-p ts-midflat-next-divider-state ts-midflat-length ts-fb-replaying-any-interval-reaches-the-same-physical-state
        ts-mp-env-at (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-midflat-regions (base i)
 (let ((pc (+ base (ts-midslot-phase i))) (age (ts-midslot-age i)))
  (and (ts-midslot-valid-p i)
    (implies (< i 18) (and (equal pc (ts-midseq-pc-at base i)) (equal age (ts-mp-age-at i))))
    (implies (< i 144) (member-equal pc '(6 7 8 63 64 65 94 95 96)))
    (implies (<= 144 i) (and (equal pc (+ 3 base)) (member-equal pc *ts-midclip-sites*)
                              (ts-norm-age-p (- i 144)) (equal age (- i 144)))))))
(local (fgl::def-fgl-thm ts-midflat-sized-regions
 (let ((i (loghead 8 i))) (implies (< i 152) (ts-midflat-regions (if attention 6 63) i))) :rule-classes nil))
(local (defthmd ts-midflat-regions-of-row
 (implies (and (ts-midclock-domain base row ell pos limit) (natp i) (< i 152)) (ts-midflat-regions base i))
 :hints (("Goal" :use ((:instance ts-midflat-sized-regions (attention (equal base 6))))
   :in-theory (e/d (ts-midclock-domain member-equal unsigned-byte-p integer-range-p natp acl2::loghead-identity) (ts-midflat-regions loghead))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midflat-concrete-edge
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior) (natp i) (< i 152))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-gain-row) env) row)
     (implies (< i 18) (ts-factor-clock-p (ts-midseq-pc-at base i) (ts-mp-age-at i) env))
     (implies (< i 144) (ts-midclip-preparation-clock-p env))
     (implies (<= 144 i) (and (ts-norm-age-p (- i 144)) (ts-midclip-live-p (+ 3 base) (- i 144) env))))))
 :hints (("Goal" :use (ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age ts-midflat-regions-of-row)
   :in-theory (union-theories '(ts-midslot-entry-p ts-midflat-regions ts-midclip-preparation-clock-p ts-midclip-live-p ts-factor-clock-p
      commutativity-of-+) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midflat-first-gain-fetch
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior))
   (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior))
 :hints (("Goal" :use ((:instance ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age (i 0))
                        (:instance ts-midslot-every-fitted-clock-reports-its-exact-row-layer-phase-and-age (i 1)))
   :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p ts-midslot-entry-p ts-midclock-domain
      ts-mp-env-at ts-factor-rising-env natp unsigned-byte-p integer-range-p acl2::unicity-of-0 fix
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e expt) (:e integerp) (:e ts-midslot-phase) (:e ts-midslot-age)
      (:e ts-midslot-valid-p) (:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-midflat-count (n) (if (zp n) 0 (1+ (ts-midflat-count (1- n))))))
(local (defthmd ts-midflat-first-two-multiplications
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
          (natp n) (<= n 18)) (ts-midseq-prefix-p n base pins prior))
 :hints (("Goal" :induct (ts-midflat-count n)
     :in-theory (union-theories '((:induction ts-midflat-count) ts-midseq-prefix-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-midflat-concrete-edge (i (1- n)))) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midflat-preparation-interval
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
            (natp k) (natp n) (<= (+ k n) 144))
   (ts-midclip-preparation-history-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
   :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-midclip-preparation-history-p zp natp endp
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-midflat-concrete-edge (i k)) (:instance ts-midflat-induction-bounds (hi 144)))
   :in-theory (union-theories '(ts-fb-ticks ts-midclip-preparation-history-p ts-mp-env-at ts-midflat-next-state endp natp posp zp
        car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midflat-clip-indices
 (implies (and (posp n) (natp k) (<= 144 k) (equal (+ k n) 152))
  (and (< k 152) (natp (1+ k)) (natp (1- n)) (<= 144 (1+ k)) (equal (+ (1+ k) (1- n)) 152)
    (equal (1+ (- k 144)) (- (1+ k) 144))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-midflat-clip-interval
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
       (natp n) (natp k) (<= 144 k) (equal (+ k n) 152))
  (and (ts-midclip-clocks-p (+ 3 base) (- k 144) (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))
       (ts-midclip-address-history-p row (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
     :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-midclip-clocks-p ts-midclip-address-history-p
       endp natp posp zp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e binary-+) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midflat-clip-indices (:instance ts-midflat-concrete-edge (i k)))
      :in-theory (union-theories '(ts-fb-ticks ts-midclip-clocks-p ts-midclip-address-history-p ts-mp-env-at ts-qn-bits-p ts-qn-env
        ts-midflat-next-state endp natp posp zp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defun ts-midflat-record (pins)
 (list pins (ts-fb-ticks 63 19 pins) (nth 82 pins) (ts-fb-ticks 60 83 pins) (nth 143 pins) (ts-fb-ticks 8 144 pins)))
(local (defthmd ts-midflat-nth-cons (equal (nth j (cons a b)) (if (zp j) a (nth (1- j) b)))
  :hints (("Goal" :expand ((nth j (cons a b)))))))
(local (defthmd ts-midflat-record-fields
 (and (equal (nth 0 (ts-midflat-record pins)) pins) (equal (nth 1 (ts-midflat-record pins)) (ts-fb-ticks 63 19 pins))
   (equal (nth 2 (ts-midflat-record pins)) (nth 82 pins)) (equal (nth 3 (ts-midflat-record pins)) (ts-fb-ticks 60 83 pins))
   (equal (nth 4 (ts-midflat-record pins)) (nth 143 pins)) (equal (nth 5 (ts-midflat-record pins)) (ts-fb-ticks 8 144 pins)))
 :hints (("Goal" :in-theory (union-theories '(ts-midflat-record ts-midflat-nth-cons (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-midflat-the-divider-pins
 (equal (ts-qn-window-pins (nth 18 pins) (ts-fb-ticks 63 19 pins) (nth 82 pins) (ts-fb-ticks 60 83 pins) (nth 143 pins))
        (ts-fb-ticks 126 18 pins))
 :hints (("Goal" :use ((:instance ts-midflat-join (a 60) (b 1) (k 83)) (:instance ts-midflat-join (a 63) (b 62) (k 19)))
   :expand ((ts-fb-ticks 126 18 pins) (ts-fb-ticks 62 82 pins) (ts-fb-ticks 1 143 pins) (ts-fb-ticks 0 144 pins))
   :in-theory (union-theories '(ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midflat-prep-pins
 (equal (ts-midframe-prep (ts-midflat-record pins)) (ts-fb-ticks 144 0 pins))
 :hints (("Goal" :use ((:instance ts-midflat-join (a 18) (b 126) (k 0)))
    :in-theory (union-theories '(ts-midframe-prep ts-midclip-preparation-pins ts-midflat-record-fields ts-midflat-the-divider-pins
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midflat-the-row-record-replays-exactly-its-152-consecutive-original-pin-samples
 (equal (ts-midframe-pins (ts-midflat-record pins)) (ts-fb-ticks 152 0 pins))
 :hints (("Goal" :use ((:instance ts-midflat-join (a 144) (b 8) (k 0)))
    :in-theory (union-theories '(ts-midframe-pins ts-midflat-prep-pins ts-midflat-record-fields (:e natp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midflat-replay-from-zero
 (implies (natp n) (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(acl2::unicity-of-0 fix natp (:e natp) (:e zp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midflat-one-controller-entry-supplies-the-control-and-address-hypotheses-of-the-trained-row
 (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
               (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior))
 :hints (("Goal" :use (ts-midflat-first-gain-fetch (:instance ts-midflat-first-two-multiplications (n 18)) ts-midflat-divider-window
      (:instance ts-midflat-preparation-interval (k 0) (n 144)) (:instance ts-midflat-clip-interval (k 144) (n 8))
      (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midkeep-row-clocks-p ts-midflat-record-fields ts-midflat-prep-pins ts-midseq-row-prefix-p
      ts-midflat-replay-from-zero ts-mp-env-at (:e natp) (:e zp) (:e unary--) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midflat-one-normalization-row-writes-the-reference-coordinate-on-the-same-152-clocks
 (let* ((after (ts-mp-state-at 152 pins prior)) (word (ts-head-activation-column-word probe after)))
  (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
      (unsigned-byte-p 48 (ts-ff-frame-sum prior)) (ts-midkeep-inputs-p ram tape prior) (unsigned-byte-p 6 probe))
    (and (equal word (if (equal row probe) (loghead 16 (ts-midframe-program-value base ell pos row ram tape))
                           (ts-head-activation-column-word probe prior)))
         (ts-midkeep-inputs-p ram tape after))))
 :hints (("Goal" :use (ts-midflat-one-controller-entry-supplies-the-control-and-address-hypotheses-of-the-trained-row
    (:instance ts-midkeep-one-set-of-inputs-serves-a-row-and-survives-its-physical-write (record (ts-midflat-record pins)))
    (:instance ts-midframe-each-physical-row-writes-its-executable-program-coordinate-and-preserves-the-others (record (ts-midflat-record pins))))
   :in-theory (union-theories '(ts-midslot-entry-p ts-midclock-domain ts-midflat-the-row-record-replays-exactly-its-152-consecutive-original-pin-samples
         ts-midflat-replay-from-zero unsigned-byte-p integer-range-p natp (:e expt) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
