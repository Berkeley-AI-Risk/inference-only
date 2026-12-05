; Derive both trained output projections and the sampled fifth-layer commit from the original fitted clock intervals.
(in-package "SV")
(include-book "fitted-trained-output-projection-flat-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))


(defun ts-outdat-run-p (pc ell pos limit pins prior)
 (and (ts-ds-domain pc 0 ell pos limit)
      (ts-resreg-state-p (ts-outwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-outwalk-end pc) pins prior)))
(local (defthmd ts-outdat-natural-end (natp (ts-outwalk-end pc)) :hints (("Goal" :in-theory (enable ts-outwalk-end ts-outwalk-mac-end)))))
(local (defthmd ts-outdat-sum-width
 (implies (and (ts-outdat-run-p pc ell pos limit pins prior) (natp i) (<= i (ts-outwalk-end pc)))
  (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-outwalk-one-projection-entry-determines-every-fitted-cursor-and-live-register-until-the-residual (n i))
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-outwalk-end pc))))
   :in-theory (union-theories '(ts-outdat-natural-end ts-outdat-run-p ts-resreg-state-p ts-ff-frame-aux-p ts-mp-env-at ts-ff-frame-the-sum-operand-reads-only-the-starting-register)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-outdat-eight-range
 (implies (and (posp n) (natp k) (<= (+ k (* 8 n)) end))
  (and (natp (+ k 2)) (natp (+ k 8)) (<= (+ k 2) end) (<= (+ k 8) end) (natp (1- n))
       (equal (+ (+ 8 k) (* 8 (1- n))) (+ k (* 8 n)))))))
(defun ts-outdat-short-history-p (mac pc ell pos limit pins prior)
 (and (ts-nc-live-window-p (ts-outwalk-end pc) pins prior)
      (or (not (member-equal mac '(53 54 56))) (ts-outdat-run-p pc ell pos limit pins prior))))
(defun ts-outdat-scale-history-p (pc ell pos limit pins prior)
 (and (ts-nc-live-window-p (ts-outwalk-end pc) pins prior) (or (equal pc 86) (ts-outdat-run-p pc ell pos limit pins prior))))
(local (defthmd ts-outdat-row-ready
 (let ((chunk (ts-fb-ticks 8 k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (ts-outdat-short-history-p mac pc ell pos limit pins prior) (natp k) (<= (+ k 8) (ts-outwalk-end pc)))
   (and (ts-mc-short-defined-p mac chunk start) (equal (len chunk) 8) (ts-nc-live-window-p 8 chunk start)
        (equal (ts-mp-state-at 8 chunk start) (ts-mp-state-at (+ k 8) pins prior)))))
 :hints (("Goal" :use ((:instance ts-outdat-sum-width (i (+ k 2))) (:instance ts-outdat-eight-range (n 1) (end (ts-outwalk-end pc)))
      (:instance ts-range-prefix-live (n 8) (i 8)) (:instance ts-range-tick-env (n 8) (i 2)) (:instance ts-range-tick-state (n 8) (i 8))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ k 8)) (n (ts-outwalk-end pc))))
   :in-theory (union-theories '(ts-outdat-short-history-p ts-outdat-natural-end ts-outdat-run-p ts-mc-short-defined-p ts-range-length (:e natp) (:e posp) (:e <) (:e binary-*) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-outdat-scan-induct (n k)
 (if (zp n) k (ts-outdat-scan-induct (1- n) (+ 8 k)))))
(defthmd ts-outdat-the-projection-clear-and-multiply-records-are-consecutive-eight-clock-intervals
 (let ((rows (ts-midhist-scan-rows n k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (ts-outdat-short-history-p mac pc ell pos limit pins prior) (natp n) (natp k) (<= (+ k (* 8 n)) (ts-outwalk-end pc)))
   (and (ts-ms-live n mac rows start)
        (equal (ts-src-after n rows start) (ts-mp-state-at (+ k (* 8 n)) pins prior))
        (equal (ts-sscan-finish n rows start) (ts-mp-state-at (+ k (* 8 n)) pins prior)))))
 :hints (("Goal" :induct (ts-outdat-scan-induct n k) :in-theory (union-theories '((:induction ts-outdat-scan-induct) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-outdat-eight-range (end (ts-outwalk-end pc))) ts-outdat-row-ready)
     :expand ((ts-midhist-scan-rows n k pins))
     :in-theory (union-theories '(ts-ms-live ts-src-after ts-sscan-finish car-cons cdr-cons endp natp zp posp acl2::commutativity-of-+
      (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-ms-live ts-src-after ts-sscan-finish ts-midhist-scan-rows natp zp
      acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e zp) (:e endp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))


(local (defun ts-outdat-induct (n column chunks prior)
 (if (zp n) (list column chunks prior)
   (ts-outdat-induct (1- n) (1+ column) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))

(local (defthmd ts-outdat-counted-macs-end-in-the-same-physical-state
 (equal (ts-wd-after (acl2::s14-project-terms n column weights src ell row ram rom tape) chunks prior)
        (ts-src-after n chunks prior))
 :hints (("Goal" :induct (ts-outdat-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-outdat-induct) acl2::s14-project-terms ts-wd-after ts-src-after
        endp car-cons cdr-cons zp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-outdat-row-state-agrees-with-the-count
 (equal (ts-wv-row-after pc ell row ram tape chunks prior) (ts-src-after (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-outdat-counted-macs-end-in-the-same-physical-state)
       (theory 'minimal-theory))))))

(defun ts-outdat-stride (pc) (* 8 (ts-pr-columns pc)))
(defun ts-outdat-rows (n k pc pins)
 (if (zp n) nil (cons (ts-midhist-scan-rows (ts-pr-columns pc) k pins) (ts-outdat-rows (1- n) (+ k (ts-outdat-stride pc)) pc pins))))
(local (defun ts-outdat-matrix-induct (n k row pc)
 (if (zp n) (list k row) (ts-outdat-matrix-induct (1- n) (+ k (ts-outdat-stride pc)) (1+ row) pc))))
(local (defthmd ts-outdat-row-order
 (let ((w (ts-outdat-stride pc)))
  (implies (and (posp n) (natp k) (<= (+ k (* w n)) end))
   (and (natp (ts-pr-columns pc)) (natp (+ k w)) (natp (1- n)) (<= (+ k w) end)
        (equal (+ (+ k w) (* w (1- n))) (+ k (* w n))))))
 :hints (("Goal" :in-theory (enable ts-pr-columns ts-outdat-stride posp natp)))))
(defthmd ts-outdat-all-trained-matrix-rows-replay-to-the-original-physical-clock
 (let* ((rows (ts-outdat-rows n k pc pins)) (start (ts-mp-state-at k pins prior)) (end (+ k (* (ts-outdat-stride pc) n))))
  (implies (and (ts-outdat-short-history-p (ts-wd-mac pc) pc ell pos limit pins prior) (natp n) (natp k) (<= end (ts-outwalk-end pc)))
   (and (ts-ms-rows-live n pc rows start)
        (equal (ts-wv-after n row pc ell ram tape rows start) (ts-mp-state-at end pins prior)))))
 :hints (("Goal" :induct (ts-outdat-matrix-induct n k row pc) :in-theory (union-theories '((:induction ts-outdat-matrix-induct) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-outdat-row-order (end (ts-outwalk-end pc)))
      (:instance ts-outdat-the-projection-clear-and-multiply-records-are-consecutive-eight-clock-intervals (n (ts-pr-columns pc)) (mac (ts-wd-mac pc))))
     :expand ((ts-outdat-rows n k pc pins))
     :in-theory (union-theories '(ts-outdat-stride ts-ms-rows-live ts-wv-after ts-outdat-row-state-agrees-with-the-count car-cons cdr-cons endp natp zp posp
      (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-outdat-rows ts-ms-rows-live ts-wv-after natp zp acl2::commutativity-of-* acl2::commutativity-of-+
       acl2::unicity-of-0 fix (:e zp) (:e endp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-outdat-ticks-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))

(local (defthmd ts-outdat-ticks-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))

(local (defthmd ts-outdat-ticks-live-interval
 (implies (and (natp k) (natp n) (ts-nc-live-window-p (+ k n) pins prior))
  (ts-clearing-clock-pins-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-fb-ticks n k pins)
  :in-theory (union-theories '((:induction ts-fb-ticks) ts-fb-ticks ts-clearing-clock-pins-p endp natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-outdat-ticks-tick-order (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ k n)) (i k)))
    :expand ((ts-fb-ticks n k pins) (:free (p ps) (ts-clearing-clock-pins-p (cons p ps) (ts-mp-state-at k pins prior))))
    :in-theory (union-theories '(ts-outdat-ticks-tick-next ts-qn-bits-p ts-qn-env ts-mp-env-at car-cons cdr-cons endp natp posp zp (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-fb-ticks ts-clearing-clock-pins-p natp zp (:e zp) (:e endp)) (theory 'minimal-theory))))))



(local (defthmd ts-outdat-ticks-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-outdat-ticks-divider-input-history
 (equal (ts-pr-division-pins (nth 0 pins) (nth 1 pins) (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins)
       (ts-fb-ticks 60 67 pins) (nth 127 pins)) (ts-fb-ticks 128 0 pins))
 :hints (("Goal" :use ((:instance ts-outdat-ticks-join (a 60) (b 1) (k 67)) (:instance ts-outdat-ticks-join (a 63) (b 62) (k 3)))
    :expand ((ts-fb-ticks 128 0 pins) (ts-fb-ticks 127 1 pins) (ts-fb-ticks 126 2 pins)
          (ts-fb-ticks 62 66 pins) (ts-fb-ticks 1 127 pins) (ts-fb-ticks 0 128 pins))
    :in-theory (union-theories '(ts-pr-division-pins ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-outdat-ticks-base (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-outdat-ticks-division-after
  (equal (ts-row-replay (ts-fb-ticks 128 0 pins) prior) (ts-mp-state-at 128 pins prior))
  :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 128)))
    :in-theory (union-theories '(ts-outdat-ticks-base (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthm ts-outdat-ticks-nth-cons
 (implies (natp i) (equal (nth i (cons a xs)) (if (zp i) a (nth (1- i) xs))))
 :hints (("Goal" :expand ((nth i (cons a xs))) :in-theory (enable nth)))))

(local (defthmd ts-outdat-issue-env
 (equal (ts-qn-env (nth 2 pins) (ts-pr-fetch-state (nth 0 pins) (nth 1 pins) prior)) (ts-mp-env-at 2 pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior))
  :in-theory (union-theories '(ts-outdat-ticks-base ts-pr-fetch-state ts-mp-env-at (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-outdat-a-single-scale-record
 (implies (and (ts-nc-live-window-p 136 pins prior)
     (or (equal pc 86) (and (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))
                            (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 130 pins prior))))))
  (ts-sc-live-record pc (ts-scale-record pins) prior))
 :hints (("Goal" :cases ((equal pc 86)) :use ((:instance ts-outdat-ticks-live-interval (k 0) (n 128))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 128) (n 136))
    (:instance ts-range-prefix-live (k 128) (n 8) (i 8))
    (:instance ts-range-tick-env (k 128) (n 8) (i 2)))
 :in-theory (union-theories '(ts-sc-live-record ts-sc-live-row ts-scale-record ts-outdat-ticks-nth-cons ts-outdat-ticks-base
    ts-outdat-ticks-divider-input-history ts-outdat-ticks-division-after (:e member-equal) ts-ds-aux-at-issue ts-outdat-issue-env ts-mc-short-defined-p ts-range-length
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e zp) (:e natp) (:e binary-+) (:e <) (:e equal))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-outdat-scale-order
 (implies (and (natp k) (<= (+ k 136) end))
  (and (natp (+ k 2)) (natp (+ k 130)) (natp (+ k 136)) (<= (+ k 2) end) (<= (+ k 130) end)))))
(local (defthmd ts-outdat-136-clock-record
 (let* ((chunk (ts-fb-ticks 136 k pins)) (start (ts-mp-state-at k pins prior)) (record (ts-scale-record chunk)))
  (implies (and (ts-outdat-scale-history-p pc ell pos limit pins prior) (natp k) (<= (+ k 136) (ts-outwalk-end pc)))
    (and (ts-sc-live-record pc record start)
         (equal (ts-pr-run-record record start) (ts-mp-state-at (+ k 136) pins prior)))))
 :hints (("Goal" :use ((:instance ts-outdat-scale-order (end (ts-outwalk-end pc)))
   (:instance ts-outdat-sum-width (i (+ k 2))) (:instance ts-outdat-sum-width (i (+ k 130)))
   (:instance ts-range-tick-env (n 136) (i 2)) (:instance ts-range-tick-env (n 136) (i 130))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ k 136)) (n (ts-outwalk-end pc)))
   (:instance ts-range-prefix-live (n 136) (i 136)) (:instance ts-range-tick-state (n 136) (i 136))
   (:instance ts-outdat-a-single-scale-record (pins (ts-fb-ticks 136 k pins)) (prior (ts-mp-state-at k pins prior)))
   (:instance ts-scale-the-136-clock-divider-record-ends-at-its-original-history-state (pins (ts-fb-ticks 136 k pins)) (prior (ts-mp-state-at k pins prior))))
  :in-theory (union-theories '(ts-outdat-scale-history-p ts-outdat-run-p ts-outdat-natural-end (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-outdat-scale-rows (n k pins)
 (if (zp n) nil (cons (ts-scale-record (ts-fb-ticks 136 k pins)) (ts-outdat-scale-rows (1- n) (+ k 136) pins))))
(local (defthmd ts-outdat-scale-row-order
 (implies (and (posp n) (natp k) (<= (+ k (* 136 n)) end))
  (and (natp (+ k 136)) (natp (1- n)) (<= (+ k 136) end)
       (equal (+ (+ k 136) (* 136 (1- n))) (+ k (* 136 n)))))))
(defthmd ts-outdat-the-trained-scaling-and-clipping-records-are-consecutive-136-clock-intervals
 (let ((rows (ts-outdat-scale-rows n k pins)) (start (ts-mp-state-at k pins prior)) (end (+ k (* 136 n))))
  (implies (and (ts-outdat-scale-history-p pc ell pos limit pins prior) (natp n) (natp k) (<= end (ts-outwalk-end pc)))
   (and (ts-sc-live-rows n pc rows start) (equal (ts-pr-after n rows start) (ts-mp-state-at end pins prior)))))
 :hints (("Goal" :induct (ts-outdat-scale-rows n k pins) :in-theory (union-theories '((:induction ts-outdat-scale-rows) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-outdat-scale-row-order (end (ts-outwalk-end pc))) ts-outdat-136-clock-record)
     :expand ((ts-outdat-scale-rows n k pins))
     :in-theory (union-theories '(ts-sc-live-rows ts-pr-after car-cons cdr-cons endp natp zp posp (:e consp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-outdat-scale-rows ts-sc-live-rows ts-pr-after natp zp acl2::commutativity-of-+
       acl2::unicity-of-0 fix (:e zp) (:e endp) (:e binary-*) (:e equal)) (theory 'minimal-theory)))))
(local (defthmd ts-outdat-bounds
 (let ((mac-end (ts-outwalk-mac-end pc)) (end (ts-outwalk-end pc)))
   (and (<= 512 end) (equal (+ 512 (* (ts-outdat-stride pc) 64)) mac-end) (natp mac-end) (<= mac-end end)
        (equal (+ mac-end 8704) end)))
 :hints (("Goal" :in-theory (enable ts-outwalk-end ts-outwalk-mac-end ts-outdat-stride ts-pr-columns)))))
(local (defthmd ts-outdat-first-pin
 (equal (ts-ms-pin (ts-midhist-scan-rows 64 0 pins) q) (nth 0 pins))
 :hints (("Goal" :expand ((ts-midhist-scan-rows 64 0 pins) (ts-fb-ticks 8 0 pins))
  :in-theory (union-theories '(ts-ms-pin nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-outdat-first-control
 (implies (ts-outdat-run-p pc ell pos limit pins prior)
   (and (member-equal pc '(55 86)) (ts-fp-safe-p prior) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit)
        (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 0 0 ell pos limit (ts-qn-env (nth 0 pins) prior))))
 :hints (("Goal" :cases ((equal pc 55))
   :in-theory (union-theories '(ts-outdat-run-p ts-ds-domain ts-resreg-state-p ts-mc-aligned-p ts-ff-frame-aux-p ts-outwalk-coordinate
      ts-wv-clear-pc ts-mc-coordinate ts-mc-site-p (:e ts-mc-columns) ts-outwalk-site ts-outwalk-age ts-outwalk-row ts-outwalk-column ts-outwalk-mac-end
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e unsigned-byte-p) (:e binary-+) (:e unary-- )
      (:e loghead) (:e logtail) (:e mod) (:e floor) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-outdat-the-complete-trained-output-projection-computes-both-residual-input-banks-on-the-original-history
 (let ((after (ts-mp-state-at (ts-outwalk-end pc) pins prior)) (model (ts-pr-program-output pc ell pos ram tape)))
 (implies (and (ts-outdat-run-p pc ell pos limit pins prior) (ts-pr-program-input-p pc ell ram tape)
      (ts-ref-x-ram-agrees-p prior ram tape) (ts-src-input-vector-agrees-p pc prior ram tape))
    (and (ts-ref-x-ram-agrees-p after model tape) (ts-pv-output-agrees-p after model tape)
         (ts-resreg-state-p (ts-resrow-coordinate (+ 2 pc) 0 ell pos limit) (nth 0 (nthcdr (ts-outwalk-end pc) pins)) after))))
 :hints (("Goal" :use (ts-outdat-bounds ts-outdat-first-control ts-outwalk-both-projections-deliver-the-registers-of-the-corresponding-residual-on-the-original-history
    (:instance ts-outdat-the-projection-clear-and-multiply-records-are-consecutive-eight-clock-intervals (k 0) (n 64) (mac (ts-wv-clear-pc pc)))
    (:instance ts-outdat-all-trained-matrix-rows-replay-to-the-original-physical-clock (k 512) (n 64) (row 0))
    (:instance ts-outdat-the-trained-scaling-and-clipping-records-are-consecutive-136-clock-intervals (k (ts-outwalk-mac-end pc)) (n 64))
    (:instance ts-px-both-residual-input-banks-match-at-the-end-of-the-trained-projection
       (clears (ts-midhist-scan-rows 64 0 pins)) (rows (ts-outdat-rows 64 512 pc pins)) (scales (ts-outdat-scale-rows 64 (ts-outwalk-mac-end pc) pins))
       (next (nth (ts-outwalk-end pc) pins))))
   :in-theory (union-theories '(ts-outdat-short-history-p ts-outdat-scale-history-p ts-outdat-run-p ts-outdat-first-pin ts-outdat-ticks-base (:e natp) (:e binary-+) (:e binary-*) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defun ts-outdat-before (pc ell pos ram tape)
 (ts-fj-layer-state (if (equal pc 55) 24 39) ell pos ram tape))
(local (defthmd ts-outdat-split-plan
 (let ((plan (acl2::tp-layer ell pos))) (and
  (equal (take 27 plan) (append (take 24 plan) (acl2::tp-project :wo :att :out 64 64 512 ell pos)))
  (equal (take 42 plan) (append (take 39 plan) (acl2::tp-project :w2 :gate :out 64 172 512 ell pos)))))
 :hints (("Goal" :in-theory (enable acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-attend acl2::tp-rope acl2::tp-block)))))
(local (defthmd ts-outdat-layer-cut
 (implies (member-equal pc '(55 86))
   (equal (ts-pr-program-output pc ell pos (ts-outdat-before pc ell pos ram tape) tape)
          (ts-resrow-before (+ 2 pc) ell pos ram tape)))
 :hints (("Goal" :cases ((equal pc 55)) :use (ts-outdat-split-plan (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 24 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-project :wo :att :out 64 64 512 ell pos))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)) (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 39 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-project :w2 :gate :out 64 172 512 ell pos))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
 :in-theory (union-theories '(ts-pr-program-output ts-outdat-before ts-resrow-before ts-fj-layer-state acl2::s14-m1-layer-state ts-pr-columns ts-pr-weights ts-pr-input-bank
     (:e binary-+) (:e car) (:e cdr) (:e consp) (:e equal) member-equal car-cons cdr-cons) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts
 (let* ((before (ts-outdat-before pc ell pos ram tape)) (expected (ts-resrow-before (+ 2 pc) ell pos ram tape))
        (after (ts-mp-state-at (ts-outwalk-end pc) pins prior)))
  (implies (and (ts-outdat-run-p pc ell pos limit pins prior) (ts-pr-program-input-p pc ell before tape)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p pc prior before tape))
    (and (ts-ref-x-ram-agrees-p after expected tape) (ts-pv-output-agrees-p after expected tape)
         (ts-resreg-state-p (ts-resrow-coordinate (+ 2 pc) 0 ell pos limit) (nth 0 (nthcdr (ts-outwalk-end pc) pins)) after))))
 :hints (("Goal" :use (ts-outdat-layer-cut
   (:instance ts-outdat-the-complete-trained-output-projection-computes-both-residual-input-banks-on-the-original-history (ram (ts-outdat-before pc ell pos ram tape))))
   :in-theory (union-theories '(ts-pr-program-input-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-outdat-signed-lane
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp j) (< j (ts-pr-columns pc)))
  (signed-byte-p 16 (acl2::tp-read (list (ts-pr-input-bank pc) j) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance ts-src-input-vector-agrees-p-necc (probe j))
   (:instance bitops::signed-byte-p-of-logext (acl2::size1 16) (acl2::size 16) (acl2::i (ts-ac-source-word (ts-pair-gate-p pc) j prior))))
  :in-theory (union-theories '(ts-pair-source-agrees-p (:e integerp) (:e posp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-outdat-lane-induct (n j)
 (if (zp n) j (ts-outdat-lane-induct (1- n) (1+ j)))))
(local (defthmd ts-outdat-lane-order
 (implies (and (posp n) (natp j) (<= (+ n j) width))
  (and (natp (1- n)) (natp (1+ j)) (< j width) (equal (+ (1- n) (1+ j)) (+ n j))))))
(local (defthmd ts-outdat-signed-span
 (implies (and (ts-src-input-vector-agrees-p pc prior ram tape) (natp j) (natp n) (<= (+ n j) (ts-pr-columns pc)))
  (acl2::s14-a16-source-span-p n j (ts-pr-input-bank pc) ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :induct (ts-outdat-lane-induct n j) :in-theory (union-theories '((:induction ts-outdat-lane-induct) acl2::s14-a16-source-span-p zp natp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-outdat-lane-order (width (ts-pr-columns pc))) ts-outdat-signed-lane)
   :in-theory (union-theories '(acl2::s14-a16-source-span-p posp zp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span
 (implies (and (ts-ds-domain pc 0 ell pos limit) (ts-src-input-vector-agrees-p pc prior ram tape)) (ts-pr-program-input-p pc ell ram tape))
 :hints (("Goal" :use ((:instance ts-outdat-signed-span (n (ts-pr-columns pc)) (j 0)))
   :in-theory (union-theories '(ts-pr-program-input-p ts-pr-columns ts-ds-domain unsigned-byte-p integer-range-p natp
         (:e expt) (:e <) (:e integerp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-outdat-from-the-fifth-attention-output-projection-to-the-trained-temperature-one-commit
 (let* ((origin (ts-mp-state-at 41984 raw start)) (history (nthcdr 41984 raw))
        (entry (ts-mp-state-at 1024 history origin)) (all-pins (nthcdr 1024 history))
        (prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))
        (rom (acl2::stories260k-fixed-rom))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p start (ts-fj-layer-state 24 4 pos ram tape) tape)
     (ts-src-input-vector-agrees-p 55 start (ts-fj-layer-state 24 4 pos ram tape) tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start)
     (ts-nc-live-window-p 312080 raw start)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))

 :hints (("Goal" :use ((:instance ts-resrow-from-the-fifth-attention-residual-to-the-trained-temperature-one-commit
       (origin (ts-mp-state-at 41984 raw start)) (history (nthcdr 41984 raw)))
     (:instance ts-outdat-the-trained-output-projections-reach-the-two-actual-residual-cuts
       (pc 55) (ell 4) (limit pos) (prior start) (pins raw))
     (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span (pc 55) (ell 4) (limit pos)
       (prior start) (ram (ts-fj-layer-state 24 4 pos ram tape)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 312080) (i 41984) (pins raw) (prior start))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 41984) (n 270096) (pins raw) (prior start)))
   :in-theory (union-theories '(ts-outdat-run-p ts-ds-domain ts-resrow-before ts-outdat-before (:e ts-outwalk-end) (:e member-equal)
      (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-outtail-offsets
 (implies (and (natp k) (<= (+ 16 k) 98304))
 (and (natp (+ 8 k)) (<= (+ 8 k) 98304) (natp (+ 16 k)) (natp (+ 2 k)) (natp (+ 10 k)) (<= (+ 2 k) 98304) (<= (+ 10 k) 98304)
      (equal (+ 8 (+ 8 k)) (+ 16 k)) (equal (+ 2 (+ 8 k)) (+ 10 k))))))
(local (defthmd ts-outtail-pair
 (let* ((start (ts-mp-state-at k pins prior)) (add (ts-fb-ticks 8 k pins)) (clip (ts-fb-ticks 8 (+ 8 k) pins)))
  (implies (and (ts-nc-live-window-p 98304 pins prior) (natp k) (<= (+ 16 k) 98304))
    (and (ts-pc-pair-live-p 88 add clip start) (equal (ts-ap-after-row add clip start) (ts-mp-state-at (+ 16 k) pins prior)))))
 :hints (("Goal" :use (ts-outtail-offsets
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 98304) (i (+ 8 k)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 98304) (i (+ 16 k)))
     (:instance ts-range-prefix-live (i 8) (n 8)) (:instance ts-range-prefix-live (i 8) (n 8) (k (+ 8 k))))
   :in-theory (union-theories '((:e member-equal) (:e binary-+) ts-pc-pair-live-p ts-pc-issue-defined-p ts-ap-after-row ts-range-tick-state
       ts-range-tick-env ts-range-length commutativity-of-+ (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-outtail-walk (n k) (if (zp n) k (ts-outtail-walk (1- n) (+ 16 k)))))
(local (defthmd ts-outtail-order
 (implies (and (posp n) (natp k) (<= (+ k (* 16 n)) 98304))
   (and (natp (+ 16 k)) (natp (1- n)) (<= (+ 16 k) 98304)
       (equal (+ (+ 16 k) (* 16 (1- n))) (+ k (* 16 n)))))))
(defthmd ts-outtail-the-feedforward-residual-records-are-consecutive-pairs-on-the-same-history
 (let ((rec (ts-resrow-records n k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (ts-nc-live-window-p 98304 pins prior) (natp n) (natp k) (<= (+ k (* 16 n)) 98304))
    (and (ts-pc-live-rows n 88 rec start) (equal (ts-pv-after n rec start) (ts-mp-state-at (+ k (* 16 n)) pins prior)))))
 :hints (("Goal" :induct (ts-outtail-walk n k) :in-theory (union-theories '((:induction ts-outtail-walk) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-outtail-order ts-outtail-pair)
    :in-theory (union-theories '(ts-resrow-records ts-pv-after ts-pc-live-rows natp posp zp car-cons cdr-cons endp
         (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-resrow-records ts-pv-after ts-pc-live-rows natp zp endp acl2::unicity-of-0 commutativity-of-+ fix (:e endp) (:e binary-*) (:e zp) (:e equal))
      (theory 'minimal-theory)))))

(defthmd ts-outtail-the-final-projection-and-residual-records-all-come-from-the-98304-original-pin-samples
 (let* ((zeros (ts-midhist-scan-rows 64 0 pins)) (rows (ts-outdat-rows 64 512 86 pins)) (scales (ts-outdat-scale-rows 64 88576 pins))
        (records (ts-resrow-records 64 97280 pins)) (cleared (ts-sscan-finish 64 zeros prior))
        (products (ts-wv-after 64 0 86 ell ram tape rows cleared)) (scaled (ts-pr-after 64 scales products)))
  (implies (ts-nc-live-window-p 98304 pins prior)
    (and (ts-ms-live 64 84 zeros prior) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
         (ts-pc-live-rows 64 88 records scaled) (equal (ts-pv-after 64 records scaled) (ts-mp-state-at 98304 pins prior)))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 98304) (i 97280))
   (:instance ts-outdat-the-projection-clear-and-multiply-records-are-consecutive-eight-clock-intervals (mac 84) (pc 86) (k 0) (n 64) (pos 0) (limit 0))
   (:instance ts-outdat-all-trained-matrix-rows-replay-to-the-original-physical-clock (pc 86) (k 512) (n 64) (row 0) (pos 0) (limit 0))
   (:instance ts-outdat-the-trained-scaling-and-clipping-records-are-consecutive-136-clock-intervals (pc 86) (k 88576) (n 64) (pos 0) (limit 0))
   (:instance ts-outtail-the-feedforward-residual-records-are-consecutive-pairs-on-the-same-history (k 97280) (n 64)))
   :in-theory (union-theories '(ts-outdat-short-history-p ts-outdat-scale-history-p ts-outdat-ticks-base (:e ts-wd-mac) (:e ts-outwalk-end)
     (:e ts-outdat-stride) (:e member-equal) (:e natp) (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (include-book "std/lists/nthcdr" :dir :system))
(defthmd ts-outtail-from-the-fifth-attention-output-projection-through-the-last-residual-to-the-trained-temperature-one-commit
 (let* ((rom (acl2::stories260k-fixed-rom)) (after (ts-mp-state-at 410384 raw start))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p start (ts-fj-layer-state 24 4 pos ram tape) tape)
     (ts-src-input-vector-agrees-p 55 start (ts-fj-layer-state 24 4 pos ram tape) tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start)
     (ts-nc-live-window-p 410384 raw start)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))


 :hints (("Goal" :use ((:instance ts-outdat-from-the-fifth-attention-output-projection-to-the-trained-temperature-one-commit
       (zeros (ts-midhist-scan-rows 64 0 (nthcdr 312080 raw)))
       (rows (ts-outdat-rows 64 512 86 (nthcdr 312080 raw))) (scales (ts-outdat-scale-rows 64 88576 (nthcdr 312080 raw)))
       (records (ts-resrow-records 64 97280 (nthcdr 312080 raw))))
     (:instance ts-outtail-the-final-projection-and-residual-records-all-come-from-the-98304-original-pin-samples
       (pins (nthcdr 312080 raw)) (prior (ts-mp-state-at 312080 raw start)) (ell 4) (ram (ts-fj-layer-state 39 4 pos ram tape)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 410384) (i 312080) (pins raw) (prior start))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304) (pins raw) (prior start)))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nthcdr-of-nthcdr
     (:e nfix) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
