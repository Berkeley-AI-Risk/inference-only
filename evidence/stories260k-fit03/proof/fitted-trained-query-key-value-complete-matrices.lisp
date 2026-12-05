; Prove each complete mapped attention projection agrees with the trained executable matrix program.
(in-package "SV")
(include-book "fitted-trained-query-key-value-flat-dot-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defun ts-qmat-count (n) (if (zp n) 0 (1+ (ts-qmat-count (1- n))))))
(local (defthmd ts-qmat-rows-bound
 (and (natp (ts-qwalk-rows pc)) (<= (ts-qwalk-rows pc) 64))
 :hints (("Goal" :in-theory (enable ts-qwalk-rows)))))
(local (defthmd ts-qmat-previous
 (implies (and (posp n) (<= n (ts-qwalk-rows pc)) (unsigned-byte-p 9 probe))
    (and (ts-qdata-address-p pc (1- n)) (natp (1- n)) (<= (1- n) (ts-qwalk-rows pc))
         (equal (1+ (1- n)) n) (iff (< probe n) (or (< probe (1- n)) (equal probe (1- n))))
         (implies (equal (1- n) probe) (and (< probe (ts-qwalk-rows pc)) (not (< probe (1- n)))))))
 :hints (("Goal" :use ts-qmat-rows-bound :in-theory (enable ts-qdata-address-p unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-qmat-initial-state
 (equal (ts-mp-state-at 0 pins prior) prior) :hints (("Goal" :in-theory (enable ts-mp-state-at)))))
(defthmd ts-qmat-the-clear-sweep-zeros-exactly-its-visited-rows
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-rows pc))
      (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at (* 8 n) pins prior))
      (if (and (equal bank (ts-matrix-div-bank pc)) (< probe n)) 0 (ts-fr-word bank probe prior))))
 :hints (("Goal" :induct (ts-qmat-count n) :in-theory (union-theories '((:induction ts-qmat-count) zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-qmat-previous (:instance ts-qdata-every-clear-on-the-original-history-zeros-its-row-and-preserves-all-other-cells (row (1- n))))
      :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p ts-qmat-initial-state (:e binary-*) (:e <) (:e equal))
         (theory 'minimal-theory)))))
(local (defthmd ts-qmat-adjacent-rows
 (equal (ts-qdata-mac-start pc row 64) (ts-qdata-mac-start pc (1+ row) 0))
 :hints (("Goal" :in-theory (enable ts-qdata-mac-start)))))
(local (defthmd ts-qmat-first-row
 (equal (ts-qdata-mac-start pc 0 0) (* 8 (ts-qwalk-rows pc)))
 :hints (("Goal" :in-theory (enable ts-qdata-mac-start ts-qwalk-clear-end)))))
(local (defthmd ts-qmat-end
 (equal (ts-qdata-mac-start pc (ts-qwalk-rows pc) 0) (ts-qwalk-mac-end pc))
 :hints (("Goal" :in-theory (enable ts-qdata-mac-start ts-qwalk-mac-end ts-qwalk-clear-end ts-qwalk-rows)))))
(defun ts-qmat-prefix-word (n pc ell bank probe ram tape prior)
 (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
      (if (< probe n) (loghead 40 (ts-fq-dot (1- pc) ell probe ram tape)) 0)
      (ts-fr-word bank probe prior)))
(defthmd ts-qmat-every-completed-row-contains-its-trained-dot-and-the-unvisited-rows-are-zero
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-rows pc))
        (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc n 0) pins prior))
          (ts-qmat-prefix-word n pc ell bank probe ram tape prior)))
 :hints (("Goal" :induct (ts-qmat-count n) :in-theory (union-theories '((:induction ts-qmat-count) zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-qmat-previous
       (:instance ts-qdata-after-512-multiply-clocks-the-query-key-or-value-row-contains-its-complete-trained-dot (row (1- n)))
       (:instance ts-qdata-other-query-key-and-value-cells-retain-their-starting-contents-through-a-dot (row (1- n)) (col 64)))
     :cases ((and (equal bank (ts-matrix-div-bank pc)) (equal probe (1- n))))
     :in-theory (union-theories '(ts-qmat-prefix-word ts-qmat-adjacent-rows posp natp zp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :use (ts-qmat-rows-bound (:instance ts-qmat-the-clear-sweep-zeros-exactly-its-visited-rows (n (ts-qwalk-rows pc))))
     :in-theory (union-theories '(ts-qmat-first-row ts-qmat-prefix-word zp natp unsigned-byte-p integer-range-p (:e binary-*) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qmat-at-the-first-division-all-attention-rows-contain-their-trained-dots
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior)
        (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qwalk-mac-end pc) pins prior))
          (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
            (loghead 40 (ts-fq-dot (1- pc) ell probe ram tape)) (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qmat-rows-bound (:instance ts-qmat-every-completed-row-contains-its-trained-dot-and-the-unvisited-rows-are-zero (n (ts-qwalk-rows pc))))
   :in-theory (union-theories '(ts-qmat-end ts-qmat-prefix-word (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-qmat-ticks-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-qmat-ticks-divider-input-history
 (equal (ts-pr-division-pins (nth 0 pins) (nth 1 pins) (nth 2 pins) (ts-fb-ticks 63 3 pins) (nth 66 pins)
       (ts-fb-ticks 60 67 pins) (nth 127 pins)) (ts-fb-ticks 128 0 pins))
 :hints (("Goal" :use ((:instance ts-qmat-ticks-join (a 60) (b 1) (k 67)) (:instance ts-qmat-ticks-join (a 63) (b 62) (k 3)))
    :expand ((ts-fb-ticks 128 0 pins) (ts-fb-ticks 127 1 pins) (ts-fb-ticks 126 2 pins)
          (ts-fb-ticks 62 66 pins) (ts-fb-ticks 1 127 pins) (ts-fb-ticks 0 128 pins))
    :in-theory (union-theories '(ts-pr-division-pins ts-qn-window-pins (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-ticks-base (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-qmat-ticks-division-after
  (equal (ts-row-replay (ts-fb-ticks 128 0 pins) prior) (ts-mp-state-at 128 pins prior))
  :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0) (n 128)))
    :in-theory (union-theories '(ts-qmat-ticks-base (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthm ts-qmat-ticks-nth-cons
 (implies (natp i) (equal (nth i (cons a xs)) (if (zp i) a (nth (1- i) xs))))
 :hints (("Goal" :expand ((nth i (cons a xs))) :in-theory (enable nth)))))
(defun ts-qmat-record-p (pc row ell pos limit rec prior)
 (ts-pr-record-call ts-qv-row-entry-p (pc row ell pos limit) rec prior))
(local (defthmd ts-qmat-flat-record
 (implies (and (member-equal pc *ts-qv-dividers*) (ts-matrix-div-domain pc row ell pos limit)
      (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-nc-live-window-p 136 pins prior))
   (ts-qmat-record-p pc row ell pos limit (ts-scale-record pins) prior))
 :hints (("Goal" :use ((:instance ts-last-live-interval (k 0) (n 128)) (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 136) (i 128))
        (:instance ts-range-prefix-live (k 128) (n 8) (i 8)))
   :in-theory (union-theories '(ts-qmat-record-p ts-qv-row-entry-p ts-scale-record ts-qmat-ticks-nth-cons ts-qmat-ticks-base
      ts-qmat-ticks-divider-input-history ts-qmat-ticks-division-after ts-range-length ts-mp-env-at car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e zp) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-one-record
 (let* ((raw (ts-fr-word (ts-matrix-div-bank pc) row prior)) (after (ts-pr-run-record rec prior)))
 (implies (and (ts-qmat-record-p pc row ell pos limit rec prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe after)
      (if (and (equal bank (ts-matrix-div-bank pc)) (equal row probe))
         (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use ((:instance ts-qv-all-three-attention-projections-store-the-rounded-saturated-original-row-after-136-clocks
      (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec)) (digits (nth 3 rec)) (terminal (nth 4 rec)) (held (nth 5 rec))
      (store (nth 6 rec)) (clips (nth 7 rec))))
    :in-theory (union-theories '(ts-qmat-record-p ts-pr-run-record) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-one-flat-row
 (let ((raw (ts-fr-word (ts-matrix-div-bank pc) row prior)))
 (implies (and (member-equal pc *ts-qv-dividers*) (ts-matrix-div-domain pc row ell pos limit)
      (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 pins prior)) (ts-nc-live-window-p 136 pins prior)
      (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe (ts-mp-state-at 136 pins prior))
      (if (and (equal bank (ts-matrix-div-bank pc)) (equal row probe))
         (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use (ts-qmat-flat-record (:instance ts-qmat-one-record (rec (ts-scale-record pins)))
        ts-scale-the-136-clock-divider-record-ends-at-its-original-history-state) :in-theory (theory 'minimal-theory)
        :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-qmat-checked-scale-layout
 (let* ((pc (loghead 5 site)) (r (loghead 6 row)) (e (loghead 3 ell)) (p (loghead 7 pos)) (l (loghead 7 limit))
        (k (ts-qdata-scale-start pc r)))
  (implies (and (ts-qwalk-domain pc e p l) (ts-qdata-address-p pc r))
    (and (natp k) (<= k (ts-qwalk-end pc)) (natp (+ k 136)) (<= (+ k 136) (ts-qwalk-end pc))
       (ts-matrix-div-domain pc r e p l)
       (equal (ts-qwalk-coordinate pc k e p l) (ts-ds-coordinate pc 0 r e p l)))))
 :rule-classes nil))
(local (defthmd ts-qmat-scale-layout
 (let ((k (ts-qdata-scale-start pc row)))
  (implies (and (ts-qwalk-domain pc ell pos limit) (ts-qdata-address-p pc row))
    (and (natp k) (<= k (ts-qwalk-end pc)) (natp (+ k 136)) (<= (+ k 136) (ts-qwalk-end pc))
       (ts-matrix-div-domain pc row ell pos limit)
       (equal (ts-qwalk-coordinate pc k ell pos limit) (ts-ds-coordinate pc 0 row ell pos limit)))))
 :hints (("Goal" :use ((:instance ts-qmat-checked-scale-layout (site pc)))
     :in-theory (union-theories '(ts-qwalk-domain ts-matrix-div-domain ts-qdata-address-p acl2::loghead-identity member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e loghead) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-next-scale
 (equal (+ 136 (ts-qdata-scale-start pc row)) (ts-qdata-scale-start pc (1+ row))) :hints (("Goal" :in-theory (enable ts-qdata-scale-start)))))
(local (defthmd ts-qmat-zero-env
 (implies (natp k) (equal (ts-mp-env-at 0 (nthcdr k pins) (ts-mp-state-at k pins prior))
      (ts-qn-env (nth k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0)))
    :in-theory (union-theories '(ts-mp-env-at acl2::commutativity-of-+ acl2::unicity-of-0 fix natp (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qmat-end-natural (natp (ts-qwalk-end pc)) :hints (("Goal" :in-theory (enable ts-qwalk-end ts-qwalk-rows)))))
(local (defthmd ts-qmat-scaling-controls
 (let* ((k (ts-qdata-scale-start pc row)) (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row))
     (and (ts-nc-live-window-p 136 tail st) (ts-ds-aligned-p pc 0 row ell pos limit (ts-mp-env-at 0 tail st)))))
 :hints (("Goal" :use (ts-qmat-scale-layout ts-qmat-end-natural
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-qwalk-end pc)) (i (ts-qdata-scale-start pc row)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-qwalk-end pc)) (i (+ (ts-qdata-scale-start pc row) 136)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-qdata-scale-start pc row)) (n 136))
     (:instance ts-qwalk-one-entry-determines-every-cursor-and-both-engine-schedules-through-the-last-projection-row (n (ts-qdata-scale-start pc row))))
    :in-theory (union-theories '(ts-qdata-entry-p ts-qmat-zero-env ts-ds-aligned-p ts-resreg-state-p ts-ff-frame-aux-p
        ts-fp-the-safe-flag-predicate-reads-only-prior-registers (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qmat-each-scaled-row-on-the-original-history-stores-the-rounded-and-clipped-original-accumulator
 (let* ((k (ts-qdata-scale-start pc row)) (st (ts-mp-state-at k pins prior)) (dst (ts-matrix-div-bank pc))
        (raw (ts-fr-word dst row st)) (after (ts-mp-state-at (ts-qdata-scale-start pc (1+ row)) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe after)
      (if (and (equal bank dst) (equal row probe)) (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe st)))))
 :hints (("Goal" :use (ts-qmat-scale-layout ts-qmat-scaling-controls
      (:instance ts-qmat-one-flat-row (pins (nthcdr (ts-qdata-scale-start pc row) pins)) (prior (ts-mp-state-at (ts-qdata-scale-start pc row) pins prior))))
    :in-theory (union-theories '(ts-qdata-entry-p ts-qwalk-domain ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       acl2::commutativity-of-+ ts-qmat-next-scale (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-qmat-dot-word (pc ell probe ram tape) (loghead 40 (ts-fq-dot (1- pc) ell probe ram tape)))
(defun ts-qmat-projected-word (pc ell probe ram tape)
 (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc (ts-qmat-dot-word pc ell probe ram tape)))))
(defun ts-qmat-scale-word (n pc ell bank probe ram tape prior)
 (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
   (if (< probe n) (ts-qmat-projected-word pc ell probe ram tape) (ts-qmat-dot-word pc ell probe ram tape))
   (ts-fr-word bank probe prior)))
(local (defun ts-qmat-matches (n pc ell bank probe ram tape pins prior)
 (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-scale-start pc n) pins prior))
       (ts-qmat-scale-word n pc ell bank probe ram tape prior))))
(local (defun-sk ts-qmat-all-p (n pc ell ram tape pins prior)
 (forall address (implies (and (member-equal (car address) *ts-qa-banks*) (unsigned-byte-p 9 (cdr address)))
    (ts-qmat-matches n pc ell (car address) (cdr address) ram tape pins prior)))))
(local (defthmd ts-qmat-get
 (implies (and (ts-qmat-all-p n pc ell ram tape pins prior) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (ts-qmat-matches n pc ell bank probe ram tape pins prior))
 :hints (("Goal" :use ((:instance ts-qmat-all-p-necc (address (cons bank probe))))
    :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-first-scaling-row
 (equal (ts-qdata-scale-start pc 0) (ts-qwalk-mac-end pc))
 :hints (("Goal" :in-theory (enable ts-qdata-scale-start ts-qwalk-mac-end ts-qwalk-rows)))))
(local (defthmd ts-qmat-first-matches
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
    (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (ts-qmat-matches 0 pc ell bank probe ram tape pins prior))
 :hints (("Goal" :use (ts-qmat-at-the-first-division-all-attention-rows-contain-their-trained-dots)
    :in-theory (union-theories '(ts-qmat-matches ts-qmat-scale-word ts-qmat-dot-word ts-qmat-first-scaling-row
       unsigned-byte-p integer-range-p (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-base
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
    (ts-qmat-all-p 0 pc ell ram tape pins prior))
 :hints (("Goal" :use ((:instance ts-qmat-first-matches (bank (car (ts-qmat-all-p-witness 0 pc ell ram tape pins prior)))
         (probe (cdr (ts-qmat-all-p-witness 0 pc ell ram tape pins prior)))))
    :expand ((ts-qmat-all-p 0 pc ell ram tape pins prior)) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-wider-row (implies (unsigned-byte-p 6 row) (unsigned-byte-p 9 row))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-qmat-index-order
 (implies (and (ts-qdata-address-p pc row) (unsigned-byte-p 9 probe))
  (and (iff (< probe (1+ row)) (or (< probe row) (equal probe row))) (not (< row row))))
 :hints (("Goal" :in-theory (enable ts-qdata-address-p unsigned-byte-p integer-range-p)))))
(local (defthmd ts-qmat-address
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row))
   (and (unsigned-byte-p 9 row) (member-equal (ts-matrix-div-bank pc) *ts-qa-banks*) (< row (ts-qwalk-rows pc))))
 :hints (("Goal" :in-theory (union-theories '(ts-qdata-entry-p ts-qwalk-domain ts-qdata-address-p ts-qmat-wider-row ts-matrix-div-bank member-equal
      (:e ts-fr-weight-bank) car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qmat-step-matches
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (ts-qmat-all-p row pc ell ram tape pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (ts-qmat-matches (1+ row) pc ell bank probe ram tape pins prior))
 :hints (("Goal" :use (ts-qmat-address ts-qmat-index-order (:instance ts-qmat-get (n row))
       (:instance ts-qmat-get (n row) (bank (ts-matrix-div-bank pc)) (probe row))
       ts-qmat-each-scaled-row-on-the-original-history-stores-the-rounded-and-clipped-original-accumulator)
     :cases ((and (equal bank (ts-matrix-div-bank pc)) (equal probe row)))
     :in-theory (union-theories '(ts-qmat-matches ts-qmat-scale-word ts-qmat-projected-word ts-qmat-dot-word
        ts-qdata-address-p bitops::unsigned-byte-p-of-loghead (:t loghead)  (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-step-all
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (ts-qmat-all-p row pc ell ram tape pins prior))
       (ts-qmat-all-p (1+ row) pc ell ram tape pins prior))
 :hints (("Goal" :use ((:instance ts-qmat-step-matches (bank (car (ts-qmat-all-p-witness (1+ row) pc ell ram tape pins prior)))
       (probe (cdr (ts-qmat-all-p-witness (1+ row) pc ell ram tape pins prior)))))
      :expand ((ts-qmat-all-p (1+ row) pc ell ram tape pins prior))
      :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-scaled-prefix
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-rows pc))
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
       (ts-qmat-all-p n pc ell ram tape pins prior))
 :hints (("Goal" :induct (ts-qmat-count n) :in-theory (union-theories '((:induction ts-qmat-count) zp natp) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use ((:instance ts-qmat-previous (probe 0)) (:instance ts-qmat-step-all (row (1- n))))
      :in-theory (union-theories '(natp posp zp (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
     ("Subgoal *1/1" :use (ts-qmat-base) :in-theory (union-theories '(zp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-final-scale
 (equal (ts-qdata-scale-start pc (ts-qwalk-rows pc)) (ts-qwalk-end pc))
 :hints (("Goal" :in-theory (enable ts-qdata-scale-start ts-qwalk-mac-end ts-qwalk-end ts-qwalk-rows)))))
(defthmd ts-qmat-the-whole-clear-multiply-and-scale-pass-installs-the-complete-trained-attention-projection
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qwalk-end pc) pins prior))
      (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
           (ts-qmat-projected-word pc ell probe ram tape) (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qmat-rows-bound (:instance ts-qmat-scaled-prefix (n (ts-qwalk-rows pc)))
      (:instance ts-qmat-get (n (ts-qwalk-rows pc))))
    :in-theory (union-theories '(ts-qmat-matches ts-qmat-scale-word ts-qmat-final-scale (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-qmat-known-column
 (implies (and (unsigned-byte-p 6 col) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (signed-byte-p 16 (acl2::tp-read (list :n col) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance ts-head-logit-frame-realizes-reference-normalization-p-necc (column col) (frame prior) (normalized ram))
       (:instance acl2::signed-byte-p-logext (acl2::size 16) (acl2::size1 16) (acl2::i (ts-head-activation-column-word col prior))))
       :in-theory (union-theories '((:e posp) (:e natp) (:e integerp) (:e <) (:e nfix)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qmat-column-bounds
 (implies (and (posp n) (natp col) (<= (+ col n) 64))
  (and (unsigned-byte-p 6 col) (natp (1+ col)) (natp (1- n)) (<= (+ (1+ col) (1- n)) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(local (defun ts-qmat-column-count (n col) (if (zp n) col (ts-qmat-column-count (1- n) (1+ col)))))
(local (defthmd ts-qmat-typed-input-span
 (implies (and (natp n) (natp col) (<= (+ col n) 64) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
    (acl2::s14-a16-source-span-p n col :n ram (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :induct (ts-qmat-column-count n col)
    :in-theory (union-theories '((:induction ts-qmat-column-count) acl2::s14-a16-source-span-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-qmat-column-bounds ts-qmat-known-column)
      :in-theory (union-theories '(acl2::s14-a16-source-span-p natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-qmat-model-output (pc ell pos ram tape)
 (acl2::tp-run-plan (acl2::tp-project (ts-wr-role (1- pc)) :n (ts-matrix-div-bank pc) (ts-qwalk-rows pc) 64 (ts-qv-divisor pc) ell pos)
   ram (acl2::stories260k-fixed-rom) tape))
(local (fgl::def-fgl-thm ts-qmat-recover-signed-forty
 (implies (signed-byte-p 40 x) (equal (logext 40 (loghead 40 x)) x)) :rule-classes nil))
(local (defthmd ts-qmat-geometry
 (implies (member-equal pc *ts-qv-dividers*)
  (and (member-equal (ts-wr-role (1- pc)) acl2::*s14-trained-layout*) (natp (ts-qwalk-rows pc)) (integerp (ts-qv-divisor pc))
       (not (equal :n (ts-matrix-div-bank pc))) (not (member-eq (ts-matrix-div-bank pc) '(:rom :tape)))))
 :hints (("Goal" :in-theory (enable ts-qwalk-rows ts-qv-divisor ts-matrix-div-bank ts-fr-weight-bank ts-wr-role member-equal)))))
(local (defthmd ts-qmat-executable-projection
 (let* ((out (ts-qmat-model-output pc ell pos ram tape)) (dot (ts-fq-dot (1- pc) ell row ram tape))
        (res (acl2::tp-read (list (ts-matrix-div-bank pc) row) out (acl2::stories260k-fixed-rom) tape)))
 (implies (and (member-equal pc *ts-qv-dividers*) (natp row) (< row (ts-qwalk-rows pc)) (natp ell)
        (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (signed-byte-p 40 dot) (signed-byte-p 16 res) (equal res (acl2::s14-saturated-ratio dot (ts-qv-divisor pc))))))
 :hints (("Goal" :use (ts-qmat-geometry (:instance ts-qmat-typed-input-span (n 64) (col 0))
       (:instance acl2::s14-trained-project-every-row-equals-its-saturated-fixed-dot
         (acl2::w (ts-wr-role (1- pc))) (acl2::src :n) (acl2::dst (ts-matrix-div-bank pc)) (acl2::ell ell) (acl2::pos pos)
         (acl2::rows (ts-qwalk-rows pc)) (acl2::cols 64) (acl2::div (ts-qv-divisor pc)) (acl2::q row) (acl2::ram ram) (acl2::tape tape)))
    :in-theory (union-theories '(ts-qmat-model-output ts-fq-dot ts-fq-terms (:e natp) (:e posp) (:e integerp) (:e <) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qmat-the-physical-projection-contains-the-original-executable-program-results
 (let ((st (ts-mp-state-at (ts-qwalk-end pc) pins prior)) (out (ts-qmat-model-output pc ell pos ram tape)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe st)
    (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
      (loghead 40 (acl2::tp-read (list bank probe) out (acl2::stories260k-fixed-rom) tape)) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use (ts-qmat-the-whole-clear-multiply-and-scale-pass-installs-the-complete-trained-attention-projection
        (:instance ts-qmat-executable-projection (row probe)) (:instance ts-qmat-recover-signed-forty (x (ts-fq-dot (1- pc) ell probe ram tape))))
    :in-theory (union-theories '(ts-qdata-entry-p ts-qwalk-domain ts-matrix-div-domain ts-qmat-projected-word ts-qmat-dot-word
       ts-qv-rounded ts-pd-model-clip acl2::s14-saturated-ratio acl2::unsigned-byte-p-forward acl2::natp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
