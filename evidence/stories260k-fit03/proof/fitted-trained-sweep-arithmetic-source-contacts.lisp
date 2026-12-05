; Derive local sampled arithmetic source checks from the original sweep prefixes.
(in-package "SV")
(include-book "fitted-trained-local-arithmetic-source-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-tape-one-ticked-pin
 (equal (ts-fb-ticks 1 k pins) (list (nth k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks 1 k pins))
   :in-theory (union-theories '(ts-fb-ticks (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-tape-join-ticks
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))
(local (defthmd ts-tape-the-last-tick-splits-from-a-nonempty-prefix
 (implies (posp n)
   (equal (append (ts-fb-ticks (1- n) 0 pins) (list (nth (1- n) pins))) (ts-fb-ticks n 0 pins)))
 :hints (("Goal" :use ((:instance ts-tape-join-ticks (a (1- n)) (b 1) (k 0)))
   :in-theory (union-theories '(ts-tape-one-ticked-pin posp natp acl2::commutativity-of-+
      acl2::fold-consts-in-+ acl2::commutativity-2-of-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(defun ts-issue-indexed-contacts-p (n pins prior)
 (if (zp n) t
  (let* ((i (1- n)) (env (ts-mp-env-at i pins prior)))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) env) 0)
        (ts-exp-source-ready-p env) (ts-div-source-ready-p env)
        (ts-issue-indexed-contacts-p i pins prior)))))

(local (defthmd ts-issue-qualified-operands-compose-over-adjacent-clocks
 (equal (ts-exp-contacts-p (append a b) prior)
    (and (ts-exp-contacts-p a prior) (ts-exp-contacts-p b (ts-row-replay a prior))))
 :hints (("Goal" :induct (ts-row-replay a prior)
  :in-theory (union-theories '((:induction ts-row-replay) ts-exp-contacts-p ts-row-replay binary-append
      endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))

(local (defun ts-issue-count (n) (if (zp n) 0 (1+ (ts-issue-count (1- n))))))

(defthmd ts-issue-indexed-operands-agree-with-the-qualified-list-history
 (implies (natp n)
  (equal (ts-exp-contacts-p (ts-fb-ticks n 0 pins) prior) (ts-issue-indexed-contacts-p n pins prior)))
 :hints (("Goal" :induct (ts-issue-count n)
  :in-theory (union-theories '((:induction ts-issue-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-tape-the-last-tick-splits-from-a-nonempty-prefix
    (:instance ts-issue-qualified-operands-compose-over-adjacent-clocks
      (a (ts-fb-ticks (1- n) 0 pins)) (b (list (nth (1- n) pins))))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n (1- n)) (k 0)))
   :expand ((ts-issue-indexed-contacts-p n pins prior) (ts-mp-state-at 0 pins prior)
       (:free (st) (ts-exp-contacts-p (list (nth (1- n) pins)) st))
       (:free (st) (ts-exp-contacts-p nil st)))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env ts-qn-bits-p natp posp zp acl2::unicity-of-0 fix-of-number
        car-cons cdr-cons endp (:type-prescription ts-issue-indexed-contacts-p) (:type-prescription ts-exp-contacts-p)
        (:e endp) (:e consp) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(natp zp ts-issue-indexed-contacts-p ts-fb-ticks
       ts-exp-contacts-p endp (:e endp) (:e zp)) (theory 'minimal-theory)))))

(defthmd ts-issue-only-the-newly-reached-clock-needs-an-operand-proof
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior)
        (ts-exp-contacts-p (ts-fb-ticks i 0 pins) prior)
        (ts-div-source-ready-p (ts-mp-env-at i pins prior))
        (ts-exp-source-ready-p (ts-mp-env-at i pins prior)))
    (ts-exp-contacts-p (ts-fb-ticks (1+ i) 0 pins) prior))
 :hints (("Goal" :use ( (:instance ts-issue-indexed-operands-agree-with-the-qualified-list-history (n i))
       (:instance ts-issue-indexed-operands-agree-with-the-qualified-list-history (n (1+ i))))
    :expand ((ts-issue-indexed-contacts-p (1+ i) pins prior) (ts-nc-live-window-p (1+ i) pins prior))
    :in-theory (union-theories '(natp posp zp acl2::associativity-of-+ acl2::fold-consts-in-+
       acl2::unicity-of-0 fix-of-number (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-grid-layout-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (probe (loghead 10 q)) (hprobe (loghead 4 z)))
   (implies (<= col pos) (ts-grid-layout head col pos probe hprobe))) :rule-classes nil))
(local (defthmd ts-grid-layout-holds
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 10 probe) (unsigned-byte-p 4 hprobe))
    (ts-grid-layout head col pos probe hprobe))
 :hints (("Goal" :use ((:instance ts-grid-layout-bits (h head) (c col) (p pos) (q probe) (z hprobe)))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-grid-probe-10 (implies (unsigned-byte-p 10 probe) (and (natp probe) (< probe 1024)))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-grid-probe-4 (implies (unsigned-byte-p 4 probe) (and (natp probe) (< probe 16)))
 :hints (("Goal" :in-theory (enable natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-grid-head-bounds
 (implies (ts-cell-coordinates-p head col ell pos limit) (and (natp head) (< head 16) (unsigned-byte-p 4 head) (natp col)))
 :hints (("Goal" :in-theory (enable ts-cell-coordinates-p natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-grid-words
 (implies (ts-cell-coordinates-p head col ell pos limit) (and (natp head) (< head 16) (unsigned-byte-p 4 head) (natp (logapp 7 col head)) (< (logapp 7 col head) 1024)))
 :hints (("Goal" :use (ts-grid-head-bounds (:instance ts-grid-layout-holds (probe 0) (hprobe 0)) (:instance ts-grid-probe-10 (probe (logapp 7 col head))))
  :in-theory (union-theories '(ts-grid-layout (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-grid-zero-bits
 (let ((pos (loghead 7 p)) (probe (loghead 10 a)) (hprobe (loghead 4 h)))
   (and (not (ts-grid-passed 0 probe pos)) (equal (ts-grid-count-for-head 0 hprobe pos) 0))) :rule-classes nil))

(local (fgl::def-fgl-thm ts-probs-cell-rank-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (probe (loghead 10 a)) (head-probe (loghead 4 b)))
  (implies (<= col pos) (ts-probs-cell-select-p head col pos probe head-probe))) :rule-classes nil))
(local (defthmd ts-probs-cell-rank
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 10 probe) (unsigned-byte-p 4 head-probe))
   (ts-probs-cell-select-p head col pos probe head-probe))
 :hints (("Goal" :use ((:instance ts-probs-cell-rank-bits (h head) (c col) (p pos) (a probe) (b head-probe)))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-probs-score-at
 (implies (and (ts-probs-score-rows-p n st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ard-word :score probe st) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-probs-score-rows-p n st prior)
  :in-theory (union-theories '(natp zp ts-probs-score-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-probs-prob-at
 (implies (and (ts-probs-probability-rows-p n rank pos st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ard-word :prob probe st) (ts-probs-expected rank pos probe prior)))
 :hints (("Goal" :induct (ts-probs-probability-rows-p n rank pos st prior)
  :in-theory (union-theories '(natp zp ts-probs-probability-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-probs-sum-at
 (implies (and (ts-probs-head-rows-p n rank pos st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ahead-word :sum 40 probe st) (ts-probs-head rank pos probe prior)))
 :hints (("Goal" :induct (ts-probs-head-rows-p n rank pos st prior)
  :in-theory (union-theories '(natp zp ts-probs-head-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-probs-max-at
 (implies (and (ts-probs-head-rows-p n rank pos st prior) (natp n) (natp probe) (< probe n))
    (equal (ts-ahead-word :max 48 probe st) (ts-ahead-word :max 48 probe prior)))
 :hints (("Goal" :induct (ts-probs-head-rows-p n rank pos st prior)
  :in-theory (union-theories '(natp zp ts-probs-head-rows-p) (theory 'minimal-theory)))
 ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-probs-fold-bounded
 (implies (unsigned-byte-p 40 (ts-ahead-word :sum 40 head prior)) (unsigned-byte-p 40 (ts-probs-fold n head prior)))
 :hints (("Goal" :expand ((ts-probs-fold n head prior))
    :in-theory (enable ts-padd-word bitops::unsigned-byte-p-of-loghead) :do-not-induct t))))
(local (defthmd ts-probs-fold-next
 (implies (natp col) (equal (ts-probs-fold (1+ col) head prior)
   (ts-padd-word (ts-probs-fold col head prior) (ts-probs-reference head col prior))))
 :hints (("Goal" :expand ((ts-probs-fold (1+ col) head prior))
   :in-theory (e/d (natp zp) (ts-probs-fold ts-probs-reference ts-padd-word))))))


(local (defthmd ts-probs-start-cell-words
 (let ((r (ts-grid-rank head col pos)))
  (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior) (ts-probs-all-rows-p r pos st prior))
   (and (ts-hmax-inputs head col st)
        (unsigned-byte-p 40 (ts-ahead-word :sum 40 head st))
        (equal (ts-ahead-word :sum 40 head st) (ts-probs-fold col head prior))
        (equal (ts-esub-original head col st) (ts-esub-original head col prior)))))
 :hints (("Goal" :use (ts-grid-words (:instance ts-probs-cell-rank (probe 0) (head-probe 0))
   (:instance ts-probs-fold-bounded (n col))
   (:instance ts-probs-score-at (n 1024) (probe (logapp 7 col head)))
   (:instance ts-probs-max-at (n 16) (rank (ts-grid-rank head col pos)) (probe head))
   (:instance ts-probs-sum-at (n 16) (rank (ts-grid-rank head col pos)) (probe head)))
  :in-theory (union-theories '(ts-probs-inputs ts-probs-all-rows-p ts-probs-head ts-probs-cell-select-p ts-esub-original ts-hmax-inputs
   (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-probs-one-probability
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p r pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (unsigned-byte-p 10 probe))
 (equal (ts-ard-word :prob probe (ts-mp-state-at 24 ps st)) (ts-probs-expected (1+ r) pos probe prior))))
 :hints (("Goal" :cases ((equal probe (logapp 7 col head)))
 :use (ts-probs-start-cell-words ts-grid-probe-10 (:instance ts-probs-cell-rank (head-probe 0))
    (:instance ts-probs-prob-at (n 1024) (rank (ts-grid-rank head col pos)))
    (:instance ts-pcell-the-24-clock-body-updates-only-the-selected-probability-from-the-original-score-difference (pins ps) (prior st)))
 :in-theory (union-theories '(ts-probs-all-rows-p ts-probs-reference ts-probs-expected ts-probs-cell-select-p (:e natp) (:e unsigned-byte-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-probs-one-sum
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior) (ts-probs-all-rows-p r pos st prior)
     (ts-prob-cell-entry head col ell pos limit ps st) (unsigned-byte-p 4 probe))
  (equal (ts-ahead-word :sum 40 probe (ts-mp-state-at 24 ps st)) (ts-probs-head (1+ r) pos probe prior))))
 :hints (("Goal" :cases ((equal probe head))
 :use (ts-probs-start-cell-words ts-grid-probe-4 ts-grid-head-bounds ts-probs-fold-next
  (:instance ts-probs-cell-rank (probe 0) (head-probe probe)) (:instance ts-probs-sum-at (n 16) (rank (ts-grid-rank head col pos)))
  (:instance ts-pcell-the-24-live-clocks-update-only-the-selected-head-sum-by-adding-the-trained-exponential (bank :sum) (pins ps) (prior st)))
  :in-theory (union-theories '(ts-probs-all-rows-p ts-probs-reference ts-probs-head ts-probs-cell-select-p (:e natp) (:e member-equal) (:e ts-ahead-width)
   (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-probs-count (n) (if (zp n) 0 (1+ (ts-probs-count (1- n))))))
(local (defthmd ts-probs-index
 (implies (posp n) (and (natp (1- n)) (implies (<= n 16) (unsigned-byte-p 4 (1- n)))
    (implies (<= n 1024) (unsigned-byte-p 10 (1- n)))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-probs-one-score
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p (ts-grid-rank head col pos) pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (unsigned-byte-p 10 probe))
  (equal (ts-ard-word :score probe (ts-mp-state-at 24 ps st)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :use (ts-probs-start-cell-words ts-grid-probe-10 (:instance ts-probs-score-at (n 1024))
  (:instance ts-pcell-all-24-clocks-preserve-every-scaled-score-row (pins ps) (prior st)))
  :in-theory (union-theories '(ts-probs-all-rows-p (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-probs-one-max
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p (ts-grid-rank head col pos) pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (unsigned-byte-p 4 probe))
  (equal (ts-ahead-word :max 48 probe (ts-mp-state-at 24 ps st)) (ts-ahead-word :max 48 probe prior)))
 :hints (("Goal" :use (ts-probs-start-cell-words ts-grid-probe-4 (:instance ts-probs-max-at (n 16) (rank (ts-grid-rank head col pos)))
  (:instance ts-pcell-the-24-live-clocks-update-only-the-selected-head-sum-by-adding-the-trained-exponential (bank :max) (pins ps) (prior st)))
  :in-theory (union-theories '(ts-probs-all-rows-p (:e natp) (:e ts-ahead-width) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-probs-score-advance
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p r pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (natp n) (<= n 1024))
  (ts-probs-score-rows-p n (ts-mp-state-at 24 ps st) prior)))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index (:instance ts-probs-one-score (probe (1- n)))) :expand ((:free (s) (ts-probs-score-rows-p n s prior)))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((:free (s) (ts-probs-score-rows-p 0 s prior)))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-prob-advance
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p r pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (natp n) (<= n 1024))
  (ts-probs-probability-rows-p n (1+ r) pos (ts-mp-state-at 24 ps st) prior)))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index (:instance ts-probs-one-probability (probe (1- n)))) :expand ((:free (r s) (ts-probs-probability-rows-p n r pos s prior)))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((:free (r s) (ts-probs-probability-rows-p 0 r pos s prior)))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-head-advance
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p r pos st prior) (ts-prob-cell-entry head col ell pos limit ps st) (natp n) (<= n 16))
  (ts-probs-head-rows-p n (1+ r) pos (ts-mp-state-at 24 ps st) prior)))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index (:instance ts-probs-one-sum (probe (1- n))) (:instance ts-probs-one-max (probe (1- n)))) :expand ((:free (r s) (ts-probs-head-rows-p n r pos s prior)))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((:free (r s) (ts-probs-head-rows-p 0 r pos s prior)))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))


(local (defthmd ts-probs-advance-all
 (let ((r (ts-grid-rank head col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
   (ts-probs-all-rows-p r pos st prior) (ts-prob-cell-entry head col ell pos limit ps st))
  (ts-probs-all-rows-p (1+ r) pos (ts-mp-state-at 24 ps st) prior)))
 :hints (("Goal" :use ((:instance ts-probs-score-advance (n 1024)) (:instance ts-probs-prob-advance (n 1024))
       (:instance ts-probs-head-advance (n 16)))
 :in-theory (union-theories '(ts-probs-all-rows-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-probs-order-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
  (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-probs-order-holds
 (implies (ts-cell-coordinates-p head col ell pos limit) (ts-probs-order head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-probs-order-bits (h head) (c col) (p pos) (l ell) (e limit)))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthmd ts-probs-shift-clock
 (implies (natp k) (and (equal (nth 24 (nthcdr k pins)) (nth (+ k 24) pins))
  (equal (ts-mp-state-at 24 (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k 24) pins prior))))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
  commutativity-of-+ (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-zero-head
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 4 probe)) (equal (ts-probs-head 0 pos probe prior) (ts-ahead-word :sum 40 probe prior)))
 :hints (("Goal" :use ((:instance ts-grid-zero-bits (p pos) (a 0) (h probe)))
 :expand ((ts-probs-fold 0 probe prior))
 :in-theory (union-theories '(ts-probs-head acl2::loghead-identity (:e loghead) (:e equal) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-zero-probability
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 10 probe)) (equal (ts-probs-expected 0 pos probe prior) (ts-ard-word :prob probe prior)))
 :hints (("Goal" :use ((:instance ts-grid-zero-bits (p pos) (a probe) (h 0)))
 :in-theory (union-theories '(ts-probs-expected acl2::loghead-identity (:e loghead)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-init-score
 (implies (and (natp n) (<= n 1024)) (ts-probs-score-rows-p n prior prior))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index )
   :expand ((ts-probs-score-rows-p n prior prior))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((ts-probs-score-rows-p 0 prior prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-init-probability
 (implies (and (unsigned-byte-p 7 pos) (natp n) (<= n 1024)) (ts-probs-probability-rows-p n 0 pos prior prior))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index (:instance ts-probs-zero-probability (probe (1- n))))
   :expand ((ts-probs-probability-rows-p n 0 pos prior prior))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((ts-probs-probability-rows-p 0 0 pos prior prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-init-head
 (implies (and (unsigned-byte-p 7 pos) (natp n) (<= n 16)) (ts-probs-head-rows-p n 0 pos prior prior))
 :hints (("Goal" :induct (ts-probs-count n) :in-theory (union-theories '((:induction ts-probs-count) natp zp) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use (ts-probs-index (:instance ts-probs-zero-head (probe (1- n))))
   :expand ((ts-probs-head-rows-p n 0 pos prior prior))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/1" :expand ((ts-probs-head-rows-p 0 0 pos prior prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-probs-parent-start
 (let ((h (ts-aclr-prev-head head col)) (c (ts-aclr-prev-col col pos)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (not (ts-aclr-first head col))
    (ts-probs-end-of-cell h c ell pos limit pins prior))
  (ts-probs-prefix head col ell pos limit pins prior)))
 :hints (("Goal" :use ts-probs-order-holds
 :in-theory (union-theories '(ts-probs-order ts-probs-end-of-cell ts-probs-prefix) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))

(defun ts-issue-probability-start-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit)
      (ts-resreg-state-p (ts-eprob-point 47 0 0 0 ell pos limit) (nth 0 pins) prior)))

(local (defthmd ts-issue-a-fully-reached-probability-cell-has-its-24-pin-window
 (let ((k (ts-probs-time head col pos)))
  (implies (and (ts-cell-coordinates-p head col ell pos limit)
        (ts-probs-prefix head col ell pos limit pins prior)
        (ts-nc-live-window-p (+ k 24) pins prior))
    (ts-prob-cell-entry head col ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-probs-order-holds
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-probs-time head col pos)) (n 24))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n 24) (i 8) (pins (nthcdr (ts-probs-time head col pos) pins))
       (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior))))
   :in-theory (union-theories '(ts-prob-cell-entry ts-esub-entry ts-probs-order ts-probs-prefix
       acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::unicity-of-0 fix-of-number
       acl2::commutativity-of-+ (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-a-fully-reached-probability-cell-advances-the-matrix-and-controller
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs head col prior)
     (ts-nc-live-window-p (+ (ts-probs-time head col pos) 24) pins prior)
     (ts-probs-prefix head col ell pos limit pins prior))
   (ts-probs-end-of-cell head col ell pos limit pins prior))
 :hints (("Goal" :use (ts-issue-a-fully-reached-probability-cell-has-its-24-pin-window
     ts-probs-order-holds (:instance ts-probs-shift-clock (k (ts-probs-time head col pos)))
     (:instance ts-probs-start-cell-words (st (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-probs-advance-all (st (ts-mp-state-at (ts-probs-time head col pos) pins prior))
                (ps (nthcdr (ts-probs-time head col pos) pins)))
     (:instance ts-pcell-a-single-24-clock-entry-advances-to-the-next-causal-score-or-the-value-sweep
       (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior)) (pins (nthcdr (ts-probs-time head col pos) pins))))
    :in-theory (union-theories '(ts-probs-end-of-cell ts-probs-prefix ts-probs-order) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-first-probability-cell-starts-with-its-original-state
 (implies (and (ts-issue-probability-start-p ell pos limit pins prior)
      (ts-cell-coordinates-p head col ell pos limit) (ts-aclr-first head col))
   (ts-probs-prefix head col ell pos limit pins prior))
 :hints (("Goal" :use (ts-probs-order-holds (:instance ts-probs-init-score (n 1024))
      (:instance ts-probs-init-probability (n 1024)) (:instance ts-probs-init-head (n 16)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-probs-prefix ts-probs-order ts-issue-probability-start-p ts-probs-all-rows-p
         (:e natp) (:e zp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-a-reached-cell-has-the-immediate-predecessor-window
 (let ((k (ts-probs-time head col pos)) (h (ts-aclr-prev-head head col)) (c (ts-aclr-prev-col col pos)))
  (implies (and (ts-cell-coordinates-p head col ell pos limit) (not (ts-aclr-first head col))
      (ts-nc-live-window-p (+ k 24) pins prior))
    (and (ts-cell-coordinates-p h c ell pos limit) (ts-nc-live-window-p (+ (ts-probs-time h c pos) 24) pins prior))))
 :hints (("Goal" :use (ts-probs-order-holds
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ (ts-probs-time head col pos) 24)) (i (ts-probs-time head col pos))))
  :in-theory (union-theories '(ts-probs-order natp acl2::commutativity-of-+ acl2::fold-consts-in-+
     acl2::unicity-of-0 fix-of-number (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-completed-causal-probability-cells-need-only-the-pins-through-their-own-end
 (implies (and (ts-issue-probability-start-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
       (ts-probs-inputs-through head col pos prior)
       (ts-nc-live-window-p (+ (ts-probs-time head col pos) 24) pins prior))
   (ts-probs-end-of-cell head col ell pos limit pins prior))
 :hints (("Goal" :induct (ts-probs-inputs-through head col pos prior)
   :in-theory (union-theories '((:induction ts-probs-inputs-through)) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-issue-a-reached-cell-has-the-immediate-predecessor-window ts-probs-parent-start
      ts-issue-a-fully-reached-probability-cell-advances-the-matrix-and-controller)
   :expand ((ts-probs-inputs-through head col pos prior))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use (ts-issue-the-first-probability-cell-starts-with-its-original-state
      ts-issue-a-fully-reached-probability-cell-advances-the-matrix-and-controller)
   :expand ((ts-probs-inputs-through head col pos prior))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/3" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/4" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/5" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/6" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/7" :expand ((ts-probs-inputs-through head col pos prior)) :in-theory (theory 'minimal-theory))))

(defthmd ts-issue-the-current-probability-cell-is-reached-without-assuming-future-clocks
 (implies (and (ts-issue-probability-start-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit)
        (ts-probs-inputs-through head col pos prior) (ts-nc-live-window-p (ts-probs-time head col pos) pins prior))
   (ts-probs-prefix head col ell pos limit pins prior))
 :hints (("Goal" :cases ((ts-aclr-first head col))
   :use (ts-probs-order-holds ts-issue-the-first-probability-cell-starts-with-its-original-state ts-probs-parent-start
      (:instance ts-issue-completed-causal-probability-cells-need-only-the-pins-through-their-own-end
         (head (ts-aclr-prev-head head col)) (col (ts-aclr-prev-col col pos))))
   :expand ((ts-probs-inputs-through head col pos prior))
   :in-theory (union-theories '(ts-probs-order) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-elu-word-64 (unsigned-byte-p 64 (ts-esub-original head col prior))
 :hints (("Goal" :in-theory (enable ts-esub-original ts-gap-word bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd ts-issue-subtraction-entry-prepares-the-reference-exponential-test
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (ts-issue-elu-entry-p head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (
    ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score
    ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 8) (j 0))
    (:instance ts-elu-word-64))
   :in-theory (union-theories '(ts-issue-elu-entry-p ts-esub-entry acl2::nth-of-nthcdr acl2::nfix-when-natp
        (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-inputs-through-includes-the-current-probability-cell
 (implies (ts-probs-inputs-through head col pos prior) (ts-probs-inputs head col prior))
 :hints (("Goal" :expand ((ts-probs-inputs-through head col pos prior))
    :in-theory (theory 'minimal-theory) :do-not-induct t))))

(defthmd ts-issue-the-probability-sweep-supplies-the-original-score-difference-at-the-exponential-clock
 (let* ((begin (ts-probs-time head col pos)) (issue (+ 9 begin)) (env (ts-mp-env-at issue pins prior)))
  (implies (and (ts-issue-probability-start-p ell pos limit pins prior)
         (ts-cell-coordinates-p head col ell pos limit) (ts-probs-inputs-through head col pos prior)
         (ts-nc-live-window-p (1+ issue) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     ts-probs-order-holds ts-issue-the-current-probability-cell-is-reached-without-assuming-future-clocks
     ts-issue-inputs-through-includes-the-current-probability-cell
     (:instance ts-probs-start-cell-words (st (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 10 (ts-probs-time head col pos))) (i (ts-probs-time head col pos)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-probs-time head col pos)) (n 10))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10) (i 8)
        (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-issue-subtraction-entry-prepares-the-reference-exponential-test
        (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 2)
        (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-issue-the-reached-attention-exponential-prefix-supplies-its-source-words (i 1)
        (pins (nthcdr 8 (nthcdr (ts-probs-time head col pos) pins)))
        (prior (ts-mp-state-at 8 (nthcdr (ts-probs-time head col pos) pins) (ts-mp-state-at (ts-probs-time head col pos) pins prior))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k 8) (j 1)
        (pins (nthcdr (ts-probs-time head col pos) pins)) (prior (ts-mp-state-at (ts-probs-time head col pos) pins prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k (ts-probs-time head col pos)) (j 9)))
   :in-theory (union-theories '(ts-probs-order ts-probs-prefix ts-esub-entry acl2::nth-of-nthcdr acl2::nfix-when-natp
      natp acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
      acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defun ts-vns-count (n) (if (zp n) 0 (1+ (ts-vns-count (1- n))))))
(local (defthmd ts-vns-one-input
 (implies (and (natp row) (natp probe) (<= row probe) (< probe end)
               (natp end) (ts-vns-inputs-p end row prior))
   (ts-vns-input-p probe prior))
 :hints (("Goal" :induct (ts-vns-count end)
   :in-theory (union-theories '((:induction ts-vns-count) natp zp ts-vns-inputs-p) (theory 'minimal-theory)))
  ("Subgoal *1/2" :cases ((equal probe (1- end))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-row-widths
 (implies (and (natp row) (< row 64))
    (and (unsigned-byte-p 6 row) (unsigned-byte-p 9 row) (unsigned-byte-p 4 (logtail 3 row))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp bitops::unsigned-byte-p-of-logtail)))))
(local (defthmd ts-vns-first-row-ready
 (implies (ts-vns-entry-p row ell pos limit pins prior)
  (and (ts-vnc-row-entry-p row ell pos limit pins prior) (ts-vns-input-p row prior)))
 :hints (("Goal" :use (ts-vns-row-widths (:instance ts-vns-one-input (end 64) (probe row)))
  :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p ts-vnc-row-entry-p ts-vnc-domain
        (:e unsigned-byte-p) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-first-row
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (unsigned-byte-p 9 probe) (unsigned-byte-p 4 head))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next)
          (if (equal probe row) (ts-vns-normalized row prior) (ts-ard-word :att probe prior)))
        (equal (ts-ahead-word :sum 40 head next) (ts-ahead-word :sum 40 head prior))
        (ts-resreg-state-p (if (< row 63) (ts-vnc-coordinate 0 (1+ row) ell pos limit)
                           (ts-awalk-point 53 0 0 0 0 ell pos limit))
         (nth 128 pins) next))))
 :hints (("Goal" :use (ts-vns-first-row-ready
   ts-vnr-one-live-row-writes-the-original-weighted-average-and-preserves-every-other-attention-word
   ts-vnr-at-retirement-the-controller-advances-to-the-next-row-or-output-projection
   (:instance ts-vnr-all-128-clocks-preserve-the-head-denominators (n 128)))
  :in-theory (union-theories '(ts-vns-input-p ts-vns-normalized (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-first-row-leaves-later-numerators-and-denominators
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
               (natp probe) (< row probe) (< probe 64))
  (let ((next (ts-mp-state-at 128 pins prior)))
   (and (equal (ts-ard-word :att probe next) (ts-ard-word :att probe prior))
        (equal (ts-ahead-word :sum 40 (logtail 3 probe) next)
               (ts-ahead-word :sum 40 (logtail 3 probe) prior)))))
 :hints (("Goal" :use ((:instance ts-vns-first-row (head (logtail 3 probe)))
    (:instance ts-vns-row-widths (row probe)))
  :in-theory (union-theories '(natp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-next-inputs
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (ts-nc-live-window-p 128 pins prior)
              (natp end) (<= end 64))
  (ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :induct (ts-vns-count end)
   :in-theory (union-theories '((:induction ts-vns-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vns-first-row-leaves-later-numerators-and-denominators (probe (1- end)))
       (:instance ts-vns-one-input (end 64) (probe (1- end))))
    :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(ts-vns-entry-p ts-vns-input-p natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vns-inputs-p end (1+ row) (ts-mp-state-at 128 pins prior)))
    :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vns-next-entry
 (implies (and (ts-vns-entry-p row ell pos limit pins prior) (< row 63)
               (ts-nc-live-window-p 128 pins prior))
    (ts-vns-entry-p (1+ row) ell pos limit (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))
 :hints (("Goal" :use ((:instance ts-vns-first-row (head 0) (probe 0)) (:instance ts-vns-next-inputs (end 64)))
   :in-theory (union-theories '(ts-vns-entry-p acl2::nth-of-nthcdr natp
        (:e unsigned-byte-p) (:e <) (:e zp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vns-induct (n row pins prior)
 (if (zp n) (list row pins prior)
  (ts-vns-induct (1- n) (1+ row) (nthcdr 128 pins) (ts-mp-state-at 128 pins prior)))))
(local (defthmd ts-vns-row-arithmetic
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
  (and (natp (1- n)) (natp (1+ row)) (< row 64) (<= (+ (1+ row) (1- n)) 64)
       (equal (+ (1+ row) (1- n)) (+ row n)) (natp (* 128 n)) (natp (* 128 (1- n)))
       (<= 128 (* 128 n)) (equal (+ 128 (* 128 (1- n))) (* 128 n))
       (implies (< 1 n) (< row 63))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-vns-entry-row-is-natural
 (implies (ts-vns-entry-p row ell pos limit pins prior) (and (natp row) (< row 64)))
 :hints (("Goal" :in-theory (union-theories '(ts-vns-entry-p) (theory 'minimal-theory))))))
(local (defthmd ts-vns-clock-arithmetic
 (implies (posp n)
  (and (natp (* 128 n)) (natp (* 128 (1- n))) (<= 128 (* 128 n))
       (equal (+ 128 (* 128 (1- n))) (* 128 n))))
 :hints (("Goal" :in-theory (enable natp posp)))))
(local (defthmd ts-vns-suffix-bridges
 (let ((rest (* 128 (1- n))) (clocks (* 128 n))
       (shifted (nthcdr 128 pins)) (next (ts-mp-state-at 128 pins prior)))
  (implies (and (posp n) (ts-nc-live-window-p clocks pins prior))
    (and (ts-nc-live-window-p 128 pins prior) (ts-nc-live-window-p rest shifted next)
         (equal (ts-mp-state-at rest shifted next) (ts-mp-state-at clocks pins prior))
         (equal (nth rest shifted) (nth clocks pins)))))
 :hints (("Goal" :use (ts-vns-clock-arithmetic
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 128 n)) (i 128))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 128) (n (* 128 (1- n))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 128) (j (* 128 (1- n)))))
  :in-theory (union-theories '(acl2::commutativity-of-+ acl2::nth-of-nthcdr acl2::nfix-when-natp (:e natp) (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-selected-head-ready
 (implies (and (natp h) (natp n) (< h n) (ts-vns-heads-ready-p n prior))
  (ts-vns-head-ready-p h prior))
 :hints (("Goal" :induct (ts-vns-count n)
     :in-theory (union-theories '((:induction ts-vns-count) ts-vns-heads-ready-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal h (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-head-and-time-bounds
 (implies (and (ts-rwalk-domain ell pos limit) (natp row) (< row 64))
   (and (natp (ts-vwalk-span pos)) (unsigned-byte-p 9 row) (unsigned-byte-p 4 (logtail 3 row))
        (natp (logtail 3 row)) (< (logtail 3 row) 8)))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 3) (acl2::size 3) (acl2::i row)))
    :in-theory (e/d (ts-vwalk-span ts-rwalk-domain natp unsigned-byte-p integer-range-p
               bitops::logtail-natp) (bitops::unsigned-byte-p-of-logtail))))))
(local (defthmd ts-vns-fold-fits-the-weighted-value-word
 (unsigned-byte-p 56 (ts-vdot-fold n head component ell prior))
 :hints (("Goal" :expand ((ts-vdot-fold n head component ell prior))
   :in-theory (union-theories '(ts-vdot-signed-update bitops::unsigned-byte-p-of-loghead
          (:e unsigned-byte-p) (:e nfix) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-value-numerator-and-head-sum
 (let ((at (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (natp row) (< row 64))
   (and (equal (ts-ard-word :att row at)
       (ts-vdot-fold (1+ pos) (logtail 3 row) (loghead 3 row) ell prior))
        (equal (ts-ahead-word :sum 40 (logtail 3 row) at)
               (ts-ahead-word :sum 40 (logtail 3 row) prior)))))
 :hints (("Goal" :use (ts-vns-head-and-time-bounds
     (:instance ts-vdot-at-normalization-entry-every-weighted-value-fold-matches-the-fitted-attention-ram (probe row))
     (:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
       (n (ts-vwalk-span pos)) (probe 0) (head (logtail 3 row)) (v t)))
  :in-theory (union-theories '(ts-vframe-entry-p (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-value-produced-binary-weighted-words-and-positive-head-sums
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (ts-vns-heads-ready-p 8 prior) (natp row) (< row 64))
    (ts-vns-input-p row (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 :hints (("Goal" :use (ts-vns-value-numerator-and-head-sum ts-vns-head-and-time-bounds
       (:instance ts-vns-selected-head-ready (n 8) (h (logtail 3 row)))
       (:instance ts-vns-fold-fits-the-weighted-value-word (n (1+ pos)) (head (logtail 3 row)) (component (loghead 3 row))))
  :in-theory (union-theories '(ts-vns-input-p ts-vns-head-ready-p ts-vframe-entry-p (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vns-all-value-produced-numerators-and-denominators
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
       (ts-vns-heads-ready-p 8 prior) (natp n) (<= n 64))
   (ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
 :hints (("Goal" :induct (ts-vns-count n)
      :in-theory (union-theories '((:induction ts-vns-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-vns-value-produced-binary-weighted-words-and-positive-head-sums (row (1- n))))
   :expand ((ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
   :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-vns-inputs-p n 0 (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
   :in-theory (union-theories '(natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vns-span-natural
 (implies (ts-rwalk-domain ell pos limit) (natp (ts-vwalk-span pos)))
 :hints (("Goal" :in-theory (enable ts-rwalk-domain ts-vwalk-span natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vns-first-pin-of-the-suffix
 (implies (natp k) (equal (nth 0 (nthcdr k pins)) (nth k pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-vns-value-entry
 (let* ((start (ts-vwalk-span pos)) (at (ts-mp-state-at start pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
       (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior))
    (ts-vns-entry-p 0 ell pos limit (nthcdr start pins) at)))
 :hints (("Goal" :use ((:instance ts-vns-all-value-produced-numerators-and-denominators (n 64))
       (:instance ts-vwalk-all-value-sums-reach-normalization-after-the-exact-scheduled-clocks)
       ts-vns-span-natural)
   :in-theory (union-theories '(ts-vns-entry-p ts-vframe-entry-p ts-vnc-coordinate ts-vwalk-point
        ts-vns-first-pin-of-the-suffix
        (:e natp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-a-reached-attention-normalization-row-has-its-own-original-inputs
 (let ((start (* 128 n)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (< (+ row n) 64)
       (ts-nc-live-window-p start pins prior))
   (ts-vns-entry-p (+ row n) ell pos limit (nthcdr start pins) (ts-mp-state-at start pins prior))))
 :hints (("Goal" :induct (ts-vns-induct n row pins prior)
   :in-theory (union-theories '((:induction ts-vns-induct) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-vns-entry-row-is-natural ts-vns-row-arithmetic ts-vns-next-entry ts-vns-suffix-bridges
     (:instance acl2::nthcdr-of-nthcdr (acl2::a (* 128 (1- n))) (acl2::b 128) (x pins)))
   :in-theory (union-theories '(posp natp zp acl2::nfix-when-natp acl2::associativity-of-+ acl2::commutativity-of-+
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use (ts-vns-entry-row-is-natural) :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp zp fix acl2::nthcdr-when-zp acl2::commutativity-of-+
      acl2::unicity-of-0 fix-of-number (:e zp) (:e binary-*) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-issue-the-attention-divider-sweep-supplies-the-sum-at-each-reached-row
 (let ((start (* 128 n)))
  (implies (and (ts-vns-entry-p row ell pos limit pins prior) (natp n) (< (+ row n) 64) (natp i) (< i 128)
        (ts-nc-live-window-p (+ start (1+ i)) pins prior))
   (and (ts-div-source-ready-p (ts-mp-env-at (+ start i) pins prior))
        (ts-exp-source-ready-p (ts-mp-env-at (+ start i) pins prior)))))
 :hints (("Goal" :use (ts-issue-a-reached-attention-normalization-row-has-its-own-original-inputs
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ (* 128 n) (1+ i))) (i (* 128 n)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (* 128 n)) (n (1+ i)))
     (:instance ts-vns-first-row-ready (row (+ row n)) (pins (nthcdr (* 128 n) pins)) (prior (ts-mp-state-at (* 128 n) pins prior)))
     (:instance ts-issue-the-reached-attention-divider-prefix-supplies-the-positive-head-sum
        (row (+ row n)) (pins (nthcdr (* 128 n) pins)) (prior (ts-mp-state-at (* 128 n) pins prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k (* 128 n)) (j i)))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::commutativity-2-of-+
      acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-reached-weighted-value-sweep-prepares-each-attention-divider
 (let* ((start (ts-vwalk-span pos)) (i (+ start (* 128 n) 2)) (env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
        (ts-vdot-inputs-through 7 pos 7 ell pos prior) (ts-vns-heads-ready-p 8 prior)
        (natp n) (< n 64) (ts-nc-live-window-p (1+ i) pins prior))
   (and (ts-div-source-ready-p env) (ts-exp-source-ready-p env))))
 :hints (("Goal" :use (ts-vns-value-entry ts-vns-span-natural
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-vwalk-span pos)) (n (+ (* 128 n) 3)))
     (:instance ts-issue-the-attention-divider-sweep-supplies-the-sum-at-each-reached-row (row 0) (i 2)
        (pins (nthcdr (ts-vwalk-span pos) pins)) (prior (ts-mp-state-at (ts-vwalk-span pos) pins prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k (ts-vwalk-span pos)) (j (+ (* 128 n) 2))))
   :in-theory (union-theories '(ts-vframe-entry-p natp acl2::associativity-of-+ acl2::commutativity-of-+
     acl2::commutativity-2-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
     (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(local (defun ts-fi-row-induct (n row pins prior)
 (if (zp n) (list row pins prior) (ts-fi-row-induct (1- n) (1+ row) (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))))
(local (defthmd ts-fi-next-position-in-the-input-list
 (and (equal (ts-mp-env-at 0 (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)) (ts-mp-env-at 192 pins prior))
      (equal (ts-mp-state-at 0 pins prior) prior))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 192)))
      :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e natp) (:e zp) (:e equal) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-fi-entry-gives-one-row
 (implies (and (posp n) (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p n row ram tape prior))
      (ts-fo-entry-p row ell pos limit pins ram tape prior))
 :hints (("Goal" :expand ((ts-fz-inputs-p n row ram tape prior)) :in-theory (e/d (ts-fo-entry-p ts-fi-entry-p posp zp)
         (ts-fz-inputs-p ts-fy-entry-p ts-fk-start-p ts-rms-ss ts-mp-env-at svex-eval)) :do-not-induct t))))
(local (defthmd ts-fi-next-entry
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (< row 171))
   (ts-fi-entry-p (1+ row) ell pos limit (nthcdr 192 pins) (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use (ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch)
   :in-theory (e/d (ts-fi-entry-p ts-fo-entry-p ts-fk-start-p ts-fk-site-p ts-fk-aligned-p ts-fk-coordinate ts-fi-next-position-in-the-input-list
             unsigned-byte-p integer-range-p)
       (ts-fy-entry-p ts-rms-ss ts-mp-env-at ts-mp-state-at nthcdr svex-eval ts-body-state ts-iter-agrees-p ts-div-safe-flags-p ts-exp-matches-p
        ts-nc-live-window-p ts-fk-pc ts-fk-age (:e ts-rms-ss))) :do-not-induct t))))


(local (defthmd ts-fi-one-later-pair
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior)
     (unsigned-byte-p 9 later) (not (equal row later)) (ts-fy-entry-p later ram tape prior))
   (ts-fy-entry-p later ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep t) (probe later))
     (:instance ts-fb-the-physical-row-executes-trained-swiglu-from-its-entry-on-one-pin-history (gatep nil) (probe later)))
   :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fi-index-bounds
 (implies (and (natp n) (not (zp n)) (natp base) (< row base) (<= (+ base n) 172))
  (and (unsigned-byte-p 9 base) (not (equal row base)) (< row (1+ base)) (natp (1+ base))
       (natp (1- n)) (equal (+ (1+ base) (1- n)) (+ base n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp zp)))))
(local (defthmd ts-fi-preserve-later-inputs
 (implies (and (natp n) (natp base) (< row base) (<= (+ base n) 172)
   (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior) (ts-fz-inputs-p n base ram tape prior))
  (ts-fz-inputs-p n base ram tape (ts-mp-state-at 192 pins prior)))
 :hints (("Goal" :induct (ts-fz-inputs-p n base ram tape prior)
         :in-theory (union-theories '((:induction ts-fz-inputs-p) ts-fz-inputs-p) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use (ts-fi-index-bounds (:instance ts-fi-one-later-pair (later base)))
         :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-swiglu-count-keeps-every-row-in-range
 (implies (and (natp row) (posp n) (< (+ row n) 172))
  (and (< row 171) (natp (1+ row)) (natp (1- n)) (< (+ (1+ row) (1- n)) 172)
       (equal (+ (1+ row) (1- n)) (+ row n)) (natp (* 192 n)) (natp (* 192 (1- n)))
       (<= 192 (* 192 n)) (equal (+ 192 (* 192 (1- n))) (* 192 n))))
 :hints (("Goal" :in-theory (enable natp posp)))))

(local (defthmd ts-issue-the-swiglu-suffix-starts-with-its-original-gate-and-up-vectors
 (let ((start (* 192 n)))
  (implies (and (natp n) (natp row) (< (+ row n) 172)
       (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p (1+ n) row ram tape prior)
       (ts-nc-live-window-p start pins prior))
    (ts-fo-entry-p (+ row n) ell pos limit (nthcdr start pins) ram tape (ts-mp-state-at start pins prior))))
 :hints (("Goal" :induct (ts-fi-row-induct n row pins prior)
    :in-theory (union-theories '((:induction ts-fi-row-induct) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-issue-the-swiglu-count-keeps-every-row-in-range
      (:instance ts-fi-entry-gives-one-row (n (1+ n))) ts-fi-next-entry
      (:instance ts-fi-preserve-later-inputs (n n) (base (1+ row)))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 192 n)) (i 192))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 192) (n (* 192 (1- n))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 192) (j (* 192 (1- n))))
      (:instance acl2::nthcdr-of-nthcdr (acl2::a (* 192 (1- n))) (acl2::b 192) (x pins)))
   :expand ((ts-fz-inputs-p (1+ n) row ram tape prior))
   :in-theory (union-theories '(posp natp zp acl2::nfix-when-natp acl2::associativity-of-+ acl2::commutativity-of-+
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use ((:instance ts-fi-entry-gives-one-row (n 1)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp zp acl2::nthcdr-when-zp acl2::commutativity-of-+
      acl2::unicity-of-0 fix-of-number (:e posp) (:e zp) (:e binary-*) (:e binary-+) (:e equal))
     (theory 'minimal-theory))))))

(defthmd ts-issue-the-swiglu-sweep-plumbs-the-operands-at-each-reached-row
 (let* ((start (* 192 n)) (env (ts-mp-env-at (+ start i) pins prior)))
  (implies (and (natp n) (natp row) (< (+ row n) 172) (natp i) (< i 192)
      (ts-fi-entry-p row ell pos limit pins prior) (ts-fz-inputs-p (1+ n) row ram tape prior)
      (ts-nc-live-window-p (+ start (1+ i)) pins prior))
    (and (ts-div-source-ready-p env) (ts-exp-source-ready-p env))))
 :hints (("Goal" :use (ts-issue-the-swiglu-suffix-starts-with-its-original-gate-and-up-vectors
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ (* 192 n) (1+ i))) (i (* 192 n)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (* 192 n)) (n (1+ i)))
     (:instance ts-issue-the-reached-swiglu-prefix-supplies-its-exponential-and-divider-operands
       (row (+ row n)) (pins (nthcdr (* 192 n) pins)) (prior (ts-mp-state-at (* 192 n) pins prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k (* 192 n)) (j i)))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::commutativity-2-of-+
      acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
      (:e natp) (:e binary-*) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
