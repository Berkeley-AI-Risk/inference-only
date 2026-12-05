(in-package "SV")
(include-book "fitted-trained-attention-value-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-vframe-start
 (let ((s (ts-vwalk-point 50 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-vwalk-running-p s ell pos limit) (equal (ts-vwalk-rank s) 0) (natp (ts-vwalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-vwalk-point ts-awalk-point ts-vwalk-running-p ts-vwalk-legal
  ts-vwalk-rank ts-vwalk-time ts-vwalk-span ts-rwalk-domain unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vframe-zero-prefix (implies (natp i) (equal (+ 0 i) i))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vframe-index-live
 (implies (and (natp i) (natp n) (< i n) (ts-nc-live-window-p n pins prior))
  (and (ts-qn-bits-p (nth i pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :induct (ts-nc-live-window-p n pins prior)
                 :in-theory (union-theories '(ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vframe-state-live
 (let ((s (ts-vwalk-at i (ts-vwalk-point 50 0 0 0 0 ell pos limit))))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp i) (< i (ts-vwalk-span pos)))
   (and (ts-resreg-state-p s (nth i pins) (ts-mp-state-at i pins prior)) (ts-vwalk-running-p s ell pos limit)
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))
 :hints (("Goal" :use (ts-vframe-start
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-vwalk-span pos)))
    (:instance ts-vframe-index-live (n (ts-vwalk-span pos)))
    (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n i)))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vframe-zero-prefix) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-vmac-coordinate-p (head col inner ell pos limit)
 (ts-vwalk-legal 51 0 head col inner ell pos limit))
(defun ts-vmac-time (age head col inner pos)
 (ts-vwalk-time 51 age head col inner pos))
(local (fgl::def-fgl-thm ts-vmac-rank-bits
 (let* ((pc (+ 50 (loghead 1 m)))
        (a (loghead 3 a0)) (h (loghead 6 b)) (j (loghead 7 c)) (k (loghead 3 d))
        (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e))
        (age (loghead 3 age0)) (head (loghead 3 h0)) (col (loghead 7 col0)) (inner (loghead 3 inner0))
        (s (ts-vwalk-point pc a h j k ell pos limit)))
   (implies (and (ts-vwalk-legal pc a h j k ell pos limit)
                 (ts-vmac-coordinate-p head col inner ell pos limit)
                 (equal (ts-vwalk-rank s) (ts-vmac-time age head col inner pos)))
      (equal s (ts-vwalk-point 51 age head col inner ell pos limit)))) :rule-classes nil))
(local (defthmd ts-vmac-bounded-coordinate-fields
 (implies (and (ts-vwalk-legal pc a h j k ell pos limit)
               (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
  (and (equal (loghead 3 a) a) (equal (loghead 6 h) h) (equal (loghead 7 j) j) (equal (loghead 3 k) k)
       (equal (loghead 3 ell) ell) (equal (loghead 7 pos) pos) (equal (loghead 7 limit) limit)
       (equal (loghead 3 age) age) (equal (loghead 3 head) head)
       (equal (loghead 7 col) col) (equal (loghead 3 inner) inner) (member-equal pc '(50 51))))
 :hints (("Goal" :in-theory (enable ts-vwalk-legal ts-vmac-coordinate-p ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthm ts-vmac-rank-selects-the-exact-coordinate
 (implies (and (ts-vwalk-running-p s ell pos limit) (ts-vmac-coordinate-p head col inner ell pos limit)
               (unsigned-byte-p 3 age) (equal (ts-vwalk-rank s) (ts-vmac-time age head col inner pos)))
    (equal s (ts-vwalk-point 51 age head col inner ell pos limit)))
 :hints (("Goal" :use ((:instance ts-vmac-bounded-coordinate-fields
          (pc (nth 2 s)) (a (nth 3 s)) (h (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)))
       (:instance ts-vmac-rank-bits
          (m (- (nth 2 s) 50)) (a0 (nth 3 s)) (b (nth 4 s)) (c (nth 5 s)) (d (nth 6 s)) (l ell)
          (p pos) (e limit) (age0 age) (h0 head) (col0 col) (inner0 inner)))
   :in-theory (union-theories '(ts-vwalk-running-p acl2::loghead-identity member-equal
     (:e loghead) (:e unary--) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-vmac-valid-time-bits
 (let* ((age (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j)) (inner (loghead 3 k))
        (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e))
        (clock (ts-vmac-time age head col inner pos)))
   (implies (ts-vmac-coordinate-p head col inner ell pos limit)
            (and (natp clock) (< clock (ts-vwalk-span pos))))) :rule-classes nil))
(local (defthmd ts-vmac-valid-time
 (implies (and (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
   (and (natp (ts-vmac-time age head col inner pos))
        (< (ts-vmac-time age head col inner pos) (ts-vwalk-span pos))))
 :hints (("Goal" :use ((:instance ts-vmac-bounded-coordinate-fields (pc 51) (a age) (h head) (j col) (k inner))
   (:instance ts-vmac-valid-time-bits (a age) (h head) (j col) (k inner) (l ell) (p pos) (e limit)))
    :in-theory (union-theories '(ts-vmac-coordinate-p ts-vwalk-legal (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-vmac-each-causal-product-has-its-exact-eight-clocks-on-the-original-history
 (let ((clock (ts-vmac-time age head col inner pos)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior)
                (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
    (and (ts-resreg-state-p (ts-vwalk-point 51 age head col inner ell pos limit)
              (nth clock pins) (ts-mp-state-at clock pins prior))
         (ts-qn-bits-p (nth clock pins))
         (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at clock pins prior)) 0))))
 :hints (("Goal" :use (ts-vmac-valid-time
    (:instance ts-vframe-state-live (i (ts-vmac-time age head col inner pos)))
    (:instance ts-vwalk-each-live-clock-visits-the-required-value-row
      (start (ts-vwalk-point 50 0 0 0 0 ell pos limit)) (n (ts-vmac-time age head col inner pos)))
    (:instance ts-vmac-rank-selects-the-exact-coordinate
      (s (ts-vwalk-at (ts-vmac-time age head col inner pos) (ts-vwalk-point 50 0 0 0 0 ell pos limit))))
    ts-vframe-start (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
            (n (ts-vwalk-span pos)) (i (ts-vmac-time age head col inner pos))))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vframe-zero-prefix (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-vmac-start (head col inner pos)
 (ts-vmac-time 0 head col inner pos))
(local (defthmd ts-vmac-offset-plus-age
 (implies (and (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
  (and (equal (ts-vmac-time age head col inner pos) (+ (ts-vmac-start head col inner pos) age))
       (natp age) (natp (ts-vmac-start head col inner pos))))
 :hints (("Goal" :use ((:instance ts-vmac-valid-time (age 0)))
    :in-theory (e/d (ts-vmac-start ts-vmac-time ts-vwalk-time natp unsigned-byte-p integer-range-p)
                     (ts-vmac-coordinate-p)) :do-not-induct t))))
(local (defthmd ts-vmac-window-step
 (let* ((k (ts-vmac-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior))
        (env (ts-mp-env-at age ps st)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
                (unsigned-byte-p 3 age))
   (and (ts-resreg-state-p (ts-vwalk-point 51 age head col inner ell pos limit) (nth age ps) (ts-mp-state-at age ps st))
        (ts-qn-bits-p (nth age ps)) (equal (svex-eval (ts-control-cancel-form) env) 0))))
 :hints (("Goal" :use (ts-vmac-offset-plus-age ts-vmac-each-causal-product-has-its-exact-eight-clocks-on-the-original-history)
    :in-theory (union-theories '(acl2::nth-of-nthcdr acl2::nfix-when-natp commutativity-of-+
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vmac-exact-pins
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-vwalk-point 51 age head col inner ell pos limit) pin prior)
               (ts-vmac-coordinate-p head col inner ell pos limit) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p 51 age env)
        (implies (bitp age) (and (ts-krd-clock-p t age head col inner ell env) (ts-ard-clock-p :probability 51 age head col inner env)
                                 (ts-ard-clock-p :value-sum 51 age head col inner env)))
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))
        (implies (equal age 7) (ts-aw-addr-p 51 head col inner env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-state-p ts-vwalk-point ts-awalk-point ts-body-state ts-vmac-coordinate-p ts-vwalk-legal ts-rwalk-domain
     ts-factor-clock-p ts-krd-clock-p ts-gain-row ts-ard-clock-p ts-ard-coordinates-p ts-aw-addr-p ts-aw-coord-p acl2::cons-equal car-cons cdr-cons (:e consp)
     ts-ff-frame-aux-p ts-ff-frame-the-sum-operand-reads-only-the-starting-register
     (:e ts-krd-pc) (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e ts-aw-slot) (:e ts-aw-site)
     (:e member-equal) (:e equal) (:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vmac-sum-is-a-bit-when-sized
 (implies (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))
  (unsigned-byte-p 1 (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-rng-width-on-an-integer bitops::unsigned-byte-p-of-loghead
   acl2::unsigned-byte-p-forward (:e natp) (:e <) (:e nfix) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-vmac-clock-p (age head col inner ell pin env)
 (and (ts-qn-bits-p pin) (ts-factor-clock-p 51 age env)
      (implies (bitp age) (and (ts-krd-clock-p t age head col inner ell env)
              (ts-ard-clock-p :probability 51 age head col inner env) (ts-ard-clock-p :value-sum 51 age head col inner env)))
      (implies (equal age 2) (unsigned-byte-p 1 (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))
      (implies (equal age 7) (ts-aw-addr-p 51 head col inner env))))
(local (defthmd ts-vmac-window-clock
 (let* ((k (ts-vmac-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
   (ts-vmac-clock-p age head col inner ell (nth age ps) (ts-mp-env-at age ps st))))
 :hints (("Goal" :use (ts-vmac-window-step ts-vmac-sum-is-a-bit-when-sized
    (:instance ts-vmac-sum-is-a-bit-when-sized (env (ts-mp-env-at age (nthcdr (ts-vmac-start head col inner pos) pins)
                                 (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior))))
    (:instance ts-vmac-exact-pins (pin (nth age (nthcdr (ts-vmac-start head col inner pos) pins)))
              (prior (ts-mp-state-at age (nthcdr (ts-vmac-start head col inner pos) pins) (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior)))))
   :in-theory (union-theories '(ts-vmac-clock-p ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-vmac-binary-words-p (head col inner ell prior)
 (and (unsigned-byte-p 32 (ts-adp-original t nil head col inner prior))
      (unsigned-byte-p 56 (ts-adp-original t t head col inner prior))
      (unsigned-byte-p 16 (ts-kbus-original t head col inner ell prior))))
(local (defthmd ts-vmac-initial-clocks
 (and (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
      (equal (ts-mp-env-at 1 pins prior) (ts-factor-rising-env (nth 0 pins) (nth 1 pins) prior))
      (equal (ts-mp-env-at 2 pins prior) (ts-qn-env (nth 2 pins) (ts-adp-before-issue (nth 0 pins) (nth 1 pins) prior))))
 :hints (("Goal" :expand ((ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-adp-before-issue ts-factor-rising-env ts-mp-env-at (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-vmac-ready-instruction
 (implies (and (ts-vmac-binary-words-p head col inner ell prior)
               (ts-vmac-clock-p 0 head col inner ell (nth 0 pins) (ts-mp-env-at 0 pins prior))
               (ts-vmac-clock-p 1 head col inner ell (nth 1 pins) (ts-mp-env-at 1 pins prior))
               (ts-vmac-clock-p 2 head col inner ell (nth 2 pins) (ts-mp-env-at 2 pins prior))
               (ts-vmac-clock-p 3 head col inner ell (nth 3 pins) (ts-mp-env-at 3 pins prior))
               (ts-vmac-clock-p 4 head col inner ell (nth 4 pins) (ts-mp-env-at 4 pins prior))
               (ts-vmac-clock-p 5 head col inner ell (nth 5 pins) (ts-mp-env-at 5 pins prior))
               (ts-vmac-clock-p 6 head col inner ell (nth 6 pins) (ts-mp-env-at 6 pins prior))
               (ts-vmac-clock-p 7 head col inner ell (nth 7 pins) (ts-mp-env-at 7 pins prior)))
    (ts-awr-dot-store-p t head col inner ell pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-vmac-binary-words-p ts-vmac-clock-p ts-vmac-initial-clocks
      ts-awr-dot-store-p ts-asum-window-p ts-adp-product-p ts-adp-read-p ts-kbus-read-p ts-ard-read-p
      (:e ts-adp-width) (:e ts-krd-pc) (:e ts-adp-site) (:e booleanp) (:e bitp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vmac-the-eight-clocks-for-an-arbitrary-weighted-value-component-establish-its-complete-physical-write-window
 (let* ((k (ts-vmac-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
                (ts-vmac-binary-words-p head col inner ell st))
    (ts-awr-dot-store-p t head col inner ell ps st)))
 :hints (("Goal" :use ( (:instance ts-vmac-window-clock (age 0))
             (:instance ts-vmac-window-clock (age 1))
             (:instance ts-vmac-window-clock (age 2))
             (:instance ts-vmac-window-clock (age 3))
             (:instance ts-vmac-window-clock (age 4))
             (:instance ts-vmac-window-clock (age 5))
             (:instance ts-vmac-window-clock (age 6))
             (:instance ts-vmac-window-clock (age 7))
      (:instance ts-vmac-ready-instruction (pins (nthcdr (ts-vmac-start head col inner pos) pins))
             (prior (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior))))
   :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-vmac-every-weighted-value-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows
 (let* ((k (ts-vmac-start head col inner pos)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
                (ts-vmac-binary-words-p head col inner ell st) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-mp-state-at (+ k 8) pins prior))
      (if (equal probe (ts-awr-destination t head col inner))
        (loghead 56 (ts-asum-value t head col inner ell st))
        (ts-ard-word :att probe st)))))
 :hints (("Goal" :use (ts-vmac-the-eight-clocks-for-an-arbitrary-weighted-value-component-establish-its-complete-physical-write-window
   (:instance ts-vmac-offset-plus-age (age 0))
   (:instance ts-awr-all-eight-attention-clocks-write-only-the-selected-row-and-retain-all-other-destination-words-from-entry
      (v t) (pins (nthcdr (ts-vmac-start head col inner pos) pins)) (prior (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior))))
  :in-theory (union-theories '(ts-awr-row-p (:e ts-ard-wide) ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
