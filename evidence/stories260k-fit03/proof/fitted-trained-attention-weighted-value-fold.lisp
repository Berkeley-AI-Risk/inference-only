(in-package "SV")
(include-book "fitted-trained-attention-weighted-value-mac" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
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
(local (defthmd ts-vmac-bounded-coordinate-fields
 (implies (and (ts-vwalk-legal pc a h j k ell pos limit)
               (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 3 age))
  (and (equal (loghead 3 a) a) (equal (loghead 6 h) h) (equal (loghead 7 j) j) (equal (loghead 3 k) k)
       (equal (loghead 3 ell) ell) (equal (loghead 7 pos) pos) (equal (loghead 7 limit) limit)
       (equal (loghead 3 age) age) (equal (loghead 3 head) head)
       (equal (loghead 7 col) col) (equal (loghead 3 inner) inner) (member-equal pc '(50 51))))
 :hints (("Goal" :in-theory (enable ts-vwalk-legal ts-vmac-coordinate-p ts-rwalk-domain unsigned-byte-p integer-range-p)))))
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

(defun ts-vdot-terms-at (clock probe pos)
 (let ((first (ts-vmac-start (logtail 3 probe) 0 (loghead 3 probe) pos)))
   (min (1+ pos) (nfix (logtail 6 (+ 56 (- clock first)))))))
(defun ts-vdot-signed-update (acc probability value)
 (loghead 56 (+ (logext 56 acc) (* (logext 32 probability) (logext 16 value)))))
(defun ts-vdot-fold (n head inner ell prior)
 (if (zp n) 0
  (let ((col (1- n)))
   (ts-vdot-signed-update (ts-vdot-fold col head inner ell prior)
       (ts-ard-word :prob (logapp 7 col head) prior) (ts-kbus-original t head col inner ell prior)))))
(defun ts-vdot-expected (clock probe pos ell prior)
 (if (< probe 64)
   (ts-vdot-fold (ts-vdot-terms-at clock probe pos) (logtail 3 probe) (loghead 3 probe) ell prior)
   (ts-ard-word :att probe prior)))
(defun ts-vdot-matches (n clock pos ell st prior)
 (if (zp n) t (and (equal (ts-ard-word :att (1- n) st) (ts-vdot-expected clock (1- n) pos ell prior))
      (ts-vdot-matches (1- n) clock pos ell st prior))))
(defun ts-vdot-layout (head col inner pos probe)
 (let* ((row (logapp 3 inner head)) (k (ts-vmac-start head col inner pos)) (end (+ k 8)))
   (and (unsigned-byte-p 6 row) (equal (loghead 3 row) inner) (equal (logtail 3 row) head)
        (equal (ts-vdot-terms-at k row pos) col) (equal (ts-vdot-terms-at end row pos) (1+ col))
        (implies (and (< probe 64) (not (equal probe row)))
            (equal (ts-vdot-terms-at end probe pos) (ts-vdot-terms-at k probe pos))))))
(local (fgl::def-fgl-thm ts-vdot-layout-bits
 (let ((head (loghead 3 h)) (col (loghead 7 j)) (inner (loghead 3 x)) (pos (loghead 7 p)) (probe (loghead 9 a)))
  (implies (<= col pos) (ts-vdot-layout head col inner pos probe))) :rule-classes nil))
(local (defthmd ts-vdot-layout-ok
 (implies (and (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 9 probe)) (ts-vdot-layout head col inner pos probe))
 :hints (("Goal" :use ((:instance ts-vdot-layout-bits (h head) (j col) (x inner) (p pos) (a probe)))
   :in-theory (union-theories '(ts-vmac-coordinate-p ts-vwalk-legal ts-rwalk-domain acl2::loghead-identity
      (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vdot-fold-width
 (unsigned-byte-p 56 (ts-vdot-fold n head inner ell prior))
 :hints (("Goal" :expand ((ts-vdot-fold n head inner ell prior))
   :in-theory (union-theories '(ts-vdot-signed-update bitops::unsigned-byte-p-of-loghead (:e unsigned-byte-p) (:e nfix)
      (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vdot-positive-next-col
 (implies (unsigned-byte-p 7 col) (and (not (zp (1+ col))) (equal (1- (1+ col)) col)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p zp)))))
(local (defthmd ts-vdot-expected-update
 (let* ((k (ts-vmac-start head col inner pos)) (row (logapp 3 inner head)))
 (implies (and (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 9 probe))
  (and (unsigned-byte-p 6 row) (unsigned-byte-p 56 (ts-vdot-expected k row pos ell prior))
       (equal (ts-vdot-expected (+ k 8) probe pos ell prior)
        (if (equal row probe) (ts-vdot-signed-update (ts-vdot-expected k row pos ell prior)
            (ts-ard-word :prob (logapp 7 col head) prior)
            (ts-kbus-original t head col inner ell prior)) (ts-vdot-expected k probe pos ell prior))))))
 :hints (("Goal" :use (ts-vdot-layout-ok ts-vdot-positive-next-col (:instance ts-vdot-fold-width (n col)))
    :cases ((equal (logapp 3 inner head) probe)) :expand ((ts-vdot-fold (1+ col) head inner ell prior))
    :in-theory (union-theories '(ts-vdot-layout ts-vdot-expected ts-vmac-coordinate-p ts-vwalk-legal unsigned-byte-p integer-range-p (:e expt))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(defun ts-vdot-input-p (head col inner ell prior)
 (and (unsigned-byte-p 32 (ts-ard-word :prob (logapp 7 col head) prior))
      (unsigned-byte-p 16 (ts-kbus-original t head col inner ell prior))))
(local (fgl::def-fgl-thm ts-vdot-add-lane-math
 (equal
  (loghead 56 (loghead 64 (+ (loghead 64 (logext 56 acc))
                              (loghead 64 (* (logext 32 probability) (logext 16 value))))))
  (ts-vdot-signed-update acc probability value))))
(local (defthmd ts-vdot-mac-word-lane
 (equal (loghead 56 (ts-asum-value t head col inner ell st))
     (ts-vdot-signed-update (ts-ard-word :att (logapp 3 inner head) st)
       (ts-ard-word :prob (logapp 7 col head) st) (ts-kbus-original t head col inner ell st)))
 :hints (("Goal" :in-theory (union-theories '(ts-asum-value ts-asum-accumulator ts-adp-product ts-adp-original
        ts-ard-index ts-vdot-add-lane-math (:e ts-adp-bank) (:e ts-adp-width) (:e ts-adp-site)
        (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vdot-mac-row-bounds
 (implies (ts-vmac-coordinate-p head col inner ell pos limit)
   (and (unsigned-byte-p 10 (logapp 7 col head)) (unsigned-byte-p 4 head)
        (equal (ts-awr-destination t head col inner) (logapp 3 inner head))))
 :hints (("Goal" :in-theory (e/d (ts-vmac-coordinate-p ts-vwalk-legal ts-awr-destination ts-ard-index
     ts-ard-grid-p ts-ard-component-p unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp))))))
(defthmd ts-vdot-one-retirement-uses-the-entry-probability-and-value-and-the-current-accumulator
 (let* ((k (ts-vmac-start head col inner pos)) (at (ts-mp-state-at k pins prior))
        (row (logapp 3 inner head)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
       (ts-vdot-input-p head col inner ell prior) (unsigned-byte-p 56 (ts-ard-word :att row at))
       (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at (+ k 8) pins prior))
   (if (equal probe row)
       (ts-vdot-signed-update (ts-ard-word :att row at)
         (ts-ard-word :prob (logapp 7 col head) prior) (ts-kbus-original t head col inner ell prior))
       (ts-ard-word :att probe at)))))
 :hints (("Goal" :use (ts-vdot-mac-row-bounds (:instance ts-vmac-valid-time (age 0))
     (:instance ts-vframe-every-value-sweep-prefix-holds-probabilities-head-sums-and-cache
        (n (ts-vmac-start head col inner pos)) (probe (logapp 7 col head)) (v t))
     (:instance ts-vframe-every-value-sweep-prefix-retains-the-original-cached-value-word (n (ts-vmac-start head col inner pos)))
     (:instance ts-vdot-mac-word-lane (st (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior)))
     ts-vmac-every-weighted-value-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows)
   :in-theory (union-theories '(ts-vmac-start ts-vdot-input-p ts-vmac-binary-words-p ts-adp-original ts-ard-index
        (:e ts-adp-bank) (:e ts-adp-site) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e unsigned-byte-p) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-vdot-match-row
 (implies (and (ts-vdot-matches n clock pos ell st prior) (natp n) (natp probe) (< probe n))
  (equal (ts-ard-word :att probe st) (ts-vdot-expected clock probe pos ell prior)))
 :hints (("Goal" :induct (ts-vdot-matches n clock pos ell st prior) :in-theory (e/d (ts-vdot-matches natp zp) (ts-ard-word ts-vdot-expected)))
   ("Subgoal *1/2" :cases ((equal probe (1- n))) :do-not-induct t))))
(local (defthmd ts-vdot-byte
 (implies (unsigned-byte-p 9 probe) (and (natp probe) (< probe 512)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vdot-destination-width
 (implies (ts-vmac-coordinate-p head col inner ell pos limit) (unsigned-byte-p 9 (logapp 3 inner head)))
 :hints (("Goal" :in-theory (e/d (ts-vmac-coordinate-p ts-vwalk-legal unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp))))))
(defun ts-vdot-state-matches (n clock pos ell pins prior)
 (ts-vdot-matches n clock pos ell (ts-mp-state-at clock pins prior) prior))
(local (defthmd ts-vdot-update-row
 (let ((k (ts-vmac-start head col inner pos)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
       (ts-vdot-state-matches 512 k pos ell pins prior) (ts-vdot-input-p head col inner ell prior) (unsigned-byte-p 9 probe))
   (equal (ts-ard-word :att probe (ts-mp-state-at (+ k 8) pins prior))
          (ts-vdot-expected (+ k 8) probe pos ell prior))))
 :hints (("Goal" :use (ts-vdot-expected-update ts-vdot-destination-width ts-vdot-byte
      (:instance ts-vdot-byte (probe (logapp 3 inner head)))
      (:instance ts-vdot-match-row (n 512) (clock (ts-vmac-start head col inner pos))
        (st (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior)))
      (:instance ts-vdot-match-row (n 512) (clock (ts-vmac-start head col inner pos)) (probe (logapp 3 inner head))
        (st (ts-mp-state-at (ts-vmac-start head col inner pos) pins prior)))
      ts-vdot-one-retirement-uses-the-entry-probability-and-value-and-the-current-accumulator)
   :in-theory (union-theories '(ts-vdot-state-matches (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vdot-count (n) (if (zp n) 0 (1+ (ts-vdot-count (1- n))))))
(local (defthmd ts-vdot-prefix-index
 (implies (and (posp n) (<= n 512)) (and (unsigned-byte-p 9 (1- n)) (natp (1- n)) (<= (1- n) 512)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vdot-advance
 (let ((k (ts-vmac-start head col inner pos)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
       (ts-vdot-state-matches 512 k pos ell pins prior) (ts-vdot-input-p head col inner ell prior) (natp n) (<= n 512))
   (ts-vdot-state-matches n (+ k 8) pos ell pins prior)))
 :hints (("Goal" :induct (ts-vdot-count n) :in-theory (union-theories '((:induction ts-vdot-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-vdot-prefix-index (:instance ts-vdot-update-row (probe (1- n))))
   :expand ((:free (clock st) (ts-vdot-matches n clock pos ell st prior)))
   :in-theory (union-theories '(ts-vdot-state-matches posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((:free (clock st) (ts-vdot-matches 0 clock pos ell st prior)))
   :in-theory (union-theories '(ts-vdot-state-matches natp zp (:e zp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-vdot-initial-count-bits
 (let ((pos (loghead 7 p)) (probe (loghead 9 a)))
   (implies (< probe 64) (equal (ts-vdot-terms-at 512 probe pos) 0))) :rule-classes nil))
(local (defthmd ts-vdot-clear-entry
 (implies (ts-vframe-entry-p ell pos limit pins prior) (ts-vinit-entry-p ell pos limit pins prior))
 :hints (("Goal" :use (ts-vframe-start (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (i 512) (n (ts-vwalk-span pos))))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vinit-entry-p ts-vwalk-span ts-rwalk-domain
       unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vdot-initial-row
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (unsigned-byte-p 9 probe))
  (equal (ts-ard-word :att probe (ts-mp-state-at 512 pins prior)) (ts-vdot-expected 512 probe pos ell prior)))
 :hints (("Goal" :use ((:instance ts-vdot-initial-count-bits (p pos) (a probe)) ts-vdot-clear-entry
     ts-vinit-the-complete-512-clock-clear-initializes-all-64-attention-values)
  :expand ((:free (h j) (ts-vdot-fold 0 h j ell prior)))
  :in-theory (union-theories '(ts-vdot-expected ts-vframe-entry-p ts-rwalk-domain acl2::loghead-identity (:e zp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vdot-initial-memory
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (natp n) (<= n 512))
    (ts-vdot-state-matches n 512 pos ell pins prior))
 :hints (("Goal" :induct (ts-vdot-count n) :in-theory (union-theories '((:induction ts-vdot-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-vdot-prefix-index (:instance ts-vdot-initial-row (probe (1- n))))
    :expand ((:free (clock st) (ts-vdot-matches n clock pos ell st prior)))
    :in-theory (union-theories '(ts-vdot-state-matches posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((:free (clock st) (ts-vdot-matches 0 clock pos ell st prior)))
    :in-theory (union-theories '(ts-vdot-state-matches natp zp (:e zp)) (theory 'minimal-theory))))))


(defun ts-vdot-order-p (head col inner ell pos limit)
 (let ((k (ts-vmac-start head col inner pos)) (h (ts-adot-h head col inner)) (j (ts-adot-j col inner pos)) (r (ts-adot-i inner)))
  (if (ts-adot-first head col inner) (equal k 512)
    (and (ts-vmac-coordinate-p h j r ell pos limit) (equal (+ (ts-vmac-start h j r pos) 8) k)))))
(local (fgl::def-fgl-thm ts-vdot-order-bits
 (let ((head (loghead 3 h)) (col (loghead 7 j)) (inner (loghead 3 x)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
   (implies (ts-vmac-coordinate-p head col inner ell pos limit) (ts-vdot-order-p head col inner ell pos limit))) :rule-classes nil))
(local (defthmd ts-vdot-order
 (implies (ts-vmac-coordinate-p head col inner ell pos limit) (ts-vdot-order-p head col inner ell pos limit))
 :hints (("Goal" :use ((:instance ts-vdot-order-bits (h head) (j col) (x inner) (p pos) (l ell) (e limit)))
   :in-theory (union-theories '(ts-vmac-coordinate-p ts-vwalk-legal ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(defun ts-vdot-inputs-through (head col inner ell pos prior)
 (declare (xargs :measure (+ (* 1024 (nfix head)) (* 8 (nfix col)) (nfix inner))
  :hints (("Goal" :in-theory (enable ts-adot-bounded ts-adot-first ts-aclr-first ts-adot-h ts-aclr-prev-head ts-adot-j ts-aclr-prev-col ts-adot-i natp zp nfix)))))
 (and (ts-adot-bounded head col inner pos) (ts-vdot-input-p head col inner ell prior)
      (or (ts-adot-first head col inner)
          (ts-vdot-inputs-through (ts-adot-h head col inner) (ts-adot-j col inner pos) (ts-adot-i inner) ell pos prior))))
(defthmd ts-vdot-after-every-scheduled-weighted-product-the-entire-attention-bank-matches-its-original-operands
 (let ((k (ts-vmac-start head col inner pos)))
 (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vmac-coordinate-p head col inner ell pos limit)
      (ts-vdot-inputs-through head col inner ell pos prior))
   (ts-vdot-state-matches 512 (+ k 8) pos ell pins prior)))
 :hints (("Goal" :induct (ts-vdot-inputs-through head col inner ell pos prior)
    :in-theory (union-theories '((:induction ts-vdot-inputs-through)) (theory 'minimal-theory)))

  ("Subgoal *1/4" :expand ((ts-vdot-inputs-through head col inner ell pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/3" :expand ((ts-vdot-inputs-through head col inner ell pos prior)) :in-theory (theory 'minimal-theory))
  ("Subgoal *1/2" :use (ts-vdot-order (:instance ts-vdot-advance (n 512))) :expand ((ts-vdot-inputs-through head col inner ell pos prior))
    :in-theory (union-theories '(ts-vdot-order-p (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use (ts-vdot-order (:instance ts-vdot-advance (n 512)) (:instance ts-vdot-initial-memory (n 512))) :expand ((ts-vdot-inputs-through head col inner ell pos prior))
    :in-theory (union-theories '(ts-vdot-order-p (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-vdot-end-bits
 (let ((pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)) (probe (loghead 9 a)))
  (implies (ts-rwalk-domain ell pos limit)
   (and (ts-vmac-coordinate-p 7 pos 7 ell pos limit) (equal (+ (ts-vmac-start 7 pos 7 pos) 8) (ts-vwalk-span pos))
      (implies (< probe 64) (equal (ts-vdot-terms-at (ts-vwalk-span pos) probe pos) (1+ pos))))))
 :rule-classes nil))
(local (defthmd ts-vdot-end
 (implies (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 9 probe))
   (and (ts-vmac-coordinate-p 7 pos 7 ell pos limit) (equal (+ (ts-vmac-start 7 pos 7 pos) 8) (ts-vwalk-span pos))
      (implies (< probe 64) (equal (ts-vdot-terms-at (ts-vwalk-span pos) probe pos) (1+ pos)))))
 :hints (("Goal" :use ((:instance ts-vdot-end-bits (p pos) (l ell) (e limit) (a probe)))
   :in-theory (union-theories '(ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(defthmd ts-vdot-at-normalization-entry-every-weighted-value-fold-matches-the-fitted-attention-ram
 (let* ((span (ts-vwalk-span pos)) (next (ts-mp-state-at span pins prior)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (unsigned-byte-p 9 probe)
                (ts-vdot-inputs-through 7 pos 7 ell pos prior))
   (and (ts-resreg-state-p (ts-vwalk-point 52 0 0 0 0 ell pos limit) (nth span pins) next)
        (equal (ts-ard-word :att probe next)
          (if (< probe 64) (ts-vdot-fold (1+ pos) (logtail 3 probe) (loghead 3 probe) ell prior)
            (ts-ard-word :att probe prior))))))
 :hints (("Goal" :use (ts-vdot-end ts-vdot-byte ts-vwalk-all-value-sums-reach-normalization-after-the-exact-scheduled-clocks
    (:instance ts-vdot-after-every-scheduled-weighted-product-the-entire-attention-bank-matches-its-original-operands
      (head 7) (col pos) (inner 7))
    (:instance ts-vdot-match-row (n 512) (clock (ts-vwalk-span pos)) (st (ts-mp-state-at (ts-vwalk-span pos) pins prior))))
   :in-theory (union-theories '(ts-vframe-entry-p ts-vdot-state-matches ts-vdot-expected (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
