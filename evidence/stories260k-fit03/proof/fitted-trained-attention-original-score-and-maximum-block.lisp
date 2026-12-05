; Bind every 144-clock score-scaling and signed maximum block to the original fixed-point arithmetic and preserve every other physical row.
(in-package "SV")
(include-book "fitted-trained-attention-head-reads-and-maximum-selection" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(defun ts-cell-ref-scale (word)
 (let ((p (acl2::tp-value :mul (list (list :immediate (logext 40 word)) '(:immediate 11585)))))
   (acl2::tp-value :div (list (list :immediate p) '(:immediate 8388608)))))
(local (defthmd ts-cell-product-fits
 (implies (signed-byte-p 40 x) (signed-byte-p 64 (* x 11585)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))
(local (defthmd ts-cell-ceiling
 (implies (rationalp x) (equal (ceiling x 1) (- (floor (- x) 1))))
 :hints (("Goal" :in-theory (enable ceiling floor)))))
(local (defthmd ts-cell-round-endpoints
 (implies (and (integerp lo) (integerp hi) (rationalp z) (<= lo z) (<= z hi))
          (and (<= lo (round z 1)) (<= (round z 1) hi)))
 :hints (("Goal" :cases ((integerp z) (< z 0))
    :use ((:instance acl2::floor-bounded-by-/ (x z) (y 1)) (:instance acl2::floor-bounded-by-/ (x (- z)) (y 1)) ts-cell-ceiling
          (:instance ts-cell-ceiling (x z)))
    :in-theory (e/d (round) (floor ceiling acl2::floor-bounded-by-/)) :do-not-induct t))))
(local (defthmd ts-cell-round-fits
 (implies (signed-byte-p 40 x) (signed-byte-p 31 (round (* x 11585) 8388608)))
 :hints (("Goal" :use ((:instance ts-cell-round-endpoints (z (* x 11585/8388608)) (lo -1073741824) (hi 1073741823)))
   :in-theory (e/d (signed-byte-p integer-range-p round) (floor ceiling)) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-cell-product-sign (implies (signed-byte-p 64 x) (equal (logext 64 (loghead 64 x)) x)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-cell-signed-slices
 (implies (and (integerp raw) (signed-byte-p 31 (logext 64 raw)))
   (equal (logext 40 (loghead 40 raw)) (logext 64 raw))) :rule-classes nil))
(local (defthmd ts-cell-word-type (integerp (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits))))))
(local (defthmd ts-cell-precision
 (let ((x (logext 40 word)))
 (and (signed-byte-p 40 x) (unsigned-byte-p 64 (ts-scm-product word)) (equal (logext 64 (ts-scm-product word)) (* x 11585))))
 :hints (("Goal" :use ((:instance bitops::signed-byte-p-of-logext (size 40) (size1 40) (i word)) (:instance ts-cell-product-fits (x (logext 40 word)))
      (:instance ts-cell-product-sign (x (* (logext 40 word) 11585))))
  :in-theory (union-theories '(ts-scm-product bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide
 (and (signed-byte-p 31 (ts-cell-ref-scale word)) (equal (logext 40 (ts-scw-scaled word)) (ts-cell-ref-scale word)))
 :hints (("Goal" :use (ts-cell-precision (:instance ts-cell-round-fits (x (logext 40 word)))
    (:instance s14-divider-64-digits-equal-the-pilot-reference (x (ts-scm-product word)) (d 8388608))
    (:instance ts-cell-word-type (x (ts-scm-product word)) (d 8388608))
    (:instance ts-cell-signed-slices (raw (s14-div-result-word (ts-scm-product word) 8388608))))
   :in-theory (union-theories '(ts-cell-ref-scale ts-scw-scaled acl2::tp-value max car-cons cdr-cons
      (:e unsigned-byte-p) (:e posp) (:e car) (:e cdr) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-cell-entry (head col ell pos limit pins prior)
 (and (ts-scale-p 44 0 head col ell pos limit)
      (ts-resreg-state-p (ts-scale-point 44 0 head col ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 144 pins prior)))
(local (defthmd ts-cell-first-two
 (implies (ts-cell-entry head col ell pos limit pins prior)
   (and (ts-scw-pair-entry head col ell pos limit pins prior)
        (ts-scw-entry 44 head col ell pos limit pins prior)))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 144) (i 136))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 144) (i 8)))
   :in-theory (union-theories '(ts-cell-entry ts-scw-entry ts-scw-pair-entry (:e ts-scale-clocks) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-cell-div-entry
 (implies (ts-cell-entry head col ell pos limit pins prior)
   (ts-scw-entry 45 head col ell pos limit (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use (ts-cell-first-two
    (:instance ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement (pc 44) (i 8))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 128)))
  :in-theory (union-theories '(ts-scw-pair-entry ts-scw-entry ts-scale-p ts-scw-slot ts-scale-next acl2::nth-of-nthcdr
     (:e ts-scale-clocks) (:e member-equal) (:e nfix) (:e zp) (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-cell-max-entry
 (implies (ts-cell-entry head col ell pos limit pins prior)
   (ts-scw-entry 46 head col ell pos limit (nthcdr 136 pins) (ts-mp-state-at 136 pins prior)))
 :hints (("Goal" :use (ts-cell-div-entry
    (:instance ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement (pc 45) (i 128)
        (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 136) (n 8)))
  :in-theory (union-theories '(ts-cell-entry ts-scw-entry ts-scale-p ts-scw-slot ts-scale-next acl2::nth-of-nthcdr
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e ts-scale-clocks) (:e member-equal)
     (:e nfix) (:e zp) (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-cell-the-next-score-or-the-exponential-loop-follows-after-144-clocks
 (implies (ts-cell-entry head col ell pos limit pins prior)
   (ts-resreg-state-p (ts-scale-next 46 7 head col ell pos limit) (nth 144 pins) (ts-mp-state-at 144 pins prior)))
 :hints (("Goal" :use (ts-cell-max-entry
   (:instance ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement
     (pc 46) (i 8) (pins (nthcdr 136 pins)) (prior (ts-mp-state-at 136 pins prior))))
   :in-theory (union-theories '(ts-scw-slot acl2::nth-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
     (:e ts-scale-clocks) (:e <) (:e natp) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-cell-head-frame
 (let ((n (ts-ahead-width bank)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
  (equal (ts-ahead-word bank n probe (ts-mp-state-at 136 pins prior)) (ts-ahead-word bank n probe prior))))
 :hints (("Goal" :use (ts-cell-first-two ts-cell-div-entry
   (:instance ts-hmax-the-head-maxima-and-sums-remain-unchanged-through-every-scaling-clock-before-the-maximum-store (pc 44) (n 8))
   (:instance ts-hmax-the-head-maxima-and-sums-remain-unchanged-through-every-scaling-clock-before-the-maximum-store (pc 45) (n 128)
      (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e ts-scale-clocks) (:e member-equal) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-cell-domain
 (implies (ts-cell-entry head col ell pos limit pins prior)
   (and (unsigned-byte-p 4 head) (unsigned-byte-p 10 (logapp 7 col head))))
 :hints (("Goal" :in-theory (e/d (ts-cell-entry ts-scale-p unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp ts-resreg-state-p ts-nc-live-window-p))))))
(local (defthmd ts-cell-scaled-type (unsigned-byte-p 40 (ts-scw-scaled word))
 :hints (("Goal" :in-theory (enable ts-scw-scaled bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-cell-inputs-at-maximum
 (let* ((row (logapp 7 col head)) (st (ts-mp-state-at 136 pins prior)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
  (and (ts-hmax-inputs head col st)
   (equal (ts-hmax-original head col st) (ts-hmax-word (ts-ahead-word :max 48 head prior) (ts-scw-scaled (ts-ard-word :score row prior)))))))
 :hints (("Goal" :use (ts-cell-first-two ts-cell-domain (:instance ts-cell-head-frame (bank :max) (probe head))
    (:instance ts-scw-the-136-fitted-clocks-scale-the-original-score-and-preserve-all-other-1023-rows (probe (logapp 7 col head)))
    (:instance ts-cell-scaled-type (word (ts-ard-word :score (logapp 7 col head) prior))))
   :in-theory (union-theories '(ts-hmax-inputs ts-hmax-original (:e ts-ahead-width) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-cell-the-144-clock-scale-and-maximum-block-computes-the-updated-head-and-preserves-every-other-head
 (let ((width (ts-ahead-width bank)) (row (logapp 7 col head)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 4 probe) (member-equal bank '(:max :sum)))
  (equal (ts-ahead-word bank width probe (ts-mp-state-at 144 pins prior))
     (if (and (equal bank :max) (equal probe head)) (ts-hmax-word (ts-ahead-word :max 48 head prior) (ts-scw-scaled (ts-ard-word :score row prior)))
       (ts-ahead-word bank width probe prior)))))
 :hints (("Goal" :use (ts-cell-max-entry ts-cell-head-frame ts-cell-inputs-at-maximum
   (:instance ts-hmax-the-eight-maximum-clocks-update-one-head-and-preserve-all-other-physical-maximum-and-sum-rows
     (pins (nthcdr 136 pins)) (prior (ts-mp-state-at 136 pins prior))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-cell-count (n) (if (zp n) 0 (1+ (ts-cell-count (1- n))))))
(local (defthmd ts-cell-score-hold
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (natp n) (<= n 8) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at n pins prior)) (ts-ard-word :score probe prior)))
 :hints (("Goal" :induct (ts-cell-count n) :in-theory (union-theories '((:induction ts-cell-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts (pc 46) (i (1- n)))
     (:instance ts-scd-scaling-clocks-outside-the-quotient-store-preserve-all-1024-score-rows (pc 46) (age (1- n)) (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
   :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e ts-scale-clocks) (:e member-equal) (:e equal) natp zp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(defthmd ts-cell-the-144-clock-block-replaces-only-its-selected-score
 (let ((row (logapp 7 col head)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (unsigned-byte-p 40 (ts-ard-word :score row prior)) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 144 pins prior))
      (if (equal probe row) (ts-scw-scaled (ts-ard-word :score row prior)) (ts-ard-word :score probe prior)))))
 :hints (("Goal" :use (ts-cell-first-two ts-cell-max-entry ts-scw-the-136-fitted-clocks-scale-the-original-score-and-preserve-all-other-1023-rows
   (:instance ts-cell-score-hold (n 8) (pins (nthcdr 136 pins)) (prior (ts-mp-state-at 136 pins prior))))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-cell-max-decode
 (equal (logext 48 (ts-hmax-word old score)) (max (logext 48 old) (logext 40 score))) :rule-classes nil))
(defthmd ts-cell-the-physical-score-and-head-maximum-are-the-original-program-results
 (let* ((row (logapp 7 col head)) (score (ts-ard-word :score row prior)) (maximum (ts-ahead-word :max 48 head prior))
        (next (ts-mp-state-at 144 pins prior)) (scaled (ts-cell-ref-scale score)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (and (equal (logext 40 (ts-ard-word :score row next)) scaled)
        (equal (logext 48 (ts-ahead-word :max 48 head next)) (acl2::tp-value :max (list (list :immediate (logext 48 maximum)) (list :immediate scaled)))))))
 :hints (("Goal" :use (ts-cell-domain
   (:instance ts-cell-the-144-clock-block-replaces-only-its-selected-score (probe (logapp 7 col head)))
   (:instance ts-cell-the-144-clock-scale-and-maximum-block-computes-the-updated-head-and-preserves-every-other-head (bank :max) (probe head))
   (:instance ts-cell-max-decode (old (ts-ahead-word :max 48 head prior)) (score (ts-scw-scaled (ts-ard-word :score (logapp 7 col head) prior))))
   (:instance ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide (word (ts-ard-word :score (logapp 7 col head) prior))))
 :in-theory (union-theories '(ts-hmax-inputs acl2::tp-value car-cons cdr-cons (:e ts-ahead-width) (:e member-equal) (:e equal)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))

(defun ts-cell-start (head col pos) (* 144 (+ (* head (1+ pos)) col)))
(defun ts-cell-coordinates-p (head col ell pos limit)
 (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos)))
(local (fgl::def-fgl-thm ts-cell-unique-bits
 (let ((pc (+ 44 (loghead 2 op))) (age (loghead 7 age0)) (h (loghead 3 h0)) (j (loghead 7 j0))
       (head (loghead 3 h1)) (col (loghead 7 j1)) (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 end)))
 (implies (and (ts-scale-p pc age h j ell pos limit) (ts-cell-coordinates-p head col ell pos limit)
        (equal (ts-scale-time pc age h j pos) (ts-cell-start head col pos)))
   (and (equal pc 44) (equal age 0) (equal h head) (equal j col)))) :rule-classes nil))
(local (defthmd ts-cell-fields
 (implies (ts-scale-p pc age h j ell pos limit)
    (and (equal (+ 44 (loghead 2 (- pc 44))) pc)
         (equal (loghead 7 age) age) (equal (loghead 3 h) h) (equal (loghead 7 j) j)
         (equal (loghead 3 ell) ell) (equal (loghead 7 pos) pos) (equal (loghead 7 limit) limit) (not (equal pc 47))))
 :hints (("Goal" :in-theory (enable ts-scale-p ts-scale-clocks ts-rwalk-domain acl2::loghead-identity unsigned-byte-p integer-range-p)))))
(local (defthmd ts-cell-digits
 (implies (ts-cell-coordinates-p head col ell pos limit) (and (equal (loghead 3 head) head) (equal (loghead 7 col) col)))
 :hints (("Goal" :in-theory (union-theories '(ts-cell-coordinates-p acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defthm ts-cell-unique
 (implies (and (ts-scale-p pc age h j ell pos limit) (ts-cell-coordinates-p head col ell pos limit)
      (equal (ts-scale-time pc age h j pos) (ts-cell-start head col pos)))
     (and (equal pc 44) (equal age 0) (equal h head) (equal j col))) :rule-classes nil
 :hints (("Goal" :use (ts-cell-fields ts-cell-digits
    (:instance ts-cell-unique-bits (op (- pc 44)) (age0 age) (h0 h) (j0 j) (h1 head) (j1 col) (l ell) (p pos) (end limit)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-cell-decode
 (implies (and (ts-scale-running-p s ell pos limit) (ts-cell-coordinates-p head col ell pos limit)
       (equal (ts-scale-at-time s) (ts-cell-start head col pos)))
   (equal s (ts-scale-point 44 0 head col ell pos limit))) :rule-classes nil
 :hints (("Goal" :use ((:instance ts-cell-unique (pc (nth 2 s)) (age (nth 3 s)) (h (nth 4 s)) (j (nth 5 s)))
    (:instance ts-cell-fields (pc (nth 2 s)) (age (nth 3 s)) (h (nth 4 s)) (j (nth 5 s))))
   :in-theory (union-theories '(ts-scale-running-p ts-scale-at-time ts-scale-point ts-awalk-point nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-cell-loop-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit) (ts-resreg-state-p (ts-scale-point 44 0 0 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-scale-span pos) pins prior)))
(local (defthmd ts-cell-loop-domain
 (let* ((k (ts-cell-start head col pos)) (end (+ k 144)) (span (ts-scale-span pos)) (start (ts-scale-point 44 0 0 0 ell pos limit)))
 (implies (ts-cell-coordinates-p head col ell pos limit)
    (and (ts-scale-p 44 0 head col ell pos limit) (ts-scale-running-p start ell pos limit) (equal (ts-scale-at-time start) 0)
      (natp k) (natp end) (natp span) (<= k span) (< k span) (<= end span))))
 :hints (("Goal" :cases ((equal head 0) (equal head 1) (equal head 2) (equal head 3) (equal head 4) (equal head 5) (equal head 6) (equal head 7)) :in-theory (enable ts-cell-start ts-cell-coordinates-p ts-scale-at-time
   ts-scale-running-p ts-scale-point ts-scale-p ts-scale-before ts-scale-clocks ts-scale-span ts-scale-time ts-awalk-point ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthmd ts-cell-plus-zero (implies (natp n) (and (equal (+ 0 n) n) (equal (+ n 0) n)))))
(defthmd ts-cell-every-causal-score-has-its-complete-144-clock-instruction-window-at-the-specified-time
 (let ((k (ts-cell-start head col pos)))
 (implies (and (ts-cell-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit))
   (ts-cell-entry head col ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use (ts-cell-loop-domain
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos)) (i (ts-cell-start head col pos)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-scale-span pos)) (i (+ (ts-cell-start head col pos) 144)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-cell-start head col pos)) (n 144))
     (:instance ts-scale-every-live-clock-visits-the-required-head-position-and-instruction (n (ts-cell-start head col pos)) (start (ts-scale-point 44 0 0 0 ell pos limit)))
     (:instance ts-cell-decode (s (ts-scale-at (ts-cell-start head col pos) (ts-scale-point 44 0 0 0 ell pos limit)))))
   :in-theory (union-theories '(ts-cell-entry ts-cell-loop-p ts-cell-plus-zero acl2::nth-of-nthcdr acl2::nfix-when-natp (:e nfix) (:e binary-+) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
