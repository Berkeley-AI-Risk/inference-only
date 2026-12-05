; Derive the initial maximum and sum for each head and preserve all unused physical rows throughout the score traversal.
(in-package "SV")
(include-book "fitted-trained-attention-head-memory-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(defun ts-ahinit-pc (bank) (if (eq bank :max) 40 41))
(defun ts-ahinit-value (bank) (if (eq bank :max) (loghead 48 (- (expt 2 40))) 0))
(defun ts-ahinit-simple (bank next) (ts-launch-word (ts-ahead-width bank) '("core" . "simple_value") next))
(defun ts-ahinit-bus (bank n)
 (if (zp n) 0 (svex-call 'concat (list (1- n) (ts-ahinit-bus bank (1- n))
      (svex-call 'partsel (list 0 1 (ts-ahead-di bank (1- n))))))))
(defun ts-ahinit-guard (bank age)
 (if (eql age 2) (ts-factor-cursor (ts-ahinit-pc bank) age)
   (m5d-vg-all (list (ts-factor-cursor (ts-ahinit-pc bank) age) (m5d-vg-test '=== (ts-ahinit-simple bank nil) (ts-ahinit-value bank))))))
(defun ts-ahinit-port (bank age actual)
 (ts-qd-selected (ts-ahinit-guard bank age)
   (if actual (if (eql age 7) (ts-ahinit-bus bank (ts-ahead-width bank)) (ts-ahinit-simple bank t)) (ts-ahinit-value bank))))
(ts-factor-compare (ts-ahinit-port :max 2 t) (ts-ahinit-port :max 2 nil) ts-ahinit-max-2)
(ts-factor-compare (ts-ahinit-port :max 3 t) (ts-ahinit-port :max 3 nil) ts-ahinit-max-3)
(ts-factor-compare (ts-ahinit-port :max 4 t) (ts-ahinit-port :max 4 nil) ts-ahinit-max-4)
(ts-factor-compare (ts-ahinit-port :max 5 t) (ts-ahinit-port :max 5 nil) ts-ahinit-max-5)
(ts-factor-compare (ts-ahinit-port :max 6 t) (ts-ahinit-port :max 6 nil) ts-ahinit-max-6)
(ts-factor-compare (ts-ahinit-port :max 7 t) (ts-ahinit-port :max 7 nil) ts-ahinit-max-7)
(ts-factor-compare (ts-ahinit-port :sum 2 t) (ts-ahinit-port :sum 2 nil) ts-ahinit-sum-2)
(ts-factor-compare (ts-ahinit-port :sum 3 t) (ts-ahinit-port :sum 3 nil) ts-ahinit-sum-3)
(ts-factor-compare (ts-ahinit-port :sum 4 t) (ts-ahinit-port :sum 4 nil) ts-ahinit-sum-4)
(ts-factor-compare (ts-ahinit-port :sum 5 t) (ts-ahinit-port :sum 5 nil) ts-ahinit-sum-5)
(ts-factor-compare (ts-ahinit-port :sum 6 t) (ts-ahinit-port :sum 6 nil) ts-ahinit-sum-6)
(ts-factor-compare (ts-ahinit-port :sum 7 t) (ts-ahinit-port :sum 7 nil) ts-ahinit-sum-7)

(local (defthmd ts-ahinit-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ahinit-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ahinit-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-ahinit-known-equality m5d-vg-all ts-ahinit-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-next-arithmetic
 (implies (natp i) (and (posp (+ 1 i)) (integerp (+ 1 i)) (equal (+ -1 (+ 1 i)) i)))))
(local (defthmd ts-ahinit-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior)
   (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(zp natp ts-ahinit-next-arithmetic) (theory 'minimal-theory))))))
(local (defthmd ts-ahinit-bus-eval
 (equal (svex-eval (ts-ahinit-bus bank n) env) (ts-ahead-data bank n env))
 :hints (("Goal" :induct (ts-ahinit-bus bank n) :in-theory (e/d (ts-ahinit-bus ts-ahead-data svex-eval svexlist-eval svex-apply)
        (ts-ahead-di 4vec-part-select 4vec-concat))))))
(local (defthmd ts-ahinit-cases
 (implies (and (member-equal bank '(:max :sum)) (member-equal age '(2 3 4 5 6 7)))
  (equal (svex-eval (ts-ahinit-port bank age t) env) (svex-eval (ts-ahinit-port bank age nil) env)))
 :hints (("Goal" :use (ts-ahinit-max-2 ts-ahinit-max-3 ts-ahinit-max-4 ts-ahinit-max-5 ts-ahinit-max-6 ts-ahinit-max-7 ts-ahinit-sum-2 ts-ahinit-sum-3 ts-ahinit-sum-4 ts-ahinit-sum-5 ts-ahinit-sum-6 ts-ahinit-sum-7)
    :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ahinit-guard-on
 (implies (and (member-equal bank '(:max :sum)) (natp age) (ts-factor-clock-p (ts-ahinit-pc bank) age env)
    (or (equal age 2) (equal (svex-eval (ts-ahinit-simple bank nil) env) (ts-ahinit-value bank))))
   (equal (svex-eval (ts-ahinit-guard bank age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ahinit-guard ts-ahinit-cursor-value ts-ahinit-known-equality ts-ahinit-eval-bitand
    m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e ts-ahinit-pc) (:e ts-ahinit-value) (:e natp) (:e integerp)
    (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-transfer
 (implies (and (member-equal bank '(:max :sum)) (member-equal age '(2 3 4 5 6 7)) (natp age) (ts-factor-clock-p (ts-ahinit-pc bank) age env)
    (or (equal age 2) (equal (svex-eval (ts-ahinit-simple bank nil) env) (ts-ahinit-value bank))))
  (equal (if (equal age 7) (ts-ahead-data bank (ts-ahead-width bank) env) (svex-eval (ts-ahinit-simple bank t) env)) (ts-ahinit-value bank)))
 :hints (("Goal" :use (ts-ahinit-guard-on ts-ahinit-cases
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ahinit-guard bank age)) (rhs (if (eql age 7) (ts-ahinit-bus bank (ts-ahead-width bank)) (ts-ahinit-simple bank t))))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-ahinit-guard bank age)) (rhs (ts-ahinit-value bank))))
  :in-theory (union-theories '(ts-ahinit-port ts-qd-selected ts-ahinit-bus-eval member-equal ts-row-eval-of-integer (:e ts-ahinit-value)
     (:e integerp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-simple-follows
 (implies (and (member-equal bank '(:max :sum)) (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-ahinit-simple bank nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ahinit-simple bank t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width (ts-ahead-width bank)) (path '("core" . "simple_value"))
   (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-ahinit-next-state ts-ahinit-simple ts-mp-env-at ts-factor-rising-env member-equal (:e ts-ahead-width) (:e car) (:e cdr) (:e consp)
     (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ahinit-clock-p (bank i pins prior) (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-ahinit-pc bank) i (ts-mp-env-at i pins prior))))
(defun ts-ahinit-window (bank n pins prior)
 (if (zp n) t (and (ts-ahinit-clock-p bank (1- n) pins prior) (ts-ahinit-window bank (1- n) pins prior))))
(local (defthmd ts-ahinit-window-at
 (implies (and (natp i) (natp n) (< i n) (ts-ahinit-window bank n pins prior)) (ts-ahinit-clock-p bank i pins prior))
 :hints (("Goal" :induct (ts-ahinit-window bank n pins prior) :in-theory (e/d (ts-ahinit-window natp zp) (ts-ahinit-clock-p)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not-induct t))))
(local (defthmd ts-ahinit-seed-next
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (member-equal bank '(:max :sum)) (ts-ahinit-window bank 8 pins prior) (member-equal i '(2 3 4 5 6))
      (or (equal i 2) (equal (svex-eval (ts-ahinit-simple bank nil) env) (ts-ahinit-value bank))))
   (equal (svex-eval (ts-ahinit-simple bank nil) (ts-mp-env-at (1+ i) pins prior)) (ts-ahinit-value bank))))
 :hints (("Goal" :use (ts-ahinit-simple-follows (:instance ts-ahinit-transfer (env (ts-mp-env-at i pins prior)) (age i)) (:instance ts-ahinit-window-at (n 8)))
  :in-theory (union-theories '(ts-ahinit-clock-p member-equal (:e car) (:e cdr) (:e consp) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ahinit-the-signed-maximum-sentinel-and-zero-sum-reach-the-independent-physical-store-data
 (implies (and (member-equal bank '(:max :sum)) (ts-ahinit-window bank 8 pins prior))
  (equal (ts-ahead-data bank (ts-ahead-width bank) (ts-mp-env-at 7 pins prior)) (ts-ahinit-value bank)))
 :hints (("Goal" :use ((:instance ts-ahinit-seed-next (i 2))
      (:instance ts-ahinit-seed-next (i 3))
      (:instance ts-ahinit-seed-next (i 4))
      (:instance ts-ahinit-seed-next (i 5))
      (:instance ts-ahinit-seed-next (i 6))
    (:instance ts-ahinit-transfer (age 7) (env (ts-mp-env-at 7 pins prior))) (:instance ts-ahinit-window-at (n 8) (i 7)))
  :in-theory (union-theories '(ts-ahinit-clock-p (:e natp) (:e <) (:e binary-+) (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defun ts-ahinit-start (bank head) (+ (* 16 head) (if (eq bank :max) 0 8)))
(defun ts-ahinit-store (bank head) (+ (ts-ahinit-start bank head) 7))
(local (defthmd ts-ahinit-slot-offset
 (let ((pc (ts-ahinit-pc bank)) (k (ts-ahinit-start bank head)))
 (implies (and (member-equal bank '(:max :sum)) (unsigned-byte-p 3 head) (unsigned-byte-p 3 age) (ts-rwalk-domain ell pos limit))
   (and (ts-awalk-active-p pc age head 0 0 ell pos limit) (natp k) (natp age) (equal (ts-aslot-offset pc age head 0 0 pos) (+ k age)))))
 :hints (("Goal" :in-theory (e/d (ts-ahinit-start ts-ahinit-pc ts-awalk-active-p ts-aslot-offset ts-awalk-span ts-awalk-remaining ts-rwalk-domain
    unsigned-byte-p integer-range-p) (loghead))))))
(local (defthmd ts-ahinit-fields
 (implies (and (ts-resreg-state-p (ts-awalk-point pc age head col inner ell pos limit) p st) (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p st)) 0))
  (and (ts-factor-clock-p pc age (ts-qn-env p st)) (equal (svex-eval (ts-gain-row) (ts-qn-env p st)) head)))
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-point ts-resreg-state-p ts-body-state ts-factor-clock-p ts-gain-row acl2::cons-equal car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-pin-in-suffix
 (implies (and (natp k) (natp n)) (equal (nth n (nthcdr k pins)) (nth (+ k n) pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-ahinit-reached-clock
 (let* ((k (ts-ahinit-start bank head)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
 (implies (and (member-equal bank '(:max :sum)) (unsigned-byte-p 3 head) (unsigned-byte-p 3 age) (ts-aslot-entry-p ell pos limit pins prior))
   (ts-ahinit-clock-p bank age ps st)))
 :hints (("Goal" :use (ts-ahinit-slot-offset (:instance ts-aslot-each-score-component-and-clear-has-a-unique-clock-in-the-live-pin-history
     (pc (ts-ahinit-pc bank)) (col 0) (inner 0))
    (:instance ts-ahinit-fields (pc (ts-ahinit-pc bank)) (col 0) (inner 0)
      (p (nth (+ (ts-ahinit-start bank head) age) pins)) (st (ts-mp-state-at (+ (ts-ahinit-start bank head) age) pins prior))))
   :in-theory (union-theories '(ts-aslot-entry-p ts-ahinit-clock-p ts-mp-env-at ts-ahinit-pin-in-suffix ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-reached-window
 (let* ((k (ts-ahinit-start bank head)))
 (implies (and (member-equal bank '(:max :sum)) (unsigned-byte-p 3 head) (ts-aslot-entry-p ell pos limit pins prior))
   (ts-ahinit-window bank 8 (nthcdr k pins) (ts-mp-state-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-ahinit-reached-clock (age 0))
     (:instance ts-ahinit-reached-clock (age 1))
     (:instance ts-ahinit-reached-clock (age 2))
     (:instance ts-ahinit-reached-clock (age 3))
     (:instance ts-ahinit-reached-clock (age 4))
     (:instance ts-ahinit-reached-clock (age 5))
     (:instance ts-ahinit-reached-clock (age 6))
     (:instance ts-ahinit-reached-clock (age 7)))
   :in-theory (union-theories '(ts-ahinit-window (:e unsigned-byte-p) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ahinit-each-head-receives-the-specified-initial-value-on-its-own-store-clock
 (implies (and (member-equal bank '(:max :sum)) (unsigned-byte-p 3 head) (ts-aslot-entry-p ell pos limit pins prior))
   (equal (ts-ahead-data bank (ts-ahead-width bank) (ts-mp-env-at (ts-ahinit-store bank head) pins prior)) (ts-ahinit-value bank)))
 :hints (("Goal" :use (ts-ahinit-reached-window (:instance ts-ahinit-slot-offset (age 0))
    (:instance ts-ahinit-the-signed-maximum-sentinel-and-zero-sum-reach-the-independent-physical-store-data
        (pins (nthcdr (ts-ahinit-start bank head) pins)) (prior (ts-mp-state-at (ts-ahinit-start bank head) pins prior))))
   :in-theory (union-theories '(ts-ahinit-store ts-aslot-entry-p ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e unsigned-byte-p)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ahinit-entry
 (let ((s (ts-awalk-point 40 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit) (and (ts-awalk-running-p s ell pos limit) (equal (ts-awalk-left s) (ts-awalk-span pos)) (natp (ts-awalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-awalk-point ts-awalk-running-p ts-awalk-active-p ts-awalk-left ts-awalk-remaining ts-awalk-span
   ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ahinit-live
 (let ((s (ts-awalk-at i (ts-awalk-point 40 0 0 0 0 ell pos limit))))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp i) (< i (ts-awalk-span pos)))
   (and (ts-resreg-state-p s (nth i pins) (ts-mp-state-at i pins prior)) (ts-awalk-running-p s ell pos limit)
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))
 :hints (("Goal" :use (ts-ahinit-entry (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-awalk-span pos)))
    (:instance ts-awalk-every-live-clock-follows-the-head-position-and-component-loops
      (start (ts-awalk-point 40 0 0 0 0 ell pos limit)) (n i)))
   :in-theory (union-theories '(ts-aslot-entry-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-ahinit-touches (bank pc age head probe)
 (and (member-equal pc (ts-ahead-writers bank)) (equal age 7) (equal probe head)))
(defun ts-ahinit-time-test (bank clock probe)
 (and (unsigned-byte-p 3 probe) (equal clock (ts-ahinit-store bank probe))))
(local (fgl::def-fgl-thm ts-ahinit-time-bits
 (let ((bank (if m :max :sum)) (pc (+ 40 (loghead 2 site))) (age (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j))
       (inner (loghead 3 z)) (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 end)) (probe (loghead 4 r)))
  (implies (ts-awalk-active-p pc age head col inner ell pos limit)
   (iff (ts-ahinit-touches bank pc age head probe) (ts-ahinit-time-test bank (ts-aslot-offset pc age head col inner pos) probe)))) :rule-classes nil))
(local (defthmd ts-ahinit-recover-site
 (implies (ts-awalk-active-p pc age head col inner ell pos limit) (equal (+ 40 (loghead 2 (- pc 40))) pc))
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-active-p member-equal (:e car) (:e cdr) (:e consp) (:e binary-+) (:e unary--) (:e loghead)) (theory 'minimal-theory))))))
(local (defthmd ts-ahinit-time
 (implies (and (ts-awalk-active-p pc age head col inner ell pos limit) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (iff (ts-ahinit-touches bank pc age head probe) (ts-ahinit-time-test bank (ts-aslot-offset pc age head col inner pos) probe)))
 :hints (("Goal" :use (ts-ahinit-recover-site (:instance ts-ahinit-time-bits (m (eq bank :max)) (site (- pc 40)) (a age) (h head) (j col)
      (z inner) (l ell) (p pos) (end limit) (r probe)))
    :in-theory (union-theories '(ts-awalk-active-p ts-rwalk-domain member-equal acl2::loghead-identity (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-running-fields
 (let ((env (ts-qn-env p st)))
 (implies (and (ts-resreg-state-p (ts-awalk-point pc age head col inner ell pos limit) p st)
      (ts-awalk-active-p pc age head col inner ell pos limit) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-qa-clock-p env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env))
      (iff (and (ts-ahead-write-p bank env) (equal probe (svex-eval (ts-gain-row) env))) (ts-ahinit-touches bank pc age head probe)))))
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-point ts-resreg-state-p ts-body-state ts-gain-row ts-qa-clock-p ts-ahead-write-p ts-ahinit-touches
    ts-awalk-active-p acl2::cons-equal car-cons cdr-cons member-equal unsigned-byte-p integer-range-p (:e expt) (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-point-pos
 (equal (nth 8 (ts-awalk-point pc age head col inner ell pos limit)) pos)
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-point nth car-cons cdr-cons (:e zp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-ahinit-time-from-state
 (let ((env (ts-qn-env p st)))
 (implies (and (ts-resreg-state-p s p st) (ts-awalk-running-p s ell pos limit) (equal (svex-eval (ts-control-cancel-form) env) 0)
      (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (and (ts-qa-clock-p env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env))
       (iff (and (ts-ahead-write-p bank env) (equal probe (svex-eval (ts-gain-row) env)))
             (ts-ahinit-time-test bank (- (ts-awalk-span pos) (ts-awalk-left s)) probe)))))
 :hints (("Goal" :use ((:instance ts-ahinit-running-fields (pc (nth 2 s)) (age (nth 3 s)) (head (nth 4 s)) (col (nth 5 s)) (inner (nth 6 s)))
     (:instance ts-ahinit-time (pc (nth 2 s)) (age (nth 3 s)) (head (nth 4 s)) (col (nth 5 s)) (inner (nth 6 s)))
     (:instance ts-ahinit-point-pos (pc (nth 2 s)) (age (nth 3 s)) (head (nth 4 s)) (col (nth 5 s)) (inner (nth 6 s))))
   :in-theory (union-theories '(ts-awalk-running-p ts-aslot-offset ts-awalk-left) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-clock-arithmetic
 (implies (and (natp span) (natp i)) (equal (- span (- span i)) i))))
(local (defthmd ts-ahinit-controls-at
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe) (natp i) (< i (ts-awalk-span pos)))
   (and (ts-qn-bits-p (nth i pins)) (ts-qa-clock-p env) (unsigned-byte-p 3 (svex-eval (ts-gain-row) env))
       (iff (and (ts-ahead-write-p bank env) (equal probe (svex-eval (ts-gain-row) env))) (ts-ahinit-time-test bank i probe)))))
 :hints (("Goal" :use (ts-ahinit-entry ts-ahinit-live (:instance ts-ahinit-clock-arithmetic (span (ts-awalk-span pos)))
    (:instance ts-ahinit-time-from-state (s (ts-awalk-at i (ts-awalk-point 40 0 0 0 0 ell pos limit))) (p (nth i pins)) (st (ts-mp-state-at i pins prior)))
    (:instance ts-awalk-every-live-clock-follows-the-head-position-and-component-loops (n i) (start (ts-awalk-point 40 0 0 0 0 ell pos limit)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-awalk-span pos))))
   :in-theory (union-theories '(ts-aslot-entry-p ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ahinit-state-edge
 (let ((st (ts-mp-state-at i pins prior)) (p (nth i pins)) (w (ts-ahead-width bank)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe) (natp i) (< i (ts-awalk-span pos)))
   (equal (ts-ahead-word bank w probe (ts-row-state-after st p))
      (if (ts-ahinit-time-test bank i probe) (ts-ahinit-value bank) (ts-ahead-word bank w probe st)))))
 :hints (("Goal" :use (ts-ahinit-controls-at (:instance ts-ahinit-each-head-receives-the-specified-initial-value-on-its-own-store-clock (head probe))
   (:instance ts-ahead-the-entire-forty-eight-bit-maximum-or-forty-bit-sum-word-updates-only-for-the-selected-head
      (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)) (n (ts-ahead-width bank))))
  :cases ((ts-ahinit-time-test bank i probe)) :in-theory (union-theories '(ts-ahinit-time-test ts-mp-env-at member-equal (:e ts-ahead-width)
      (:e natp) (:e <) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defun ts-ahinit-done (bank n probe)
 (and (unsigned-byte-p 3 probe) (< (ts-ahinit-store bank probe) n)))
(local (defthmd ts-ahinit-arithmetic
 (implies (and (natp n) (posp n) (<= n span) (integerp span) (unsigned-byte-p 4 probe))
   (and (natp (1- n)) (<= (1- n) span) (< (1- n) span)
        (equal (ts-ahinit-done bank n probe) (or (ts-ahinit-time-test bank (1- n) probe) (ts-ahinit-done bank (1- n) probe)))))
 :hints (("Goal" :in-theory (enable ts-ahinit-done ts-ahinit-time-test ts-ahinit-store ts-ahinit-start unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-ahinit-zero
 (implies (unsigned-byte-p 4 probe) (not (ts-ahinit-done bank 0 probe)))
 :hints (("Goal" :in-theory (enable ts-ahinit-done ts-ahinit-store ts-ahinit-start unsigned-byte-p integer-range-p)))))
(defthmd ts-ahinit-every-clock-of-the-score-traversal-preserves-each-maximum-or-sum-until-its-one-initializing-write
 (let ((width (ts-ahead-width bank)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe) (natp n) (<= n (ts-awalk-span pos)))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior))
          (if (ts-ahinit-done bank n probe) (ts-ahinit-value bank) (ts-ahead-word bank width probe prior)))))
 :hints (("Goal" :induct (ts-mp-state-at n pins prior) :in-theory (union-theories '((:induction ts-mp-state-at) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-ahinit-entry (:instance ts-ahinit-arithmetic (span (ts-awalk-span pos)))
       (:instance ts-ahinit-state-edge (i (1- n))))
   :expand ((ts-mp-state-at n pins prior))
   :in-theory (union-theories '(ts-aslot-entry-p natp posp zp) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use (ts-ahinit-zero) :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ahinit-end-facts
 (implies (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 4 probe))
   (and (natp (ts-awalk-span pos)) (<= (ts-awalk-span pos) (ts-awalk-span pos)) (equal (ts-ahinit-done bank (ts-awalk-span pos) probe) (unsigned-byte-p 3 probe))))
 :hints (("Goal" :in-theory (enable ts-ahinit-done ts-ahinit-store ts-ahinit-start ts-rwalk-domain ts-awalk-span unsigned-byte-p integer-range-p)))))
(defthmd ts-ahinit-the-trained-tape-reaches-score-scaling-with-all-eight-maximum-sentinels-and-zero-sums
 (let ((n (ts-awalk-span pos)) (width (ts-ahead-width bank)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 n) pins prior)
     (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at (+ 109976 n) pins prior))
        (if (unsigned-byte-p 3 probe) (ts-ahinit-value bank) (ts-ahead-word bank width probe (ts-mp-state-at 109976 pins prior))))))
 :hints (("Goal" :use (ts-aslot-the-traversal-entry-follows-from-the-original-trained-tape (:instance ts-ahinit-end-facts (ell 0))
   (:instance ts-ahinit-every-clock-of-the-score-traversal-preserves-each-maximum-or-sum-until-its-one-initializing-write
    (n (ts-awalk-span pos)) (ell 0) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior))))
   :in-theory (union-theories '(ts-kwalk-tape-entry-p ts-rwalk-domain ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e natp) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
