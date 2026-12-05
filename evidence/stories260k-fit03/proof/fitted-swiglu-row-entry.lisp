; Derive the two data contacts and the complete control sequence from the activation row entry.
(in-package "SV")
(include-book "fitted-swiglu-clock-sequence" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-fo-first-nine
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (natp i) (< i 9))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
      (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row)))
 :hints (("Goal" :use ((:instance ts-fk-every-observed-clock-has-the-specified-program-counter-age-and-row (n 9)))
   :in-theory (union-theories '(ts-fk-two-inputs-p (:e <) (:e natp) (:e nfix)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-gate-address-size
 (implies (ts-fk-start-p row ell pos limit pins prior) (unsigned-byte-p 9 row))
 :hints (("Goal" :in-theory (e/d (ts-fk-start-p ts-fk-site-p unsigned-byte-p integer-range-p) (ts-fk-aligned-p ts-mp-env-at))))))
(local (defthmd ts-fo-first-two-edges
 (and (equal (ts-mp-state-at 0 pins prior) prior) (equal (ts-qn-env (nth 0 pins) prior) (ts-mp-env-at 0 pins prior))
      (equal (ts-factor-rising-env (nth 0 pins) (nth 1 pins) prior) (ts-mp-env-at 1 pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior))
   :in-theory (e/d (ts-factor-rising-env ts-mp-env-at) (ts-qn-env nth ts-row-state-after ts-mp-state-at))))))
(local (defthmd ts-fo-row-is-eight-bits
 (implies (ts-fk-start-p row ell pos limit pins prior) (unsigned-byte-p 8 row))
 :hints (("Goal" :in-theory (union-theories '(ts-fk-start-p ts-fk-site-p) (theory 'minimal-theory))))))
(local (defthmd ts-fo-gate-was-read
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior))
   (equal (svex-eval (ts-fv-gate) (ts-mp-env-at 2 pins prior)) (ts-gw-word t row prior)))
 :hints (("Goal" :use ((:instance ts-ft-a-later-swiglu-read-sees-the-cell-from-the-beginning-of-the-row (k 0) (pc 75) (bank :gate))
       (:instance ts-fo-first-nine (i 0)) (:instance ts-fo-first-nine (i 1)) ts-fo-row-is-eight-bits ts-fo-gate-address-size)
   :expand ((ts-ft-ram-span-p 0 t pins prior))
   :in-theory (union-theories '(ts-fo-first-two-edges ts-fv-gate ts-fr-read-p ts-fr-clock-p
     (:e ts-fr-readers) (:e ts-fr-width) (:e member-equal) (:e ts-fk-pc) (:e ts-fk-age)
     (:e zp) (:e equal) (:e <) (:e binary-+) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-starting-gate-is-defined
 (implies (ts-fy-entry-p row ram tape prior) (unsigned-byte-p 40 (ts-gw-word t row prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-fy-entry-p ts-fs-initial-p) (theory 'minimal-theory))))))
(local (defthmd ts-fo-a-names
 (and (equal (ts-ft-reg :a nil t) (ts-norm-a "a_q" t)) (equal (ts-ft-reg :a t nil) (ts-div-source :a)))
 :hints (("Goal" :in-theory (enable ts-ft-reg ts-ft-width ts-div-source ts-norm-a ts-launch-word)))))
(local (defthmd ts-fo-folded-gate-width (unsigned-byte-p 64 (ts-fv-value pc env))
 :hints (("Goal" :in-theory (enable ts-fv-value)))))
(local (defthmd ts-fo-gate-magnitude-at-eight
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (ts-fy-entry-p row ram tape prior))
    (equal (ts-ft-variable :a nil 8 pins prior) (ts-fv-value 75 (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :use ((:instance ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value (pc 75) (prior (ts-mp-state-at 2 pins prior)) (pins (nthcdr 2 pins)))
       (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (i 7) (slot :a) (operand nil))
       ts-fo-starting-gate-is-defined ts-fo-gate-was-read
       (:instance ts-fo-first-nine (i 2))
       (:instance ts-fo-first-nine (i 3))
       (:instance ts-fo-first-nine (i 4))
       (:instance ts-fo-first-nine (i 5))
       (:instance ts-fo-first-nine (i 6))
       (:instance ts-fo-first-nine (i 7)))
   :expand ((ts-fv-aligned-p 5 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior))
       (ts-fv-aligned-p 4 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior))
       (ts-fv-aligned-p 3 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior))
       (ts-fv-aligned-p 2 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior))
       (ts-fv-aligned-p 1 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior))
       (ts-fv-aligned-p 0 75 (nthcdr 2 pins) (ts-mp-state-at 2 pins prior)))
   :in-theory (union-theories '(ts-ft-variable ts-fo-a-names ts-fv-inputs-p
         ts-ft-shifting-the-input-to-any-clock-preserves-its-observations acl2::nth-of-nthcdr
         (:e ts-fk-pc) (:e ts-fk-age) (:e member-equal) (:e integerp) (:e natp) (:e zp) (:e nfix) (:e booleanp) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fo-the-exponential-input-is-the-gate-magnitude-from-the-starting-array
 (let ((x (svex-eval (ts-div-source :a) (ts-mp-env-at 9 pins prior))))
  (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (ts-fy-entry-p row ram tape prior))
    (and (equal x (ts-fv-value 75 (ts-mp-env-at 2 pins prior))) (unsigned-byte-p 64 x)
       (equal (svex-eval (ts-fv-gate) (ts-mp-env-at 2 pins prior)) (ts-gw-word t row prior)))))
 :hints (("Goal" :use ((:instance ts-fo-first-nine (i 8)) ts-fo-gate-magnitude-at-eight ts-fo-gate-was-read
       (:instance ts-fo-folded-gate-width (pc 75) (env (ts-mp-env-at 2 pins prior)))
       (:instance ts-ft-the-fitted-scalar-latch-fetches-on-zero-and-holds-on-one (pc 76) (slot :a) (age 0) (env (ts-mp-env-at 8 pins prior)))
       (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (i 8) (slot :a) (operand t)))
    :in-theory (union-theories '(ts-ft-variable ts-fo-a-names ts-ft-read-p (:e ts-ft-width) (:e ts-ft-readers)
        (:e ts-fk-pc) (:e ts-fk-age) (:e member-equal) (:e not) (:e booleanp) (:e equal) (:e natp) (:e <) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-fo-count (n) (if (zp n) 0 (1+ (ts-fo-count (1- n))))))

(defthmd ts-fo-a-live-window-contains-each-of-its-prefixes
 (implies (and (natp n) (natp i) (<= i n) (ts-nc-live-window-p n pins prior))
    (and (ts-nc-live-window-p i pins prior)
      (implies (< i n) (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (e/d (ts-fo-count ts-nc-live-window-p natp zp)
      (ts-qn-bits-p ts-mp-env-at svex-eval nth ts-control-cancel-form)))
   ("Subgoal *1/2" :cases ((equal i n) (equal i (1- n))))))

(defun ts-fo-row-data-p (row ell pos limit pins ram tape prior)
 (and (ts-fk-start-p row ell pos limit pins prior) (ts-fy-entry-p row ram tape prior)
      (ts-nc-live-window-p 192 pins prior)
      (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-mp-env-at 9 pins prior)))))

(local (defthmd ts-fo-two-ready-issues
 (implies (ts-fo-row-data-p row ell pos limit pins ram tape prior)
    (and (ts-fk-two-inputs-p 192 pins prior) (ts-fs-run-p row pins prior)
         (ts-fd-operands-p 82 (ts-mp-env-at 58 pins prior))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 192) (i 9))
          (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 192) (i 58))
          ts-fo-the-exponential-input-is-the-gate-magnitude-from-the-starting-array
          ts-fk-the-divider-receives-a-positive-divisor-before-the-controller-tests-it)
     :in-theory (union-theories '(ts-fo-row-data-p ts-fk-source-p ts-fk-two-inputs-p (:e equal) (:e <) (:e natp) (:e nfix))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule
 (implies (ts-fo-row-data-p row ell pos limit pins ram tape prior)
     (and (ts-fs-run-p row pins prior) (ts-fd-operands-p 82 (ts-mp-env-at 58 pins prior))
          (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
          (implies (and (natp i) (< i 192))
           (and (ts-qn-bits-p (nth i pins)) (ts-fk-aligned-p i row ell pos limit (ts-mp-env-at i pins prior))
                (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
                (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row)))))
 :hints (("Goal" :use (ts-fo-two-ready-issues
       (:instance ts-fk-every-observed-clock-has-the-specified-program-counter-age-and-row (n 192))
       (:instance ts-fk-one-starting-coordinate-determines-every-clock-of-the-activation-row (n 192)))
   :in-theory (union-theories '(ts-fo-row-data-p ts-fk-start-p (:e <) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-fo-sum-guard ()
 (m5d-vg-all (list (ts-gm-sites '(75 76 77 78 79 80 81 82 83)) (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-fo-sum-port (next)
 (ts-qd-selected (ts-fo-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-fo-sum-port t) (ts-fo-sum-port nil) ts-fo-physical-sum-holds)
(local (defthmd ts-fo-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fo-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-fo-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-fo-known-equality ts-fo-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-fo-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fo-sum-guard-on
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) '(75 76 77 78 79 80 81 82 83))
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-fo-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fo-sum-guard ts-fo-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-fo-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fo-the-activation-instructions-preserve-the-sum-operand-latch
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) '(75 76 77 78 79 80 81 82 83))
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-fo-physical-sum-holds ts-fo-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fo-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fo-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-fo-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fo-sum-latch-next
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at (1+ i) pins prior))
          (svex-eval (ts-rms-ss t t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))
      (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
     :expand ((ts-mp-state-at (1+ i) pins prior))
     :in-theory (e/d (ts-rms-ss ts-mp-env-at ts-factor-rising-env) (ts-qn-env ts-row-state-after nth ts-mp-state-at ts-launch-word svex-eval))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-same-sum-operand (equal (ts-exp-ss-source) (ts-rms-ss t nil))
 :hints (("Goal" :in-theory (enable ts-exp-ss-source ts-rms-ss)))))

(local (fgl::def-fgl-thm ts-fo-pc-set-checked
 (let ((k (loghead 8 i))) (implies (< k 192) (member-equal (ts-fk-pc k) '(75 76 77 78 79 80 81 82 83)))) :rule-classes nil))
(local (defthmd ts-fo-pc-in-the-set
 (implies (and (natp i) (< i 192)) (member-equal (ts-fk-pc i) '(75 76 77 78 79 80 81 82 83)))
 :hints (("Goal" :use (ts-fo-pc-set-checked (:instance acl2::loghead-identity (acl2::size 8) (acl2::i i)))
   :in-theory (e/d (natp unsigned-byte-p integer-range-p) (ts-fk-pc loghead member-equal)) :do-not-induct t))))
(local (defthmd ts-fo-one-sum-clock
 (let ((x (svex-eval (ts-rms-ss t nil) (ts-mp-env-at i pins prior))))
 (implies (and (natp i) (< i 192) (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior))
          (unsigned-byte-p 48 x)) (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at (1+ i) pins prior)) x)))
 :hints (("Goal" :use (ts-fo-pc-in-the-set ts-fo-sum-latch-next
     (:instance ts-fo-the-activation-instructions-preserve-the-sum-operand-latch (env (ts-mp-env-at i pins prior))))
   :in-theory (union-theories '(ts-factor-clock-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-fo-clocks-p (n pins prior)
 (if (zp n) t (let ((i (1- n))) (and (ts-qn-bits-p (nth i pins))
    (ts-factor-clock-p (ts-fk-pc i) (ts-fk-age i) (ts-mp-env-at i pins prior)) (ts-fo-clocks-p i pins prior))))))
(local (defthmd ts-fo-offset-arithmetic
 (implies (and (natp n) (not (zp n)) (<= n 192))
  (and (natp (1- n)) (< (1- n) 192) (<= (1- n) 192) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(local (defthmd ts-fo-no-sum-writes
 (let ((x (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior))))
  (implies (and (natp n) (<= n 192) (ts-fo-clocks-p n pins prior) (unsigned-byte-p 48 x))
     (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at n pins prior)) x)))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (union-theories '((:induction ts-fo-count) ts-fo-clocks-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-fo-one-sum-clock (i (1- n))) ts-fo-offset-arithmetic)
     :in-theory (union-theories '(ts-fo-clocks-p natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fo-first-nine-clocks
 (implies (and (ts-fk-start-p row ell pos limit pins prior) (ts-nc-live-window-p 9 pins prior) (natp n) (<= n 9)) (ts-fo-clocks-p n pins prior))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (union-theories '((:induction ts-fo-count) ts-fo-clocks-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fo-first-nine (i (1- n))))
      :in-theory (e/d (ts-fo-clocks-p natp zp) (ts-fk-start-p ts-nc-live-window-p nth ts-factor-clock-p ts-qn-bits-p ts-fk-pc ts-fk-age ts-mp-env-at))
      :do-not '(preprocess) :do-not-induct t))))
(defun ts-fo-entry-p (row ell pos limit pins ram tape prior)
 (and (ts-fk-start-p row ell pos limit pins prior) (ts-fy-entry-p row ram tape prior)
      (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior)))))
(defthmd ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
     (ts-fo-row-data-p row ell pos limit pins ram tape prior))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 192) (i 9))
     (:instance ts-fo-first-nine-clocks (n 9)) (:instance ts-fo-no-sum-writes (n 9)))
   :in-theory (union-theories '(ts-fo-entry-p ts-fo-row-data-p ts-fo-same-sum-operand (:e natp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fo-all-row-clocks
 (implies (and (ts-fo-row-data-p row ell pos limit pins ram tape prior) (natp n) (<= n 192)) (ts-fo-clocks-p n pins prior))
 :hints (("Goal" :induct (ts-fo-count n) :in-theory (union-theories '((:induction ts-fo-count) ts-fo-clocks-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule (i (1- n))) ts-fo-offset-arithmetic)
      :in-theory (union-theories '(ts-fo-clocks-p zp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fo-an-uncancelled-row-from-entry-reaches-its-successor-and-retains-the-lookup-latch
 (implies (and (ts-fo-entry-p row ell pos limit pins ram tape prior) (ts-nc-live-window-p 192 pins prior))
    (and (ts-fk-aligned-p 192 row ell pos limit (ts-mp-env-at 192 pins prior))
        (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 192 pins prior))
               (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 0 pins prior)))))
 :hints (("Goal" :use (ts-fo-row-entry-and-live-clocks-supply-both-lookup-and-divider-contacts
      (:instance ts-fo-the-original-gate-and-up-determine-both-arithmetic-inputs-and-the-entire-row-schedule (i 0))
      (:instance ts-fo-all-row-clocks (n 192)) (:instance ts-fo-no-sum-writes (n 192)))
   :in-theory (union-theories '(ts-fo-entry-p (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
