; Retain the fitted tape and its length during active clocks before sample commit.
(in-package "SV")
(include-book "fitted-trained-accepted-commit-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kpage-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(defun ts-tape-active-or-reporting-guard ()
 (svex-call 'bitor (list
    (m5d-vg-test '=== (ts-control-core-busy-form) 1)
    (m5d-vg-all (list (ts-head-clock-sized 4 (ts-control-phase-form))
        (m5d-vg-test '< 0 (ts-control-phase-form)))))))
(defun ts-tape-active-gate ()
 (m5d-vg-all (list (ts-tape-active-or-reporting-guard)
    (m5d-vg-test '=== (ts-control-cancel-form) 0)
    (m5d-vg-test '=== (ts-cdf-commit-form) 0))))
(defun ts-tape-check-active-no-write ()
 (ts-qd-selected (ts-tape-active-gate) (ts-lpos-tape-write-contact)))
(defun ts-tape-readonly-zero () 0)
(ts-factor-compare (ts-tape-check-active-no-write) (ts-tape-readonly-zero)
                  ts-tape-an-active-edge-before-commit-never-writes-the-original-tape)
(defun ts-tape-check-active-length (next)
 (ts-qd-selected (m5d-vg-all (list (ts-tape-active-gate)
                     (ts-head-clock-sized 8 (ts-launch-word 8 "length" nil))))
       (ts-launch-word 8 "length" next)))
(ts-factor-compare (ts-tape-check-active-length t) (ts-tape-check-active-length nil)
                  ts-tape-an-active-edge-before-commit-keeps-the-original-length)

(defun ts-tape-noncrossing-guard ()
 (m5d-vg-all (list (ts-head-clock-sized 4 (ts-control-phase-form))
     (m5d-vg-test '=== (m5d-vg-test '=== (ts-control-phase-form) 9) 0))))
(defun ts-tape-noncrossing-commit ()
 (ts-qd-selected (ts-tape-noncrossing-guard) (ts-cdf-commit-form)))
(ts-factor-compare (ts-tape-noncrossing-commit) (ts-tape-readonly-zero)
                  ts-tape-the-commit-strobe-is-low-outside-crossing-phase)
(local (defthmd ts-tape-eval-phase-is-positive
 (implies (integerp (svex-eval a env))
   (equal (svex-eval (m5d-vg-test '< 0 a) env) (if (< 0 (svex-eval a env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
     4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system)))
    :do-not-induct t))))

(defund ts-tape-defined-active-before-commit-p (env)
 (let ((phase (svex-eval (ts-control-phase-form) env)))
  (and (unsigned-byte-p 4 phase)
       (or (equal (svex-eval (ts-control-core-busy-form) env) 1) (< 0 phase))
       (equal (svex-eval (ts-control-cancel-form) env) 0)
       (equal (svex-eval (ts-cdf-commit-form) env) 0))))

(local (defthmd ts-tape-active-inputs-pass-the-gate
 (implies (ts-tape-defined-active-before-commit-p env) (equal (svex-eval (ts-tape-active-gate) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-tape-defined-active-before-commit-p ts-tape-active-gate ts-tape-active-or-reporting-guard
    ts-kpage-eval-bitand ts-kpage-eval-bitor ts-kpage-known-equality ts-tape-eval-phase-is-positive
    ts-product-clock-defined-size-makes-the-test-true ts-row-eval-of-integer m5d-vg-all
    unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e integerp) (:e equal)
    endp car-cons cdr-cons (:e endp) (:e car) (:e cdr) (:e 4vec-bitand) (:e 4vec-bitor) (:e consp))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-live-busy-clock-before-commit-suppresses-tape-stores
 (implies (ts-tape-defined-active-before-commit-p env)
     (equal (svex-eval (ts-lpos-tape-write-contact) env) 0))
 :hints (("Goal" :use (ts-tape-an-active-edge-before-commit-never-writes-the-original-tape ts-tape-active-inputs-pass-the-gate)
    :in-theory (union-theories '(ts-tape-check-active-no-write ts-tape-readonly-zero ts-kpage-select-true
        ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tape-live-busy-clock-before-commit-retains-the-fitted-tape-length
 (let* ((env (ts-row-edge-env rst rx prior)) (length (svex-eval (ts-launch-word 8 "length" nil) env))
        (out (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx) (ts-tape-defined-active-before-commit-p env) (unsigned-byte-p 8 length))
       (equal (svex-eval (ts-launch-word 8 "length" nil) (ts-row-edge-env next-rst next-rx out)) length)))
 :hints (("Goal" :use (
    (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "length")))
    (:instance ts-tape-an-active-edge-before-commit-keeps-the-original-length (env (ts-row-edge-env rst rx prior)))
    (:instance ts-tape-active-inputs-pass-the-gate (env (ts-row-edge-env rst rx prior))))
  :in-theory (union-theories '(ts-launch-word ts-parser-register-fields ts-tape-check-active-length
    ts-kpage-eval-bitand ts-product-clock-defined-size-makes-the-test-true ts-kpage-select-true
    ts-row-eval-of-integer member-equal m5d-vg-all endp car-cons cdr-cons
    (:e natp) (:e consp) (:e car) (:e cdr) (:e endp) (:e integerp) (:e 4vec-bitand) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tape-fitted-commit-is-low-on-defined-noncrossing-phases
 (let ((phase (svex-eval (ts-control-phase-form) env)))
  (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9)))
   (equal (svex-eval (ts-cdf-commit-form) env) 0)))
 :hints (("Goal" :use (ts-tape-the-commit-strobe-is-low-outside-crossing-phase)
  :in-theory (union-theories '(ts-tape-noncrossing-commit ts-tape-noncrossing-guard ts-tape-readonly-zero
     ts-kpage-eval-bitand ts-kpage-known-equality ts-kpage-select-true ts-product-clock-defined-size-makes-the-test-true
     ts-row-eval-of-integer m5d-vg-all endp car-cons cdr-cons (:e endp) (:e car) (:e cdr)
     (:e integerp) (:e 4vec-bitand) (:e natp) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(defun ts-tape-active-window-p (n pins prior)
 (if (zp n) t
   (let ((i (1- n)))
    (and (ts-qn-bits-p (nth i pins))
         (ts-tape-defined-active-before-commit-p (ts-mp-env-at i pins prior))
         (ts-tape-active-window-p i pins prior)))))

(local (defthmd ts-tape-an-active-indexed-clock-preserves-the-snapshot-and-length
 (let* ((i (1- n))
        (state (ts-mp-state-at i pins prior)) (end (ts-mp-state-at n pins prior))
        (field (ts-launch-word 8 "length" nil)))
  (implies (and (posp n) (ts-tape-active-window-p n pins prior)
      (unsigned-byte-p 8 (len tape))
      (equal (svex-eval field (ts-mp-env-at i pins prior)) (len tape))
      (ts-lpos-tape-snapshot-p 0 (1- (len tape)) state tape))
    (and (equal (svex-eval field (ts-mp-env-at n pins prior)) (len tape))
         (ts-lpos-tape-snapshot-p 0 (1- (len tape)) end tape))))
 :hints (("Goal" :expand ((ts-tape-active-window-p n pins prior) (ts-mp-state-at n pins prior))
  :use (
    (:instance ts-tape-live-busy-clock-before-commit-suppresses-tape-stores (env (ts-mp-env-at (1- n) pins prior)))
    (:instance ts-tape-no-fitted-write-retains-the-snapshot (pin (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
    (:instance ts-tape-live-busy-clock-before-commit-retains-the-fitted-tape-length
      (rst (car (nth (1- n) pins))) (rx (cadr (nth (1- n) pins)))
      (next-rst (car (nth n pins))) (next-rx (cadr (nth n pins))) (prior (ts-mp-state-at (1- n) pins prior))))
  :in-theory (union-theories '(ts-qn-bits-p ts-qn-env ts-mp-env-at ts-row-state-after
       car-cons cdr-cons posp zp (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-tape-active-count (n) (if (zp n) 0 (1+ (ts-tape-active-count (1- n))))))

(defthmd ts-tape-active-clocks-retain-both-the-original-tape-and-its-length
 (let ((field (ts-launch-word 8 "length" nil)))
  (implies (and (natp n) (ts-tape-active-window-p n pins prior)
      (unsigned-byte-p 8 (len tape))
      (equal (svex-eval field (ts-mp-env-at 0 pins prior)) (len tape))
      (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape))
   (and (equal (svex-eval field (ts-mp-env-at n pins prior)) (len tape))
        (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-mp-state-at n pins prior) tape))))
 :hints (("Goal" :induct (ts-tape-active-count n)
   :in-theory (union-theories '((:induction ts-tape-active-count) (:e zp) natp zp) (theory 'minimal-theory))
   :do-not '(preprocess))
  ("Subgoal *1/1" :expand ((ts-mp-state-at n pins prior))
   :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((ts-tape-active-window-p n pins prior))
   :use (ts-tape-an-active-indexed-clock-preserves-the-snapshot-and-length)
   :in-theory (union-theories '(natp zp posp (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes
 (let ((phase (svex-eval (ts-control-phase-form) env)))
   (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9))
      (or (equal (svex-eval (ts-control-core-busy-form) env) 1) (< 0 phase))
      (equal (svex-eval (ts-control-cancel-form) env) 0))
      (ts-tape-defined-active-before-commit-p env)))
 :hints (("Goal" :use (ts-tape-fitted-commit-is-low-on-defined-noncrossing-phases)
  :in-theory (union-theories '(ts-tape-defined-active-before-commit-p) (theory 'minimal-theory))
  :do-not-induct t)))

(fgl::def-fgl-thm ts-tape-cdf-address-is-the-last-crossing-only-at-1023
 (let ((n (loghead 10 n)))
   (and (unsigned-byte-p 4 (ts-cdf-clock-phase-at n))
        (< 0 (ts-cdf-clock-phase-at n))
        (unsigned-byte-p 9 (ts-cdf-clock-row-at n))
        (equal (and (equal (ts-cdf-clock-phase-at n) 9) (equal (ts-cdf-clock-row-at n) 511))
               (equal n 1023))))
 :rule-classes nil)

(local (defthmd ts-tape-each-cdf-edge-before-the-last-keeps-the-tape
 (let ((env (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (< n 1023) (< n (len pins))
       (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (and (ts-qn-bits-p (nth n pins)) (ts-tape-defined-active-before-commit-p env))))
 :hints (("Goal" :use (
    ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target ts-mass-scan-indexed-edge-has-live-pins
    ts-tape-cdf-address-is-the-last-crossing-only-at-1023
    (:instance ts-cdf-commit-is-one-exactly-on-row-511 (env (ts-head-arithmetic-slot-env n pins prior)))
    (:instance ts-tape-defined-live-busy-or-reporting-noncrossing-suppresses-writes (env (ts-head-arithmetic-slot-env n pins prior))))
  :cases ((equal (ts-cdf-clock-phase-at n) 9))
  :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-qn-bits-p ts-control-live-phase-p
    ts-tape-defined-active-before-commit-p acl2::loghead-identity unsigned-byte-p integer-range-p natp
    (:e expt) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-slot-environment-is-the-original-clock
 (equal (ts-head-arithmetic-slot-env i pins prior) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at ts-head-arithmetic-slot-env ts-qn-env
     ts-last-indexed-slot-state-is-the-original-clock-state) (theory 'minimal-theory))))))

(defthmd ts-tape-the-cdf-keeps-the-tape-until-the-final-crossing
 (implies (and (natp n) (<= n 1023) (<= n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
   (ts-tape-active-window-p n pins prior))
 :hints (("Goal" :induct (ts-tape-active-count n) :in-theory
   (union-theories '((:induction ts-tape-active-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-tape-each-cdf-edge-before-the-last-keeps-the-tape (n (1- n))))
   :expand ((ts-tape-active-window-p n pins prior))
   :in-theory (union-theories '(natp zp posp ts-tape-slot-environment-is-the-original-clock)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-tape-active-window-p natp zp) (theory 'minimal-theory)))))
