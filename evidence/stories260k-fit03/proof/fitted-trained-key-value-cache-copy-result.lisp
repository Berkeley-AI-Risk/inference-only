; Follow each eight-clock fit03 cache copy from its original physical source word to all probed cache bits.
(in-package "SV")
(include-book "fitted-trained-key-value-cache-address-and-data-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-kcopy-bank (pc) (if (equal pc 38) :k :v))
(defun ts-kcopy-input (pc age)
 (if (equal age 2) (ts-fr-output (ts-kcopy-bank pc)) (ts-ps-lane nil)))
(defun ts-kcopy-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized 40 (ts-kcopy-input pc age)))))
(defun ts-kcopy-port (pc age actual)
 (ts-qd-selected (ts-kcopy-guard pc age)
  (if actual (if (equal age 7) (ts-kport-word) (ts-ps-lane t)) (ts-kcopy-input pc age))))
(ts-factor-compare (ts-kcopy-port 38 2 t) (ts-kcopy-port 38 2 nil) ts-kcopy-at-38-2)
(ts-factor-compare (ts-kcopy-port 38 3 t) (ts-kcopy-port 38 3 nil) ts-kcopy-at-38-3)
(ts-factor-compare (ts-kcopy-port 38 4 t) (ts-kcopy-port 38 4 nil) ts-kcopy-at-38-4)
(ts-factor-compare (ts-kcopy-port 38 5 t) (ts-kcopy-port 38 5 nil) ts-kcopy-at-38-5)
(ts-factor-compare (ts-kcopy-port 38 6 t) (ts-kcopy-port 38 6 nil) ts-kcopy-at-38-6)
(ts-factor-compare (ts-kcopy-port 38 7 t) (ts-kcopy-port 38 7 nil) ts-kcopy-at-38-7)
(ts-factor-compare (ts-kcopy-port 39 2 t) (ts-kcopy-port 39 2 nil) ts-kcopy-at-39-2)
(ts-factor-compare (ts-kcopy-port 39 3 t) (ts-kcopy-port 39 3 nil) ts-kcopy-at-39-3)
(ts-factor-compare (ts-kcopy-port 39 4 t) (ts-kcopy-port 39 4 nil) ts-kcopy-at-39-4)
(ts-factor-compare (ts-kcopy-port 39 5 t) (ts-kcopy-port 39 5 nil) ts-kcopy-at-39-5)
(ts-factor-compare (ts-kcopy-port 39 6 t) (ts-kcopy-port 39 6 nil) ts-kcopy-at-39-6)
(ts-factor-compare (ts-kcopy-port 39 7 t) (ts-kcopy-port 39 7 nil) ts-kcopy-at-39-7)

(local (defthmd ts-kcopy-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kcopy-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-kcopy-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-kcopy-known-equality m5d-vg-all ts-kcopy-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kcopy-certified-ports
 (implies (and (member-equal pc '(38 39)) (member-equal age '(2 3 4 5 6 7)))
   (equal (svex-eval (ts-kcopy-port pc age t) env) (svex-eval (ts-kcopy-port pc age nil) env)))
 :hints (("Goal" :use (ts-kcopy-at-38-2 ts-kcopy-at-38-3 ts-kcopy-at-38-4 ts-kcopy-at-38-5 ts-kcopy-at-38-6 ts-kcopy-at-38-7 ts-kcopy-at-39-2 ts-kcopy-at-39-3 ts-kcopy-at-39-4 ts-kcopy-at-39-5 ts-kcopy-at-39-6 ts-kcopy-at-39-7)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kcopy-guard-on
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env) (unsigned-byte-p 40 (svex-eval (ts-kcopy-input pc age) env)))
   (equal (svex-eval (ts-kcopy-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-kcopy-guard ts-kcopy-cursor-value ts-product-clock-defined-size-makes-the-test-true
   m5d-vg-all ts-kcopy-eval-bitand ts-row-eval-of-integer endp car-cons cdr-cons (:e natp) (:e integerp)
   (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kcopy-numeric
 (implies (and (member-equal pc '(38 39)) (member-equal age '(2 3 4 5 6 7))) (and (natp pc) (natp age)))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd ts-kcopy-transfer
 (implies (and (member-equal pc '(38 39)) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env)
          (unsigned-byte-p 40 (svex-eval (ts-kcopy-input pc age) env)))
   (equal (svex-eval (if (equal age 7) (ts-kport-word) (ts-ps-lane t)) env) (svex-eval (ts-kcopy-input pc age) env)))
 :hints (("Goal" :use (ts-kcopy-certified-ports ts-kcopy-guard-on ts-kcopy-numeric
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-kcopy-guard pc age)) (rhs (if (equal age 7) (ts-kport-word) (ts-ps-lane t))))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-kcopy-guard pc age)) (rhs (ts-kcopy-input pc age))))
   :in-theory (union-theories '(ts-kcopy-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-kcopy-clock (pc i row ell pos pins prior)
 (let ((env (ts-mp-env-at i pins prior)))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i env) (ts-kport-clock-p env)
       (equal (svex-eval (ts-gain-row) env) row) (equal (svex-eval (ts-launch-observe :layer) env) ell)
       (equal (svex-eval (ts-launch-observe :position) env) pos))))
(defun ts-kcopy-window (n pc row ell pos pins prior)
 (if (zp n) t (and (ts-kcopy-clock pc (1- n) row ell pos pins prior)
                   (ts-kcopy-window (1- n) pc row ell pos pins prior))))
(local (defthmd ts-kcopy-window-at
 (implies (and (natp i) (natp n) (< i n) (ts-kcopy-window n pc row ell pos pins prior))
   (ts-kcopy-clock pc i row ell pos pins prior))
 :hints (("Goal" :induct (ts-kcopy-window n pc row ell pos pins prior)
   :in-theory (e/d (ts-kcopy-window natp zp) (ts-kcopy-clock)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kcopy-read-clock
 (implies (and (member-equal pc '(38 39)) (ts-kcopy-clock pc i row ell pos pins prior))
   (ts-fr-clock-p pc (ts-kcopy-bank pc) i row (ts-mp-env-at i pins prior)))
 :hints (("Goal" :cases ((equal pc 38))
   :in-theory (union-theories '(ts-kcopy-clock ts-fr-clock-p ts-kport-clock-p ts-kcopy-bank member-equal car-cons cdr-cons
   (:e ts-fr-width) (:e ts-fr-readers) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kcopy-original-at-issue
 (implies (and (member-equal pc '(38 39)) (ts-kcopy-window 8 pc row ell pos pins prior))
  (equal (svex-eval (ts-fr-output (ts-kcopy-bank pc)) (ts-mp-env-at 2 pins prior))
         (ts-fr-word (ts-kcopy-bank pc) row prior)))
 :hints (("Goal" :use ((:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row
    (bank (ts-kcopy-bank pc)) (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins)))
    (:instance ts-kcopy-window-at (n 8) (i 0)) (:instance ts-kcopy-window-at (n 8) (i 1))
    (:instance ts-kcopy-read-clock (i 0)) (:instance ts-kcopy-read-clock (i 1)))
    :in-theory (union-theories '(ts-factor-rising-env ts-kcopy-clock ts-mp-state-at ts-mp-env-at (:e zp) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kcopy-next-arithmetic
 (implies (natp i) (and (posp (+ 1 i)) (integerp (+ 1 i)) (equal (+ -1 (+ 1 i)) i)))))
(local (defthmd ts-kcopy-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior)
   (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(zp natp ts-kcopy-next-arithmetic) (theory 'minimal-theory))))))
(local (defthmd ts-kcopy-simple-follows-the-clock
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
   (equal (svex-eval (ts-ps-lane nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ps-lane t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 40) (path '("core" . "simple_value"))
   (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-kcopy-next-state ts-ps-lane ts-mp-env-at ts-factor-rising-env (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kcopy-keeps-the-source-value-through-next-clock
 (let* ((env (ts-mp-env-at i pins prior)) (word (svex-eval (ts-kcopy-input pc i) env)))
 (implies (and (member-equal pc '(38 39)) (member-equal i '(2 3 4 5 6)) (ts-kcopy-window 8 pc row ell pos pins prior) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-ps-lane nil) (ts-mp-env-at (1+ i) pins prior)) word)))
 :hints (("Goal" :use (ts-kcopy-simple-follows-the-clock (:instance ts-kcopy-transfer (env (ts-mp-env-at i pins prior)) (age i))
      (:instance ts-kcopy-window-at (n 8)))
    :in-theory (union-theories '(ts-kcopy-clock member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e <) (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kcopy-the-physical-write-data-is-the-original-physical-key-or-value-row
 (let ((word (ts-fr-word (ts-kcopy-bank pc) row prior)))
  (implies (and (member-equal pc '(38 39)) (ts-kcopy-window 8 pc row ell pos pins prior) (unsigned-byte-p 40 word))
    (equal (svex-eval (ts-kport-word) (ts-mp-env-at 7 pins prior)) word)))
 :hints (("Goal" :use (ts-kcopy-original-at-issue
  (:instance ts-kcopy-keeps-the-source-value-through-next-clock (i 2))
  (:instance ts-kcopy-keeps-the-source-value-through-next-clock (i 3))
  (:instance ts-kcopy-keeps-the-source-value-through-next-clock (i 4))
  (:instance ts-kcopy-keeps-the-source-value-through-next-clock (i 5))
  (:instance ts-kcopy-keeps-the-source-value-through-next-clock (i 6))
  (:instance ts-kcopy-transfer (age 7) (env (ts-mp-env-at 7 pins prior)))
  (:instance ts-kcopy-window-at (n 8) (i 7)))
  :in-theory (union-theories '(ts-kcopy-clock ts-kcopy-input (:e member-equal) (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kcopy-earlier-clocks-hold-every-cache-cell
 (implies (and (natp i) (< i 7) (ts-kcopy-window 8 pc row ell pos pins prior)
               (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
  (equal (ts-kcell-bit v b p probe (ts-mp-state-at (1+ i) pins prior))
         (ts-kcell-bit v b p probe (ts-mp-state-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-kport-a-fitted-clock-writes-only-the-scheduled-cache-bit
    (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))) (:instance ts-kcopy-window-at (n 8)))
   :in-theory (union-theories '(ts-kcopy-next-state ts-mp-env-at ts-kcopy-clock ts-factor-clock-p ts-kport-write-p ts-kport-retire-p
      natp (:e <) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kcopy-prior-to-retirement
 (implies (and (ts-kcopy-window 8 pc row ell pos pins prior) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
  (equal (ts-kcell-bit v b p probe (ts-mp-state-at 7 pins prior)) (ts-kcell-bit v b p probe prior)))
 :hints (("Goal" :use ((:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 0))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 1))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 2))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 3))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 4))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 5))
    (:instance ts-kcopy-earlier-clocks-hold-every-cache-cell (i 6)))
    :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '((:e zp) (:e <) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kcopy-the-eight-clock-copy-updates-only-its-own-cache-word-from-the-original-source-row
 (let ((word (ts-fr-word (ts-kcopy-bank pc) row prior)))
 (implies (and (member-equal pc '(38 39)) (ts-kcopy-window 8 pc row ell pos pins prior)
       (unsigned-byte-p 40 word) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
    (equal (ts-kcell-bit v b p probe (ts-mp-state-at 8 pins prior))
       (if (and (equal pc (if v 39 38)) (equal b (if (< ell 4) 0 1)) (equal probe (ts-kport-index ell pos row)))
             (4vec-part-select p 1 word) (ts-kcell-bit v b p probe prior)))))
 :hints (("Goal" :use (ts-kcopy-prior-to-retirement ts-kcopy-the-physical-write-data-is-the-original-physical-key-or-value-row
      (:instance ts-kport-a-fitted-clock-writes-only-the-scheduled-cache-bit (pin (nth 7 pins)) (prior (ts-mp-state-at 7 pins prior)))
      (:instance ts-kcopy-window-at (n 8) (i 7)) (:instance ts-kcopy-next-state (i 7)))
   :in-theory (union-theories '(ts-kcopy-clock ts-factor-clock-p ts-kport-retire-p ts-kport-write-p ts-mp-env-at
       (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
