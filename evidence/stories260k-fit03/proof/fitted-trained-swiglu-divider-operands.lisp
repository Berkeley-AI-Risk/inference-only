; Derive both physical divider operands from the original addressed gate and up words over the complete fitted issue sequence.
(in-package "SV")
(include-book "fitted-trained-swiglu-operand-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))
; First 58 edges of one SwiGLU row, through the divider's two fetch clocks.
(defun ts-fs-pc (i) (+ 75 (floor (nfix i) 8)))
(defun ts-fs-age (i) (mod (nfix i) 8))
(defun ts-fs-pin-p (i row pins prior)
 (let ((env (ts-mp-env-at i pins prior)))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fs-pc i) (ts-fs-age i) env)
    (implies (member-equal i '(0 1 16 17 24 25)) (equal (svex-eval (ts-gain-row) env) row))
    (implies (equal i 9) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) env))))))
(defun ts-fs-prefix-p (n row pins prior)
 (if (zp n) t (and (ts-fs-pin-p (1- n) row pins prior) (ts-fs-prefix-p (1- n) row pins prior))))
(local (defun ts-fs-count (n) (if (zp n) 0 (1+ (ts-fs-count (1- n))))))
(local (defthmd ts-fs-prefix-member
 (implies (and (natp i) (natp n) (< i n) (ts-fs-prefix-p n row pins prior)) (ts-fs-pin-p i row pins prior))
 :hints (("Goal" :induct (ts-fs-count n) :in-theory (e/d (ts-fs-count ts-fs-prefix-p) (ts-fs-pin-p)))
         ("Subgoal *1/2" :cases ((equal i (1- n)))))))
(defun ts-fs-run-p (row pins prior)
 (and (unsigned-byte-p 8 row) (< row 172) (ts-fs-prefix-p 58 row pins prior)))
(defthmd ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset
 (implies (and (ts-fs-run-p row pins prior) (natp i) (< i 58))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-fs-pc i) (ts-fs-age i) (ts-mp-env-at i pins prior))
    (implies (member-equal i '(0 1 16 17 24 25)) (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row))
    (implies (equal i 9) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-mp-env-at i pins prior))))))
 :hints (("Goal" :use ((:instance ts-fs-prefix-member (n 58)))
   :in-theory (union-theories '(ts-fs-run-p ts-fs-pin-p (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fs-earlier-pcs-do-not-write-the-input-arrays
 (implies (and (natp i) (< i 26) (booleanp gatep))
    (and (unsigned-byte-p 8 (ts-fs-pc i)) (not (member-equal (ts-fs-pc i) (ts-gw-writers gatep)))))
 :hints (("Goal" :cases ((equal i 0) (equal i 1) (equal i 2) (equal i 3) (equal i 4) (equal i 5) (equal i 6) (equal i 7) (equal i 8) (equal i 9) (equal i 10) (equal i 11) (equal i 12) (equal i 13) (equal i 14) (equal i 15) (equal i 16) (equal i 17) (equal i 18) (equal i 19) (equal i 20) (equal i 21) (equal i 22) (equal i 23) (equal i 24) (equal i 25)) :in-theory (enable ts-fs-pc ts-gw-writers member-equal unsigned-byte-p integer-range-p)))))
(local (defthmd ts-fs-early-row-clocks-preserve-the-original-gate-and-up-arrays
 (implies (and (ts-fs-run-p row pins prior) (booleanp gatep) (natp n) (<= n 26))
    (ts-ft-ram-span-p n gatep pins prior))
 :hints (("Goal" :induct (ts-fs-count n) :in-theory (e/d (ts-fs-count ts-ft-ram-span-p) (ts-fs-run-p ts-qn-bits-p ts-mp-env-at nth ts-gw-writers ts-launch-observe svex-eval)))
   ("Subgoal *1/2" :use ((:instance ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (i (1- n)))
                 (:instance ts-fs-earlier-pcs-do-not-write-the-input-arrays (i (1- n))))
     :in-theory (e/d (ts-ft-ram-span-p ts-factor-clock-p) (ts-fs-run-p ts-fs-pc ts-fs-age ts-qn-bits-p ts-mp-env-at nth ts-gw-writers ts-launch-observe svex-eval))))))
(local (defthmd ts-fs-next-edge
 (implies (natp k) (equal (ts-factor-rising-env (nth k pins) (nth (1+ k) pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (ts-factor-rising-env ts-mp-env-at) (ts-qn-env ts-mp-state-at ts-row-state-after nth))))))


(local (defthmd ts-fs-row-fits-the-physical-address
 (implies (ts-fs-run-p row pins prior) (unsigned-byte-p 9 row))
 :hints (("Goal" :in-theory (e/d (ts-fs-run-p unsigned-byte-p integer-range-p) (ts-fs-prefix-p))))))
(local (defthmd ts-fs-gate-and-up-read-from-the-starting-row
 (implies (and (ts-fs-run-p row pins prior) (or (and (equal bank :gate) (member-equal k '(0 16 24))) (and (equal bank :up) (equal k 24))))
   (equal (svex-eval (ts-fr-output bank) (ts-mp-env-at (+ 2 k) pins prior)) (ts-gw-word (equal bank :gate) row prior)))
 :hints (("Goal" :use ((:instance ts-ft-a-later-swiglu-read-sees-the-cell-from-the-beginning-of-the-row (pc (ts-fs-pc k)))
    (:instance ts-fs-early-row-clocks-preserve-the-original-gate-and-up-arrays (n k) (gatep (equal bank :gate)))
    ts-fs-row-fits-the-physical-address (:instance ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (i k))
    (:instance ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (i (1+ k))))
   :in-theory (union-theories '(ts-fr-read-p ts-fr-clock-p ts-fs-next-edge ts-mp-env-at ts-fs-run-p member-equal car-cons cdr-cons
    (:e ts-fs-pc) (:e ts-fs-age) (:e ts-fr-readers) (:e ts-fr-width) (:e member-equal) (:e car) (:e cdr) (:e consp)
    (:e natp) (:e integerp) (:e bitp) (:e booleanp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-fs-issue-time (pc) (+ (* 8 (- pc 75)) (if (equal pc 76) 1 2)))
(defun ts-fs-store-end (pc) (* 8 (- pc 74)))
(defun ts-fs-dest (pc) (case pc (76 :e) ((78 79) :b) (otherwise :a)))
(defun ts-fs-typed-p (pc env) (case pc ((75 77 80) (ts-fv-inputs-p pc env)) (76 (unsigned-byte-p 64 (svex-eval (ts-fe-operand) env))) (otherwise (ts-fm-inputs-p pc env))))
(defun ts-fs-issued-value (pc env) (case pc ((75 77 80) (ts-fv-value pc env)) (76 (nth (s14-exp-index-of (svex-eval (ts-fe-operand) env)) (exp-words))) (otherwise (ts-fm-product pc env))))
(local (defthmd ts-fs-original-register-names
 (and (equal (ts-ft-reg :a nil t) (ts-norm-a "a_q" t)) (equal (ts-ft-reg :b nil t) (ts-norm-a "b_q" t))
      (equal (ts-ft-reg :e nil t) (ts-fa-exp32 t))
      (equal (ts-ft-reg :a t nil) (ts-fe-operand)) (equal (ts-ft-reg :b t nil) (ts-norm-a "b_operand" nil))
      (equal (ts-ft-reg :e t nil) (ts-fv-e nil)))
 :hints (("Goal" :in-theory (enable ts-ft-reg ts-ft-width ts-fv-e ts-fa-exp32 ts-fe-operand ts-norm-a)))))


(defun ts-fs-clock-hints (n start)
 (declare (xargs :mode :program))
 (if (zp n) nil (cons (list :instance 'ts-fs-the-prefix-supplies-the-live-clock-and-pin-at-every-offset (list 'i start))
                      (ts-fs-clock-hints (1- n) (1+ start)))))
(defun ts-fs-slot-expansions (j aligned pc shifted prefix)
 (declare (xargs :mode :program))
 (cons (list aligned j pc shifted prefix) (if (zp j) nil (ts-fs-slot-expansions (1- j) aligned pc shifted prefix))))
(defmacro ts-fs-connect-slot (pc aligned theorem name)
 (let* ((start (ts-fs-issue-time pc)) (end (ts-fs-store-end pc)) (last (- (1- end) start)) (slot (ts-fs-dest pc))
        (shifted `(nthcdr ,start pins)) (prefix `(ts-mp-state-at ,start pins prior)))
   `(local (defthmd ,name
      (implies (and (ts-fs-run-p row pins prior) (ts-fs-typed-p ,pc (ts-mp-env-at ,start pins prior)))
          (equal (ts-ft-variable ,slot nil ,end pins prior) (ts-fs-issued-value ,pc (ts-mp-env-at ,start pins prior))))
      :hints (("Goal"
       :use ((:instance ,theorem (pc ,pc) (pins ,shifted) (prior ,prefix))
         (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (i ,(1- end)) (slot ,slot) (operand nil))
         ,@(ts-fs-clock-hints (- end start) start))
       :expand (,@(ts-fs-slot-expansions last aligned pc shifted prefix))
       :in-theory (union-theories '(ts-ft-variable ts-fs-original-register-names ts-fs-issued-value ts-fs-typed-p
            ts-ft-shifting-the-input-to-any-clock-preserves-its-observations acl2::nth-of-nthcdr
            ts-fa-word ts-fe-request-p (:e ts-fs-pc) (:e ts-fs-age) (:e zp) (:e natp) (:e nfix) (:e integerp) (:e booleanp)
            (:e binary-+) (:e <) (:e equal) (:e member-equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))))
(ts-fs-connect-slot 75 ts-fv-aligned-p ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value ts-fs-75-full-slot)
(ts-fs-connect-slot 76 ts-fa-aligned-p ts-fa-attention-and-swiglu-retire-the-exponential-of-the-original-signed-operand ts-fs-76-full-slot)
(ts-fs-connect-slot 77 ts-fv-aligned-p ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value ts-fs-77-full-slot)
(ts-fs-connect-slot 78 ts-fm-aligned-p ts-fm-the-three-swiglu-products-retire-to-their-designated-scalar ts-fs-78-full-slot)
(ts-fs-connect-slot 79 ts-fm-aligned-p ts-fm-the-three-swiglu-products-retire-to-their-designated-scalar ts-fs-79-full-slot)
(ts-fs-connect-slot 80 ts-fv-aligned-p ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value ts-fs-80-full-slot)
(ts-fs-connect-slot 81 ts-fm-aligned-p ts-fm-the-three-swiglu-products-retire-to-their-designated-scalar ts-fs-81-full-slot)

(defun ts-fs-frame-expansions (n k slot)
 (declare (xargs :mode :program))
 (cons (list 'ts-ft-framed-span-p n k slot 'pins 'prior) (if (zp n) nil (ts-fs-frame-expansions (1- n) k slot))))
(defmacro ts-fs-connect-fetch (slot source pc wait name)
 (let* ((k (* 8 (- pc 75))) (n (- k source)) (issue (+ k wait)))
   `(local (defthmd ,name
      (implies (and (ts-fs-run-p row pins prior) (unsigned-byte-p ,(ts-ft-width slot) (ts-ft-variable ,slot nil ,source pins prior)))
          (equal (ts-ft-variable ,slot t ,issue pins prior) (ts-ft-variable ,slot nil ,source pins prior)))
      :hints (("Goal" :use ((:instance ts-ft-a-finite-span-of-nonwriters-preserves-the-scalar (n ,n) (k ,source) (slot ,slot))
          (:instance ts-ft-fetch-and-hold-bring-the-original-scalar-to-arithmetic-issue (slot ,slot) (pc ,pc) (i ,k))
          ,@(ts-fs-clock-hints (+ n 2) source))
       :expand (,@(ts-fs-frame-expansions n source slot))
       :in-theory (union-theories '(ts-ft-framed-p ts-factor-clock-p
          (:e ts-ft-width) (:e ts-ft-readers) (:e ts-ft-nonwriters) (:e ts-fs-pc) (:e ts-fs-age)
          (:e zp) (:e natp) (:e nfix) (:e integerp) (:e binary-+) (:e <) (:e equal) (:e member-equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))))
(ts-fs-connect-fetch :a 8 76 1 ts-fs-absolute-value-enters-the-rom)
(ts-fs-connect-fetch :e 16 77 2 ts-fs-exponential-enters-the-sign-selection)
(ts-fs-connect-fetch :a 24 79 2 ts-fs-selected-factor-enters-the-second-product)
(ts-fs-connect-fetch :b 32 79 2 ts-fs-first-product-enters-the-second-product)
(ts-fs-connect-fetch :e 16 80 2 ts-fs-exponential-survives-to-the-denominator-add)
(ts-fs-connect-fetch :a 48 81 2 ts-fs-denominator-base-enters-the-last-product)
(ts-fs-connect-fetch :a 56 82 2 ts-fs-last-product-enters-the-divider-as-denominator)
(ts-fs-connect-fetch :b 40 82 2 ts-fs-numerator-survives-to-the-divider)

(defun ts-fs-lut (a) (nth (s14-exp-index-of a) (exp-words)))
(defun ts-fs-multiply (pc x y)
 (loghead 64 (* (logext 47 (if (equal pc 78) (logext 40 x) x)) (logext 33 (if (equal pc 78) (logext 40 y) y)))))
(defun ts-fs-stage (pc g u)
 (let* ((a (loghead 64 (ts-fv-model 75 g 0))) (e (ts-fs-lut a))
        (selected (loghead 64 (ts-fv-model 77 g e))) (pair (ts-fs-multiply 78 g u))
        (base (loghead 64 (ts-fv-model 80 0 e))))
   (case pc (75 a) (76 e) (77 selected) (78 pair) (79 (ts-fs-multiply 79 pair selected))
            (80 base) (otherwise (ts-fs-multiply 81 base 256)))))
(local (defthmd ts-fs-exponential-fits-its-register
 (implies (unsigned-byte-p 64 a) (and (unsigned-byte-p 31 (ts-fs-lut a)) (posp (ts-fs-lut a)) (<= (ts-fs-lut a) 1073741824)))
 :hints (("Goal" :use (s14-exp-index-bounds (:instance s14-exp-legal-model-word (i (s14-exp-index-of a))))
   :in-theory (union-theories '(ts-fs-lut) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fs-stages-fit-their-storage
 (and (unsigned-byte-p 64 (ts-fs-stage pc g u))
      (implies (equal pc 76) (and (unsigned-byte-p 32 (ts-fs-stage pc g u)) (unsigned-byte-p 31 (ts-fs-stage pc g u)))))
 :hints (("Goal" :use ((:instance ts-fs-exponential-fits-its-register (a (loghead 64 (ts-fv-model 75 g 0)))))
     :in-theory (union-theories '(ts-fs-stage ts-fs-multiply bitops::unsigned-byte-p-of-loghead bitops::unsigned-byte-p-incr
      (:t loghead) (:e natp) (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fs-widths-of-constants
 (and (unsigned-byte-p 9 256) (equal (svex-eval 256 env) 256))
 :hints (("Goal" :in-theory (enable ts-row-eval-of-integer)))))
(local (defthmd ts-fs-operand-names-at-the-physical-issue-clocks
 (and (equal (svex-eval (ts-fe-operand) (ts-mp-env-at i pins prior)) (ts-ft-variable :a t i pins prior))
      (equal (svex-eval (ts-fv-e nil) (ts-mp-env-at i pins prior)) (ts-ft-variable :e t i pins prior))
      (equal (svex-eval (ts-norm-a "b_operand" nil) (ts-mp-env-at i pins prior)) (ts-ft-variable :b t i pins prior))
      (equal (svex-eval (ts-norm-a "a_operand" nil) (ts-mp-env-at i pins prior)) (ts-ft-variable :a t i pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-ft-variable ts-ft-reg ts-ft-width ts-fe-operand ts-fv-e ts-norm-a (:e equal))
                   (theory 'minimal-theory))))))
(local (defthmd ts-fs-reference-inputs-for-the-three-scalar-sites
 (and (equal (ts-fv-model 75 g any) (ts-fv-model 75 g 0))
      (equal (ts-fv-model 80 any e) (ts-fv-model 80 0 e)))
 :hints (("Goal" :in-theory (enable ts-fv-model)))))
(local (defthmd ts-fs-the-stage-equations
 (let ((e (ts-fs-stage 76 g u)))
 (and (equal (loghead 64 (ts-fv-model 75 g 0)) (ts-fs-stage 75 g u))
      (equal (ts-fs-lut (ts-fs-stage 75 g u)) e)
      (equal (loghead 64 (ts-fv-model 77 g e)) (ts-fs-stage 77 g u))
      (equal (ts-fs-multiply 78 g u) (ts-fs-stage 78 g u))
      (equal (ts-fs-multiply 79 (ts-fs-stage 78 g u) (ts-fs-stage 77 g u)) (ts-fs-stage 79 g u))
      (equal (loghead 64 (ts-fv-model 80 0 e)) (ts-fs-stage 80 g u))
      (equal (ts-fs-multiply 81 (ts-fs-stage 80 g u) 256) (ts-fs-stage 81 g u))))
 :hints (("Goal" :in-theory (union-theories '(ts-fs-stage (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fs-product-as-one-signed-operation
 (equal (ts-fm-product pc env)
        (ts-fs-multiply pc (svex-eval (ts-fm-input pc t) env) (svex-eval (ts-fm-input pc nil) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-fm-product ts-fm-value ts-fs-multiply) (theory 'minimal-theory))))))
(defun ts-fs-initial-p (row g u prior)
 (and (unsigned-byte-p 40 g) (unsigned-byte-p 40 u) (equal (ts-gw-word t row prior) g) (equal (ts-gw-word nil row prior) u)))

(defmacro ts-fs-transfer-known-width (pc slot src dst width reached fetch stored issued)
 `(progn
   (local (defthmd ,stored
      (implies (and (ts-fs-run-p row pins prior) (ts-fs-initial-p row g u prior))
        (unsigned-byte-p ,width (ts-ft-variable ,slot nil ,src pins prior)))
      :hints (("Goal" :use (,reached (:instance ts-fs-stages-fit-their-storage (pc ,pc)))
        :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
   (local (defthmd ,issued
      (implies (and (ts-fs-run-p row pins prior) (ts-fs-initial-p row g u prior))
        (unsigned-byte-p ,width (ts-ft-variable ,slot t ,dst pins prior)))
      :hints (("Goal" :use (,stored ,fetch)
        :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))))
(defmacro ts-fs-derive-scalar-write (pc slot end checked name dependencies)
 `(local (defthmd ,name
  (implies (and (ts-fs-run-p row pins prior) (ts-fs-initial-p row g u prior))
    (equal (ts-ft-variable ,slot nil ,end pins prior) (ts-fs-stage ,pc g u)))
  :hints (("Goal" :use (,checked ts-fs-the-stage-equations ,@(case pc
      (76 '((:instance ts-fs-stages-fit-their-storage (pc 75))))
      ((77 80) '((:instance ts-fs-stages-fit-their-storage (pc 76))))
      (79 '((:instance ts-fs-stages-fit-their-storage (pc 77)) (:instance ts-fs-stages-fit-their-storage (pc 78))))
      (81 '((:instance ts-fs-stages-fit-their-storage (pc 80))))
      (otherwise nil)) (:instance ts-fs-reference-inputs-for-the-three-scalar-sites
   (e (ts-fs-stage 76 g u)) (any (if (equal ,pc 75) (svex-eval (ts-fv-e nil) (ts-mp-env-at ,(ts-fs-issue-time pc) pins prior)) (svex-eval (ts-fv-gate) (ts-mp-env-at ,(ts-fs-issue-time pc) pins prior))))) ,@dependencies)
    :in-theory (union-theories '(ts-fs-initial-p bitops::unsigned-byte-p-of-loghead (:e nfix) ts-fs-issued-value ts-fs-typed-p ts-fv-inputs-p ts-fv-value ts-fv-gate
        ts-fm-inputs-p ts-fm-width ts-fs-product-as-one-signed-operation ts-fm-input ts-fs-lut
        ts-fs-operand-names-at-the-physical-issue-clocks
        ts-row-eval-of-integer (:e member-equal) (:e natp) (:e unsigned-byte-p) (:e integerp) (:e not) (:e booleanp) (:e <) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-fs-derive-scalar-write 75 :a 8 ts-fs-75-full-slot ts-fs-reached-absolute-value
 ((:instance ts-fs-gate-and-up-read-from-the-starting-row (bank :gate) (k 0))))
(ts-fs-transfer-known-width 75 :a 8 9 64 ts-fs-reached-absolute-value
 ts-fs-absolute-value-enters-the-rom ts-fs-absolute-value-width-before-76 ts-fs-absolute-value-width-at-76)
(ts-fs-derive-scalar-write 76 :e 16 ts-fs-76-full-slot ts-fs-reached-exponential
 (ts-fs-reached-absolute-value ts-fs-absolute-value-enters-the-rom ts-fs-absolute-value-width-before-76 ts-fs-absolute-value-width-at-76))
(ts-fs-transfer-known-width 76 :e 16 18 32 ts-fs-reached-exponential
 ts-fs-exponential-enters-the-sign-selection ts-fs-exponential-width-before-77 ts-fs-exponential-width-at-77)
(ts-fs-derive-scalar-write 77 :a 24 ts-fs-77-full-slot ts-fs-reached-selected-factor
 (ts-fs-reached-exponential ts-fs-exponential-enters-the-sign-selection ts-fs-exponential-width-before-77 ts-fs-exponential-width-at-77
     (:instance ts-fs-gate-and-up-read-from-the-starting-row (bank :gate) (k 16))))
(ts-fs-derive-scalar-write 78 :b 32 ts-fs-78-full-slot ts-fs-reached-gate-times-up
 ((:instance ts-fs-gate-and-up-read-from-the-starting-row (bank :gate) (k 24))
  (:instance ts-fs-gate-and-up-read-from-the-starting-row (bank :up) (k 24))))
(ts-fs-transfer-known-width 77 :a 24 34 64 ts-fs-reached-selected-factor
 ts-fs-selected-factor-enters-the-second-product ts-fs-selected-factor-width-before-79 ts-fs-selected-factor-width-at-79)
(ts-fs-transfer-known-width 78 :b 32 34 64 ts-fs-reached-gate-times-up
 ts-fs-first-product-enters-the-second-product ts-fs-gate-times-up-width-before-79 ts-fs-gate-times-up-width-at-79)
(ts-fs-derive-scalar-write 79 :b 40 ts-fs-79-full-slot ts-fs-reached-numerator
 (ts-fs-reached-selected-factor ts-fs-selected-factor-enters-the-second-product ts-fs-selected-factor-width-before-79 ts-fs-selected-factor-width-at-79 ts-fs-reached-gate-times-up ts-fs-first-product-enters-the-second-product ts-fs-gate-times-up-width-before-79 ts-fs-gate-times-up-width-at-79))
(ts-fs-transfer-known-width 76 :e 16 42 32 ts-fs-reached-exponential
 ts-fs-exponential-survives-to-the-denominator-add ts-fs-exponential-width-before-80 ts-fs-exponential-width-at-80)
(ts-fs-derive-scalar-write 80 :a 48 ts-fs-80-full-slot ts-fs-reached-denominator-base
 (ts-fs-reached-exponential ts-fs-exponential-survives-to-the-denominator-add ts-fs-exponential-width-before-80 ts-fs-exponential-width-at-80))
(ts-fs-transfer-known-width 80 :a 48 50 64 ts-fs-reached-denominator-base
 ts-fs-denominator-base-enters-the-last-product ts-fs-denominator-base-width-before-81 ts-fs-denominator-base-width-at-81)
(ts-fs-derive-scalar-write 81 :a 56 ts-fs-81-full-slot ts-fs-reached-denominator
 (ts-fs-reached-denominator-base ts-fs-denominator-base-enters-the-last-product ts-fs-denominator-base-width-before-81 ts-fs-denominator-base-width-at-81))
(ts-fs-transfer-known-width 79 :b 40 58 64 ts-fs-reached-numerator
 ts-fs-numerator-survives-to-the-divider ts-fs-numerator-width-before-82 ts-fs-numerator-width-at-82)
(ts-fs-transfer-known-width 81 :a 56 58 64 ts-fs-reached-denominator
 ts-fs-last-product-enters-the-divider-as-denominator ts-fs-denominator-width-before-82 ts-fs-denominator-width-at-82)
(defthmd ts-fs-the-core-produces-both-divider-operands-from-the-same-original-gate-and-up-row
 (let ((env (ts-mp-env-at 58 pins prior)))
  (implies (and (ts-fs-run-p row pins prior) (ts-fs-initial-p row g u prior))
   (and (equal (svex-eval (ts-fd-numerator 82) env) (ts-fs-stage 79 g u))
        (equal (svex-eval (ts-fd-denominator 82) env) (ts-fs-stage 81 g u)))))
 :hints (("Goal" :use (ts-fs-reached-numerator ts-fs-reached-denominator ts-fs-last-product-enters-the-divider-as-denominator ts-fs-denominator-width-before-82 ts-fs-denominator-width-at-82
          ts-fs-numerator-survives-to-the-divider ts-fs-numerator-width-before-82 ts-fs-numerator-width-at-82 (:instance ts-fs-stages-fit-their-storage (pc 79)) (:instance ts-fs-stages-fit-their-storage (pc 81)))
    :in-theory (union-theories '(ts-fd-numerator ts-fd-denominator ts-fs-operand-names-at-the-physical-issue-clocks
         ts-fs-stages-fit-their-storage (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
