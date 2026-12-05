(in-package "SV")
(include-book "fitted-sampler-reference-draw"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/product"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Identify the fitted target, draw, and bit-index contacts.

(defun ts-product-clock-index-word ()
  (s14-public-limit-term 6 (svex-var (s14-public-register-key '("sampler" . "bit_index")))))

(defun ts-product-clock-next-index-word ()
  (s14-public-limit-term 6 (ts-row-fitted-state-form '("sampler" . "bit_index"))))

(defun ts-product-clock-target-word ()
  (s14-public-limit-term 40 (svex-var (s14-public-register-key '("sampler" . "target_work")))))

(defun ts-product-clock-next-target-word ()
  (s14-public-limit-term 40 (ts-row-fitted-state-form '("sampler" . "target_work"))))

(defun ts-product-clock-draw-word () (ts-draw-register-form "draw_bits"))

(defun ts-product-clock-reference-index ()
  (ts-head-clock-increment 6 (ts-product-clock-index-word)))

(defun ts-product-clock-reference-phase ()
  (svex-call '?* (list (svex-call '=== (list (ts-product-clock-index-word) 63)) 8 7)))

(defun ts-product-clock-reference-shift ()
  (svex-call 'rsh (list 1 (ts-product-clock-draw-word))))

(defun ts-product-clock-reference-addend ()
  (let ((bit (svex-call 'partsel (list 0 1 (ts-product-clock-draw-word)))))
    (svex-call '?* (list (svex-call '=== (list bit 1)) (ts-mass-scan-total-form) 0))))

(defun ts-product-clock-reference-target ()
  (let ((sum (svex-call '+ (list (ts-product-clock-target-word) (ts-product-clock-reference-addend)))))
    (s14-public-limit-term 40 (svex-call 'rsh (list 1 sum)))))

(defun ts-product-clock-guard-defined (sizes forms)
  (if (endp sizes) -1
    (svex-call 'bitand (list (ts-head-clock-sized (car sizes) (car forms))
                            (ts-product-clock-guard-defined (cdr sizes) (cdr forms))))))

(defun ts-product-clock-guarded (sizes forms body)
  (svex-call '?* (list (ts-product-clock-guard-defined sizes forms) body 0)))

(defun ts-product-clock-guarded-index (body)
  (ts-product-clock-guarded '(6) (list (ts-product-clock-index-word)) body))

(defun ts-product-clock-guarded-draw (body)
  (ts-product-clock-guarded '(64) (list (ts-product-clock-draw-word)) body))

(defun ts-product-clock-guarded-all-operands (body)
  (ts-product-clock-guarded '(40 40 64)
                            (list (ts-product-clock-target-word) (ts-mass-scan-total-form) (ts-product-clock-draw-word))
                            body))

(defun ts-product-clock-actual-next-index ()
  (ts-product-clock-guarded-index (ts-product-clock-next-index-word)))

(defun ts-product-clock-expected-next-index ()
  (ts-product-clock-guarded-index (ts-product-clock-reference-index)))

(defun ts-product-clock-actual-next-phase ()
  (ts-product-clock-guarded-index (ts-control-next-phase-form)))

(defun ts-product-clock-expected-next-phase ()
  (ts-product-clock-guarded-index (ts-product-clock-reference-phase)))

(defun ts-product-clock-actual-next-draw ()
  (ts-product-clock-guarded-draw (ts-draw-next-draw-word)))

(defun ts-product-clock-expected-next-draw ()
  (ts-product-clock-guarded-draw (ts-product-clock-reference-shift)))

(defun ts-product-clock-actual-next-target ()
  (ts-product-clock-guarded-all-operands (ts-product-clock-next-target-word)))

(defun ts-product-clock-expected-next-target ()
  (ts-product-clock-guarded-all-operands (ts-product-clock-reference-target)))

(ts-control-check 6 t (ts-product-clock-next-index-word) 0 ts-product-clock-rotation-clears-index)
(ts-control-check 6 t (ts-product-clock-next-target-word) 0 ts-product-clock-rotation-clears-target)
(ts-control-check 7 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-product-clock-product-holds-total)
(ts-control-check 7 t (ts-row-fitted-state-form "core_busy") 0 ts-product-clock-product-keeps-core-idle)

(ts-control-check 7 t (ts-product-clock-actual-next-index) (ts-product-clock-expected-next-index)
                  ts-product-clock-product-increments-bit-index)
(ts-control-check 7 t (ts-product-clock-actual-next-phase) (ts-product-clock-expected-next-phase)
                  ts-product-clock-final-bit-starts-mass-selection)
(ts-control-check 7 t (ts-product-clock-actual-next-draw) (ts-product-clock-expected-next-draw)
                  ts-product-clock-product-shifts-the-draw)
(ts-control-check 7 t (ts-product-clock-actual-next-target) (ts-product-clock-expected-next-target)
                  ts-product-clock-product-updates-the-target)

; Check the register values on entry to selection.

(defun ts-product-clock-guard-at-final-index (form)
  (svex-call '?* (list (svex-call '=== (list (ts-product-clock-index-word) 63)) form 0)))

(defun ts-product-clock-final-next-row ()
  (ts-product-clock-guard-at-final-index (ts-control-next-row-form)))

(defun ts-product-clock-final-next-prefix ()
  (ts-product-clock-guard-at-final-index
   (s14-public-limit-term 40 (ts-row-fitted-state-form '("sampler" . "prefix")))))

(ts-control-check 7 t (ts-product-clock-final-next-row) 0 ts-product-clock-final-bit-clears-row)
(ts-control-check 7 t (ts-product-clock-final-next-prefix) 0 ts-product-clock-final-bit-clears-prefix)

; Relate the fitted add and shift to the arithmetic step.

(defun ts-product-clock-defined-operands-p (sizes forms env)
  (if (endp sizes) t
    (and (natp (car sizes))
         (unsigned-byte-p (car sizes) (svex-eval (car forms) env))
         (ts-product-clock-defined-operands-p (cdr sizes) (cdr forms) env))))

(defthmd ts-product-clock-defined-size-makes-the-test-true
  (implies (and (natp size) (unsigned-byte-p size (svex-eval form env)))
           (equal (svex-eval (ts-head-clock-sized size form) env) -1))
  :hints (("Goal"
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width size))
                 (:instance ts-head-clock-eval-constant-test (form (s14-public-unsigned-check size form)) (n -1)))
           :in-theory (union-theories '(ts-head-clock-sized (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-defined-operands-make-the-guard-true
  (implies (ts-product-clock-defined-operands-p sizes forms env)
           (equal (svex-eval (ts-product-clock-guard-defined sizes forms) env) -1))
  :hints (("Goal" :induct (ts-product-clock-guard-defined sizes forms)
           :in-theory (union-theories '((:induction ts-product-clock-guard-defined)
                                        ts-product-clock-defined-operands-p ts-product-clock-guard-defined
                                        ts-product-clock-defined-size-makes-the-test-true
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer
                                        endp (:e integerp) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-product-clock-defined-operands-select-the-term
  (implies (ts-product-clock-defined-operands-p sizes forms env)
           (equal (svex-eval (ts-product-clock-guarded sizes forms body) env)
                  (svex-eval body env)))
  :hints (("Goal"
           :use (ts-product-clock-defined-operands-make-the-guard-true
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (ts-product-clock-guard-defined sizes forms)) (form body)))
           :in-theory (union-theories '(ts-product-clock-guarded) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-known-right-shift-is-logtail
  (implies (and (natp n) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'rsh (list n form)) env) (logtail n (svex-eval form env))))
  :hints (("Goal"
           :use ((:instance ts-row-eval-hold-shift (index n) (word form))
                 (:instance bitops::logtail-of-ash (acl2::sh1 0) (acl2::sh2 n) (acl2::x (svex-eval form env))))
           :in-theory (union-theories '(4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower 4vec
                                        2vec-p 2vec 2vec->val ifix acl2::lifix natp
                                        bitops::ash-of-n-0 acl2::nfix-when-natp fix-of-number unicity-of-0
                                        (:type-prescription acl2::logtail-type) (:e ifix) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-reference-addend-is-the-conditional-total
  (let ((draw (svex-eval (ts-product-clock-draw-word) env)))
    (implies (integerp draw)
             (equal (svex-eval (ts-product-clock-reference-addend) env)
                    (if (equal (loghead 1 draw) 1) (svex-eval (ts-mass-scan-total-form) env) 0))))
  :hints (("Goal"
           :use ((:instance ts-draw-known-slice-is-loghead-of-logtail
                            (from 0) (width 1) (form (ts-product-clock-draw-word)))
                 (:instance ts-head-clock-eval-constant-test
                            (form (svex-call 'partsel (list 0 1 (ts-product-clock-draw-word)))) (n 1))
                 (:instance ts-head-clock-eval-boolean-mux
                            (test (svex-call '=== (list (svex-call 'partsel (list 0 1 (ts-product-clock-draw-word))) 1)))
                            (yes (ts-mass-scan-total-form)) (no 0)))
           :in-theory (union-theories '(ts-product-clock-reference-addend ts-row-eval-of-integer
                                        bitops::logtail-of-0-i ifix
                                        (:e member-equal) (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-reference-target-updates-the-numerical-work
  (let* ((draw (svex-eval (ts-product-clock-draw-word) env))
         (total (svex-eval (ts-mass-scan-total-form) env))
         (work (svex-eval (ts-product-clock-target-word) env)))
    (implies (and (integerp draw) (integerp total) (integerp work))
             (equal (svex-eval (ts-product-clock-reference-target) env)
                    (loghead 40 (logtail 1 (+ work (if (equal (loghead 1 draw) 1) total 0)))))))
  :hints (("Goal"
           :use (ts-product-clock-reference-addend-is-the-conditional-total
                 (:instance ts-mass-scan-fitted-binary-addition-on-known-operands
                            (a (ts-product-clock-target-word)) (b (ts-product-clock-reference-addend)))
                 (:instance ts-product-clock-known-right-shift-is-logtail
                            (n 1) (form (svex-call '+ (list (ts-product-clock-target-word)
                                                            (ts-product-clock-reference-addend)))))
                 (:instance ts-row-eval-constant-width-concat
                            (width 40) (high 0)
                            (low (svex-call 'rsh (list 1 (svex-call '+ (list (ts-product-clock-target-word)
                                                                            (ts-product-clock-reference-addend))))))))
           :in-theory (union-theories '(ts-product-clock-reference-target s14-public-limit-term ts-row-eval-of-integer
                                        4vec-concat 4vec->upper 4vec->lower 4vec 4vec-p
                                        2vec 2vec-p 2vec->val ifix acl2::lifix bitops::logapp-of-j-0
                                        (:type-prescription acl2::loghead-type) (:type-prescription acl2::logtail-type)
                                        (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-product-clock-numeric-step-stays-within-the-total
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total) (<= work total)
                (unsigned-byte-p 64 draw))
           (let ((next (logtail 1 (+ work (if (equal (loghead 1 draw) 1) total 0)))))
             (and (unsigned-byte-p 40 next) (<= next total)
                  (equal (loghead 40 next) next))))
  :rule-classes nil)

(fgl::def-fgl-thm ts-product-clock-low-bit-times-total-selects-the-total
  (implies (and (unsigned-byte-p 64 draw) (unsigned-byte-p 40 total))
           (equal (* (loghead 1 draw) total) (if (equal (loghead 1 draw) 1) total 0)))
  :rule-classes nil)

(defthmd ts-product-clock-logtail-one-is-floor-half
  (implies (natp x)
           (equal (logtail 1 x) (floor x 2)))
  :hints (("Goal" :in-theory (union-theories '(logtail acl2::ifloor natp ifix nfix (:e acl2::expt2)
                                               (:e natp) (:e posp) (:e integerp)
                                               (:e expt) (:e equal) (:e <))
                                             (theory 'minimal-theory)))))

(defthmd ts-product-clock-low-bit-is-remainder-modulo-two
  (implies (natp x)
           (equal (loghead 1 x) (mod x 2)))
  :hints (("Goal" :in-theory (union-theories '(loghead acl2::imod natp ifix nfix (:e acl2::expt2)
                                               (:e natp) (:e posp) (:e integerp)
                                               (:e expt) (:e equal) (:e <))
                                             (theory 'minimal-theory)))))

(defthmd ts-product-clock-numeric-step-equals-the-reference-step
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total) (<= work total)
                (unsigned-byte-p 64 draw))
           (let ((next (logtail 1 (+ work (if (equal (loghead 1 draw) 1) total 0)))))
             (and (unsigned-byte-p 40 next) (<= next total)
                  (equal (loghead 40 next) (acl2::ts-product-step work total (mod draw 2))))))
  :hints (("Goal"
           :use (ts-product-clock-numeric-step-stays-within-the-total
                 (:instance ts-product-clock-low-bit-is-remainder-modulo-two (x draw))
                 ts-product-clock-low-bit-times-total-selects-the-total)
           :in-theory (union-theories '(ts-product-clock-logtail-one-is-floor-half
                                        acl2::ts-product-step acl2::nfix-when-natp
                                        unsigned-byte-p integer-range-p natp
                                        (:type-prescription acl2::loghead-type)
                                        (:e integerp) (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-phase-index-and-shift-next-values
  (let ((idx (svex-eval (ts-product-clock-index-word) env))
        (draw (svex-eval (ts-product-clock-draw-word) env)))
    (implies (and (ts-control-live-phase-p 7 t env)
                  (unsigned-byte-p 6 idx) (unsigned-byte-p 64 draw))
             (and (equal (svex-eval (ts-product-clock-next-index-word) env) (loghead 6 (1+ idx)))
                  (equal (svex-eval (ts-control-next-phase-form) env) (if (equal idx 63) 8 7))
                  (equal (svex-eval (ts-draw-next-draw-word) env) (floor draw 2)))))
  :hints (("Goal"
           :use (ts-product-clock-product-increments-bit-index ts-product-clock-final-bit-starts-mass-selection
                 ts-product-clock-product-shifts-the-draw
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(6))
                            (forms (list (ts-product-clock-index-word))) (body (ts-product-clock-next-index-word)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(6))
                            (forms (list (ts-product-clock-index-word))) (body (ts-product-clock-reference-index)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(6))
                            (forms (list (ts-product-clock-index-word))) (body (ts-control-next-phase-form)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(6))
                            (forms (list (ts-product-clock-index-word))) (body (ts-product-clock-reference-phase)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(64))
                            (forms (list (ts-product-clock-draw-word))) (body (ts-draw-next-draw-word)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(64))
                            (forms (list (ts-product-clock-draw-word))) (body (ts-product-clock-reference-shift)))
                 (:instance ts-head-clock-eval-width-increment (width 6) (form (ts-product-clock-index-word)))
                 (:instance ts-head-clock-eval-constant-test (form (ts-product-clock-index-word)) (n 63))
                 (:instance ts-head-clock-eval-boolean-mux
                            (test (svex-call '=== (list (ts-product-clock-index-word) 63))) (yes 8) (no 7))
                 (:instance ts-product-clock-known-right-shift-is-logtail (n 1) (form (ts-product-clock-draw-word))))
           :in-theory (union-theories '(ts-product-clock-actual-next-index ts-product-clock-expected-next-index
                                        ts-product-clock-actual-next-phase ts-product-clock-expected-next-phase
                                        ts-product-clock-actual-next-draw ts-product-clock-expected-next-draw
                                        ts-product-clock-guarded-index ts-product-clock-guarded-draw
                                        ts-product-clock-defined-operands-p
                                        ts-product-clock-reference-index ts-product-clock-reference-phase
                                        ts-product-clock-reference-shift ts-row-eval-of-integer
                                        ts-product-clock-logtail-one-is-floor-half unsigned-byte-p integer-range-p natp
                                        endp car-cons cdr-cons (:e consp) (:e member-equal) (:e natp)
                                        (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-fitted-next-target-follows-reference-step
  (let* ((work (svex-eval (ts-product-clock-target-word) env))
         (total (svex-eval (ts-mass-scan-total-form) env))
         (draw (svex-eval (ts-product-clock-draw-word) env)))
    (implies (and (ts-control-live-phase-p 7 t env) (unsigned-byte-p 40 work)
                  (unsigned-byte-p 40 total) (<= work total) (unsigned-byte-p 64 draw))
             (let ((next (svex-eval (ts-product-clock-next-target-word) env)))
               (and (unsigned-byte-p 40 next) (<= next total)
                    (equal next (acl2::ts-product-step work total (mod draw 2)))))))
  :hints (("Goal"
           :use (ts-product-clock-product-updates-the-target
                 ts-product-clock-reference-target-updates-the-numerical-work
                 (:instance ts-product-clock-numeric-step-stays-within-the-total
                            (work (svex-eval (ts-product-clock-target-word) env))
                            (total (svex-eval (ts-mass-scan-total-form) env))
                            (draw (svex-eval (ts-product-clock-draw-word) env)))
                 (:instance ts-product-clock-numeric-step-equals-the-reference-step
                            (work (svex-eval (ts-product-clock-target-word) env))
                            (total (svex-eval (ts-mass-scan-total-form) env))
                            (draw (svex-eval (ts-product-clock-draw-word) env)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(40 40 64))
                            (forms (list (ts-product-clock-target-word) (ts-mass-scan-total-form)
                                         (ts-product-clock-draw-word))) (body (ts-product-clock-next-target-word)))
                 (:instance ts-product-clock-defined-operands-select-the-term (sizes '(40 40 64))
                            (forms (list (ts-product-clock-target-word) (ts-mass-scan-total-form)
                                         (ts-product-clock-draw-word))) (body (ts-product-clock-reference-target))))
           :in-theory (union-theories '(ts-product-clock-actual-next-target ts-product-clock-expected-next-target
                                        ts-product-clock-guarded-all-operands ts-product-clock-defined-operands-p
                                        unsigned-byte-p integer-range-p endp car-cons cdr-cons
                                        (:e consp) (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Lift the contact checks to clock edges and a finite pin history.

(defthmd ts-product-clock-registers-are-not-static-inputs
  (implies (member-equal name '("bit_index" "target_work"))
           (not (svex-env-boundp (s14-public-register-key (cons "sampler" name))
                                 (caddr (ts-machine-tables)))))
  :hints (("Goal" :cases ((equal name "bit_index"))
           :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                        member-equal car-cons cdr-cons (:e cons) (:e car) (:e cdr)
                                        (:e svex-env-boundp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-registers-observe-the-next-fitted-values
  (implies (and (bitp rst) (bitp rx))
           (let ((before (ts-row-edge-env rst rx prior))
                 (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
             (and (equal (svex-eval (ts-product-clock-index-word) after)
                         (svex-eval (ts-product-clock-next-index-word) before))
                  (equal (svex-eval (ts-product-clock-target-word) after)
                         (svex-eval (ts-product-clock-next-target-word) before)))))
  :hints (("Goal"
           :use ((:instance ts-product-clock-registers-are-not-static-inputs (name "bit_index"))
                 (:instance ts-product-clock-registers-are-not-static-inputs (name "target_work"))
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "bit_index")))
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "target_work"))))
           :in-theory (union-theories '(ts-product-clock-index-word ts-product-clock-next-index-word
                                        ts-product-clock-target-word ts-product-clock-next-target-word
                                        s14-public-limit-term ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer (:e natp) (:e integerp)
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund ts-product-clock-ready-p (k total word work env)
  (and (ts-control-live-phase-p 7 t env)
       (unsigned-byte-p 6 k) (equal (svex-eval (ts-product-clock-index-word) env) k)
       (unsigned-byte-p 40 total) (equal (svex-eval (ts-mass-scan-total-form) env) total)
       (unsigned-byte-p 64 word) (equal (svex-eval (ts-product-clock-draw-word) env) word)
       (unsigned-byte-p 40 work) (<= work total) (equal (svex-eval (ts-product-clock-target-word) env) work)))

(defthmd ts-product-clock-live-edge-computes-the-reference-recurrence
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (work-next (acl2::ts-product-step work total (mod word 2))))
    (implies (and (bitp rst) (bitp rx) (ts-product-clock-ready-p k total word work before))
             (and (equal (svex-eval (ts-control-phase-form) after) (if (equal k 63) 8 7))
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-mass-scan-total-form) after) total)
                  (equal (svex-eval (ts-product-clock-index-word) after) (loghead 6 (1+ k)))
                  (equal (svex-eval (ts-product-clock-draw-word) after) (floor word 2))
                  (equal (svex-eval (ts-product-clock-target-word) after) work-next)
                  (unsigned-byte-p 40 work-next) (<= work-next total))))
  :hints (("Goal"
           :use (ts-control-next-phase-is-observed-at-the-next-clock ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-mass-scan-total-observed-after-the-edge ts-product-clock-registers-observe-the-next-fitted-values
                 (:instance ts-draw-register-form-observed-at-the-next-edge (name "draw_bits"))
                 (:instance ts-product-clock-product-keeps-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-product-holds-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-phase-index-and-shift-next-values (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-fitted-next-target-follows-reference-step (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-product-clock-draw-word ts-product-clock-ready-p
                                        ts-draw-next-draw-word ts-row-eval-of-integer
                                        (:e 4vec-concat) (:e integerp) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-rotation-initializes-product-registers
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 6 t before))
             (and (equal (svex-eval (ts-product-clock-index-word) after) 0)
                  (equal (svex-eval (ts-product-clock-target-word) after) 0))))
  :hints (("Goal"
           :use (ts-product-clock-registers-observe-the-next-fitted-values
                 (:instance ts-product-clock-rotation-clears-index (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-rotation-clears-target (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-product-clock-next-index-and-shift-remain-in-range
  (implies (and (unsigned-byte-p 6 k) (< k 63) (unsigned-byte-p 64 word))
           (and (unsigned-byte-p 6 (1+ k)) (equal (loghead 6 (1+ k)) (1+ k))
                (unsigned-byte-p 64 (logtail 1 word))))
  :rule-classes nil)

(defun ts-product-clock-selection-prefix ()
  (s14-public-limit-term 40 (svex-var (s14-public-register-key '("sampler" . "prefix")))))

(defun ts-product-clock-next-selection-prefix ()
  (s14-public-limit-term 40 (ts-row-fitted-state-form '("sampler" . "prefix"))))

(defthmd ts-product-clock-prefix-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key '("sampler" . "prefix")) (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-product-clock-selection-prefix-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-product-clock-selection-prefix)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-product-clock-next-selection-prefix) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-product-clock-prefix-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "prefix"))))
           :in-theory (union-theories '(ts-product-clock-selection-prefix ts-product-clock-next-selection-prefix
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-final-index-selects-the-term
  (implies (equal (svex-eval (ts-product-clock-index-word) env) 63)
           (equal (svex-eval (ts-product-clock-guard-at-final-index form) env)
                  (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-head-clock-eval-constant-test (form (ts-product-clock-index-word)) (n 63))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (svex-call '=== (list (ts-product-clock-index-word) 63)))))
           :in-theory (union-theories '(ts-product-clock-guard-at-final-index (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-final-edge-initializes-selection-row-and-prefix
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 7 t before)
                  (equal (svex-eval (ts-product-clock-index-word) before) 63))
             (and (equal (svex-eval (ts-sampler-current-row-form) after) 0)
                  (equal (svex-eval (ts-product-clock-selection-prefix) after) 0))))
  :hints (("Goal"
           :use (ts-control-next-row-is-observed-at-the-next-clock
                 ts-product-clock-selection-prefix-observes-the-next-fitted-value
                 (:instance ts-product-clock-final-bit-clears-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-final-bit-clears-prefix (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-product-clock-final-index-selects-the-term
                            (env (ts-row-edge-env rst rx prior)) (form (ts-control-next-row-form)))
                 (:instance ts-product-clock-final-index-selects-the-term
                            (env (ts-row-edge-env rst rx prior)) (form (ts-product-clock-next-selection-prefix))))
           :in-theory (union-theories '(ts-product-clock-final-next-row ts-product-clock-final-next-prefix
                                        ts-product-clock-next-selection-prefix ts-row-eval-of-integer
                                        (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-live-window-supplies-pins-and-next-cancellation
  (implies (and (consp history) (ts-head-clock-uncanceled-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history))
                (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))
                (implies (consp (cdr history))
                         (equal (svex-eval (ts-control-cancel-form)
                                           (ts-row-edge-env (caadr history) (cadadr history)
                                                            (ts-row-state-after prior (car history)))) 0))))
  :hints (("Goal"
           :expand ((ts-head-clock-uncanceled-window-p history prior pos)
                    (ts-head-clock-uncanceled-window-p
                     (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))
           :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-reference-loop-unfolds-on-one-clock
  (implies (and (posp n) (natp word) (natp total))
           (equal (acl2::ts-product-clock-loop n word total work)
                  (acl2::ts-product-clock-loop (1- n) (floor word 2) total
                                               (acl2::ts-product-step work total (mod word 2)))))
  :hints (("Goal"
           :expand ((acl2::ts-product-clock-loop n word total work))
           :in-theory (union-theories '(posp natp zp acl2::nfix-when-natp
                                        (:e natp) (:e posp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)))))

(defun ts-product-clock-run-induction (history prior pos k word total work)
  (if (endp history) (list prior pos k word total work)
    (ts-product-clock-run-induction
     (cdr history) (ts-row-state-after prior (car history)) (1+ pos) (1+ k)
     (floor word 2) total (acl2::ts-product-step work total (mod word 2)))))

(defthmd ts-product-clock-product-window-computes-the-reference-loop
  (let* ((first (ts-row-edge-env (caar history) (cadar history) prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior)))
         (target (svex-eval (ts-product-clock-target-word) after)))
    (implies (and (equal (+ k (len history)) 64)
                  (ts-product-clock-ready-p k total word work first)
                  (ts-head-clock-uncanceled-window-p history prior pos))
             (and (equal (svex-eval (ts-control-phase-form) after) 8)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-mass-scan-total-form) after) total)
                  (equal (svex-eval (ts-sampler-current-row-form) after) 0)
                  (equal (svex-eval (ts-product-clock-selection-prefix) after) 0)
                  (unsigned-byte-p 40 target) (<= target total)
                  (equal target (acl2::ts-product-clock-loop (len history) word total work)))))
  :hints (("Goal" :induct (ts-product-clock-run-induction history prior pos k word total work)
           :in-theory (union-theories '((:induction ts-product-clock-run-induction)
                                        endp len car-cons cdr-cons (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-product-clock-live-window-supplies-pins-and-next-cancellation
                 ts-product-clock-next-index-and-shift-remain-in-range
                 (:instance ts-product-clock-reference-loop-unfolds-on-one-clock (n (len history)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
                 (:instance ts-product-clock-live-edge-computes-the-reference-recurrence
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (if (consp (cdr history)) (caadr history) next-rst))
                            (next-rx (if (consp (cdr history)) (cadadr history) next-rx)))
                 (:instance ts-product-clock-final-edge-initializes-selection-row-and-prefix
                            (rst (caar history)) (rx (cadar history))))
           :expand ((ts-row-replay history prior)
                    (ts-row-replay (cdr history) (ts-row-state-after prior (car history)))
                    (acl2::ts-product-clock-loop 0 (floor word 2) total
                                                 (acl2::ts-product-step work total (mod word 2))))
           :in-theory (union-theories '(ts-product-clock-ready-p ts-control-live-phase-p
                                        ts-product-clock-logtail-one-is-floor-half
                                        unsigned-byte-p integer-range-p posp natp zp endp len
                                        acl2::nfix-when-natp (:type-prescription len)
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        fix-of-number unicity-of-0 car-cons cdr-cons
                                        (:e natp) (:e posp) (:e integerp) (:e consp) (:e equal)
                                        (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(ts-product-clock-ready-p unsigned-byte-p integer-range-p
                                        len endp (:e integerp) (:e consp) (:e expt) (:e equal) (:e <)
                                        fix-of-number unicity-of-0)
                                      (theory 'minimal-theory)))))

; Compose the mass scan, draw, and initialized product windows.

(defthmd ts-product-clock-reference-draw-fits-the-word
  (unsigned-byte-p 64 (acl2::ts-draw words))
  :hints (("Goal"
           :use ((:instance ts-draw-reference-u64-is-loghead
                            (x (+ (acl2::ts-rotl (+ (acl2::ts-u64 (car words)) (acl2::ts-u64 (cadr words))) 17)
                                  (acl2::ts-u64 (car words)))))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (acl2::size1 64) (acl2::size 64)
                            (acl2::i (+ (acl2::ts-rotl (+ (acl2::ts-u64 (car words)) (acl2::ts-u64 (cadr words))) 17)
                                        (acl2::ts-u64 (car words))))))
           :in-theory (union-theories '(acl2::ts-draw (:e nfix) (:e <) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-two-draw-edges-initialize-the-product
  (let* ((first (ts-row-edge-env rst rx prior))
         (sum-state (ts-row-state-after prior (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after sum-state (list rotate-rst rotate-rx)))))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-low) first))
                  (unsigned-byte-p 64 (svex-eval (ts-draw-state-high) first)))
             (and (equal (svex-eval (ts-product-clock-index-word) after) 0)
                  (equal (svex-eval (ts-product-clock-target-word) after) 0))))
  :hints (("Goal"
           :use ((:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
                            (next-rst rotate-rst) (next-rx rotate-rx))
                 (:instance ts-product-clock-rotation-initializes-product-registers
                            (rst rotate-rst) (rx rotate-rx) (prior (ts-row-state-after prior (list rst rx)))))
           :in-theory (union-theories '(ts-control-live-phase-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-initialized-window-reaches-reference-target
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
    (implies (and (equal (len history) 64)
                  (ts-product-clock-ready-p 0 total word 0 first)
                  (ts-head-clock-uncanceled-window-p history prior 0))
             (and (equal (svex-eval (ts-control-phase-form) after) 8)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-mass-scan-total-form) after) total)
                  (equal (svex-eval (ts-sampler-current-row-form) after) 0)
                  (equal (svex-eval (ts-product-clock-selection-prefix) after) 0)
                  (equal (svex-eval (ts-product-clock-target-word) after) (acl2::ts-target word total)))))
  :hints (("Goal"
           :use ((:instance ts-product-clock-product-window-computes-the-reference-loop (k 0) (work 0) (pos 0))
                 (:instance acl2::ts-64-product-clocks-compute-the-sampling-target
                            (acl2::word word) (acl2::total total)))
           :in-theory (union-theories '(ts-product-clock-ready-p natp unsigned-byte-p integer-range-p
                                        fix-of-number unicity-of-0
                                        (:e integerp) (:e equal) (:e expt) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-window-start-is-uncanceled
  (implies (and (not (equal (len history) 0))
                (ts-head-clock-uncanceled-window-p history prior pos))
           (equal (svex-eval (ts-control-cancel-form)
                             (ts-row-edge-env (caar history) (cadar history) prior)) 0))
  :hints (("Goal" :cases ((consp history))
           :expand ((ts-head-clock-uncanceled-window-p history prior pos) (len history))
           :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-product-clock-draw-and-masses-feed-the-reference-target
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (after (ts-row-edge-env next-rst next-rx (ts-row-replay product-pins product-state)))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (word (acl2::ts-draw (list lo hi)))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
         (total (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (len product-pins) 64)
                  (ts-head-clock-uncanceled-window-p product-pins product-state 0))
             (and (equal (svex-eval (ts-control-phase-form) after) 8)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-mass-scan-total-form) after) total)
                  (equal (svex-eval (ts-sampler-current-row-form) after) 0)
                  (equal (svex-eval (ts-product-clock-selection-prefix) after) 0)
                  (equal (svex-eval (ts-product-clock-target-word) after) (acl2::ts-target word total)))))
  :hints (("Goal"
           :use ((:instance ts-draw-product-entry-has-the-reference-draw-and-total
                            (next-rst (caar product-pins)) (next-rx (cadar product-pins)))
                 (:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-product-clock-two-draw-edges-initialize-the-product
                            (next-rst (caar product-pins)) (next-rx (cadar product-pins))
                            (prior (ts-head-arithmetic-slot-state 2048 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                 (:instance ts-product-clock-window-start-is-uncanceled
                            (history product-pins) (pos 0)
                            (prior (ts-row-state-after
                                    (ts-row-state-after
                                     (ts-head-arithmetic-slot-state 2048 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                     (list rst rx))
                                    (list rotate-rst rotate-rx))))
                 (:instance ts-product-clock-initialized-window-reaches-reference-target
                            (history product-pins)
                            (prior (ts-row-state-after
                                    (ts-row-state-after
                                     (ts-head-arithmetic-slot-state 2048 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                     (list rst rx))
                                    (list rotate-rst rotate-rx)))
                            (word (acl2::ts-draw
                                   (list (svex-eval (ts-draw-state-low)
                                                   (ts-row-edge-env rst rx (ts-head-arithmetic-slot-state 2048 mass-pins
                                                     (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                                         (svex-eval (ts-draw-state-high)
                                                   (ts-row-edge-env rst rx (ts-head-arithmetic-slot-state 2048 mass-pins
                                                     (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))))
                            (total (acl2::ts-total
                                    (acl2::ts-masses (ts-head-maximum-reference-score-vector pos ram tape)
                                                     (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))
                                                     (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))))
                 (:instance ts-product-clock-reference-draw-fits-the-word
                            (words (list (svex-eval (ts-draw-state-low)
                                                   (ts-row-edge-env rst rx (ts-head-arithmetic-slot-state 2048 mass-pins
                                                     (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                                         (svex-eval (ts-draw-state-high)
                                                   (ts-row-edge-env rst rx (ts-head-arithmetic-slot-state 2048 mass-pins
                                                     (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))))))
           :in-theory (union-theories '(ts-product-clock-ready-p ts-product-clock-draw-word
                                        ts-control-live-phase-p unsigned-byte-p integer-range-p
                                        (:e expt) (:e <) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
