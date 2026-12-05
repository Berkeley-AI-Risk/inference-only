(in-package "SV")
(include-book "fitted-sampler-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-score-path-best-form ()
  (s14-public-limit-term 40 (svex-var (s14-public-register-key '("sampler" . "maximum")))))

(defun ts-score-path-next-best-form ()
  (s14-public-limit-term 40 (ts-row-fitted-state-form '("sampler" . "maximum"))))

(defun ts-score-path-read-word-form ()
  (ts-row-pack-bits (ts-sampler-cumulative-data-terms 40 0)))

(defun ts-score-path-next-index-form ()
  (ts-row-fitted-state-form '("sampler" . "difference")))

(defun ts-score-path-subtraction-form (best score)
  (svex-call 'partsel (list 8 32 (svex-call 'b- (list best score)))))

; The fitted carry chain operates on the 40 defined input bits. The
; numerical comparison uses the same width, including the discarded bits.
(defun ts-score-path-defined-inputs-form (best score)
  (svex-call 'bitand
             (list (svex-call '=== (list (s14-public-unsigned-check 40 best) -1))
                   (svex-call '=== (list (s14-public-unsigned-check 40 score) -1)))))

(defun ts-score-path-guarded-gap (form)
  (ts-control-guarded
   2 nil
   (svex-call '?* (list (ts-score-path-defined-inputs-form (ts-score-path-best-form)
                                                          (ts-score-path-read-word-form))
                        form 0))))

(defun ts-score-path-reference-index-form ()
  (ts-score-path-subtraction-form (ts-score-path-best-form) (ts-score-path-read-word-form)))

(make-event
 (b* ((lhs (ts-score-path-guarded-gap (ts-score-path-next-index-form)))
      (rhs (ts-score-path-guarded-gap (ts-score-path-reference-index-form)))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
   (value
    `(defthmd ts-score-path-fitted-subtraction-passes-checked-comparison
       (equal (svex-eval (ts-score-path-guarded-gap (ts-score-path-next-index-form)) env)
              (svex-eval (ts-score-path-guarded-gap (ts-score-path-reference-index-form)) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                       (lhs (ts-score-path-guarded-gap (ts-score-path-next-index-form)))
                                       (rhs (ts-score-path-guarded-gap (ts-score-path-reference-index-form)))
                                       (masks nil) (proof ',proof)))
                :in-theory (union-theories '((:e ts-score-path-guarded-gap)
                                             (:e ts-score-path-next-index-form)
                                             (:e ts-score-path-reference-index-form)
                                             (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                             (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(local (defthmd ts-score-path-defined-inputs-enable-the-subtraction
  (implies (and (unsigned-byte-p 40 (svex-eval best env))
                (unsigned-byte-p 40 (svex-eval score env)))
           (equal (svex-eval (ts-score-path-defined-inputs-form best score) env) -1))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                   (width 40) (form best))
                        (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                   (width 40) (form score)))
           :in-theory (e/d (ts-score-path-defined-inputs-form svex-eval svexlist-eval svex-apply 4vec-bitand 4vec-===)
                            (s14-public-unsigned-check))
           :do-not-induct t))))

; Use the checked proposition without expanding the fitted gate equations.
(local (defthmd ts-score-path-gap-guard-permits-the-expression
  (implies (and (ts-control-live-phase-p 2 nil env)
                (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) env))
                (unsigned-byte-p 40 (svex-eval (ts-score-path-read-word-form) env)))
           (equal (svex-eval (ts-score-path-guarded-gap form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-score-path-defined-inputs-enable-the-subtraction
                                   (best (ts-score-path-best-form)) (score (ts-score-path-read-word-form)))
                        (:instance ts-control-live-phase-removes-guard
                                   (phase 2) (idle nil)
                                   (form (svex-call '?*
                                                   (list (ts-score-path-defined-inputs-form
                                                          (ts-score-path-best-form) (ts-score-path-read-word-form))
                                                         form 0))))
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-score-path-defined-inputs-form
                                           (ts-score-path-best-form) (ts-score-path-read-word-form)))))
           :in-theory (union-theories '(ts-score-path-guarded-gap (:e integerp)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-score-path-gap-equals-the-reference-index-form
  (implies (and (ts-control-live-phase-p 2 nil env)
                (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) env))
                (unsigned-byte-p 40 (svex-eval (ts-score-path-read-word-form) env)))
           (equal (svex-eval (ts-score-path-next-index-form) env)
                  (svex-eval (ts-score-path-reference-index-form) env)))
  :hints (("Goal" :use (ts-score-path-fitted-subtraction-passes-checked-comparison
                        (:instance ts-score-path-gap-guard-permits-the-expression
                                   (form (ts-score-path-next-index-form)))
                        (:instance ts-score-path-gap-guard-permits-the-expression
                                   (form (ts-score-path-reference-index-form))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-score-path-part-select-is-the-stored-difference
  (implies (integerp word)
           (equal (4vec-part-select 8 32 word) (logtail 8 (loghead 40 word))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                  2vec-p 2vec->val 2vec 4vec->upper 4vec->lower bitops::logtail-of-loghead)
                                 (loghead logtail))))))

(local (defthmd ts-score-path-subtraction-is-unsigned-word-difference
  (implies (and (integerp (svex-eval best env)) (integerp (svex-eval score env)))
           (equal (svex-eval (ts-score-path-subtraction-form best score) env)
                  (logtail 8 (loghead 40 (- (svex-eval best env) (svex-eval score env))))))
  :hints (("Goal" :in-theory (e/d (ts-score-path-subtraction-form svex-eval svexlist-eval svex-apply
                                  4vec-minus 4vec 4vec-p 2vec-p 2vec->val 2vec
                                  ts-score-path-part-select-is-the-stored-difference)
                                 (4vec-part-select loghead logtail))))))

(defthmd ts-score-path-gap-captures-the-model-index
  (implies (and (ts-control-live-phase-p 2 nil env)
                (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                (equal (svex-eval (ts-score-path-best-form) env) best)
                (equal (svex-eval (ts-score-path-read-word-form) env) score))
           (equal (svex-eval (ts-score-path-next-index-form) env)
                  (logtail 8 (loghead 40 (- best score)))))
  :hints (("Goal" :use (ts-score-path-gap-equals-the-reference-index-form
                        (:instance ts-score-path-subtraction-is-unsigned-word-difference
                                   (best (ts-score-path-best-form)) (score (ts-score-path-read-word-form))))
           :in-theory (union-theories '(ts-score-path-reference-index-form unsigned-byte-p integer-range-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-score-path-difference-key-is-not-an-input-parameter
  (not (svex-env-boundp (s14-public-register-key '("sampler" . "difference")) (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(defthmd ts-score-path-gap-index-is-observed-at-the-next-edge
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-probability-difference-var)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-score-path-next-index-form) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-score-path-difference-key-is-not-an-input-parameter
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "difference"))))
           :in-theory
           (union-theories '(ts-score-path-next-index-form ts-probability-difference-var
                             ts-probability-variable-is-its-environment-binding
                             ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                             svex-env-lookup-of-append (:e s14-public-register-key)
                             ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth)
                             (:e equal) (:e svar-p) (:e svar-fix))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-score-path-read-registers-form ()
  (svex-call 'concat
             (list 32 (ts-row-delayed-word 0 "bp_reg_sync")
                   (svex-call 'concat (list 8 (ts-row-delayed-word 1 "bp_reg_sync") 0)))))

(local (defthmd ts-score-path-word-is-the-two-read-registers
  (equal (svex-rewrite-top (ts-score-path-read-word-form))
         (svex-rewrite-top (ts-score-path-read-registers-form)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-score-path-read-word-form)
                                               (:e ts-score-path-read-registers-form)
                                               (:e svex-rewrite-top) (:e equal))
                                             (theory 'minimal-theory))))))

(defun ts-score-path-word (lo hi)
  (4vec-concat 32 lo (4vec-concat 8 hi 0)))

(defthmd ts-score-path-score-word-comes-from-the-fitted-read-registers
  (equal (svex-eval (ts-score-path-read-word-form) (ts-row-edge-env rst rx prior))
         (ts-score-path-word
          (svex-env-lookup (s14-public-register-key (ts-row-state-path 0 "bp_reg_sync")) prior)
          (svex-env-lookup (s14-public-register-key (ts-row-state-path 1 "bp_reg_sync")) prior)))
  :hints (("Goal"
           :use (ts-score-path-word-is-the-two-read-registers
                 (:instance svex-rewrite-top-correct (x (ts-score-path-read-word-form))
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance svex-rewrite-top-correct (x (ts-score-path-read-registers-form))
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-row-old-plane-word (plane 0) (name "bp_reg_sync"))
                 (:instance ts-row-old-plane-word (plane 1) (name "bp_reg_sync")))
           :in-theory (union-theories '(ts-score-path-read-registers-form ts-score-path-word
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        (:e equal) (:e integerp) (:e natp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-score-path-ram-row (row prior)
  (let ((base (* 32 row)))
    (ts-score-path-word
     (4vec-part-select base 32 (svex-env-lookup (s14-public-register-key (ts-row-state-path 0 "ram_MEM")) prior))
     (4vec-part-select base 32 (svex-env-lookup (s14-public-register-key (ts-row-state-path 1 "ram_MEM")) prior)))))

(defthmd ts-score-path-live-score-read-captures-the-addressed-ram-row
  (let ((read-env (ts-row-edge-env rst rx prior))
        (gap-env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 1 nil read-env)
                  (unsigned-byte-p 9 row) (equal (svex-eval (ts-sampler-current-row-form) read-env) row))
             (equal (svex-eval (ts-score-path-read-word-form) gap-env)
                    (ts-score-path-ram-row row prior))))
  :hints (("Goal"
           :use ((:instance ts-control-live-read-enables-both-banks-at-its-current-row
                            (env (ts-row-edge-env rst rx prior)) (phase 1))
                 (:instance ts-score-path-score-word-comes-from-the-fitted-read-registers
                            (rst next-rst) (rx next-rx) (prior (ts-row-state-after prior (list rst rx))))
                 (:instance ts-row-read-clock-captures-the-addressed-pre-edge-word (plane 0))
                 (:instance ts-row-read-clock-captures-the-addressed-pre-edge-word (plane 1)))
           :in-theory (union-theories '(ts-score-path-ram-row ts-row-state-after car-cons cdr-cons
                                        mv-nth (:e mv-nth) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(ts-control-check 1 nil (ts-control-next-row-form) (ts-sampler-current-row-form)
                  ts-score-path-score-read-preserves-row)
(ts-control-check 2 nil (ts-control-next-row-form) (ts-sampler-current-row-form)
                  ts-score-path-gap-preserves-row)
(ts-control-check 1 t (ts-row-fitted-state-form "core_busy") 0 ts-score-path-score-read-keeps-idle-core)
(ts-control-check 2 t (ts-row-fitted-state-form "core_busy") 0 ts-score-path-gap-keeps-idle-core)
(ts-control-check 1 t (ts-score-path-next-best-form) (ts-score-path-best-form)
                  ts-score-path-score-read-preserves-the-maximum)

(local (defthmd ts-score-path-maximum-key-is-not-an-input-parameter
  (not (svex-env-boundp (s14-public-register-key '("sampler" . "maximum")) (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(defthmd ts-score-path-maximum-state-at-the-next-edge
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-score-path-best-form)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-score-path-next-best-form) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-score-path-maximum-key-is-not-an-input-parameter
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "maximum"))))
           :in-theory
           (union-theories '(ts-score-path-best-form ts-score-path-next-best-form s14-public-limit-term
                             ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp)
                             ts-probability-variable-is-its-environment-binding
                             ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                             svex-env-lookup-of-append (:e s14-public-register-key)
                             ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth)
                             (:e equal) (:e svar-p) (:e svar-fix))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-score-path-live-read-and-gap-advance-with-the-same-row
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (member-equal phase '(1 2))
                  (ts-control-live-phase-p phase t before)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (ts-control-live-phase-p (+ 1 phase) t after)
                  (equal (svex-eval (ts-sampler-current-row-form) after)
                         (svex-eval (ts-sampler-current-row-form) before)))))
  :hints (("Goal"
           :use (ts-control-next-phase-is-observed-at-the-next-clock
                 ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-control-next-row-is-observed-at-the-next-clock
                 (:instance ts-control-score-read-advances-to-gap (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-gap-advances-to-lookup (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-score-read-keeps-idle-core (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-gap-keeps-idle-core (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-score-read-preserves-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-gap-preserves-row (env (ts-row-edge-env rst rx prior))))
           :cases ((equal phase 1) (equal phase 2))
           :in-theory (union-theories '(ts-control-live-phase-p ts-row-eval-of-integer
                                        (:e 4vec-concat) (:e integerp) (:e equal) (:e binary-+)
                                        member-equal (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defund ts-score-path-read-window-p (read-pins gap-pins lookup-pins prior row best score)
  (let* ((before (ts-row-edge-env (car read-pins) (cadr read-pins) prior))
         (after-read (ts-row-state-after prior read-pins))
         (after-gap (ts-row-state-after after-read gap-pins))
         (gap-env (ts-row-edge-env (car gap-pins) (cadr gap-pins) after-read))
         (lookup-env (ts-row-edge-env (car lookup-pins) (cadr lookup-pins) after-gap)))
    (and (bitp (car read-pins)) (bitp (cadr read-pins))
         (bitp (car gap-pins)) (bitp (cadr gap-pins))
         (ts-control-live-phase-p 1 t before)
         (equal (svex-eval (ts-control-cancel-form) gap-env) 0)
         (equal (svex-eval (ts-control-cancel-form) lookup-env) 0)
         (unsigned-byte-p 9 row)
         (equal (svex-eval (ts-sampler-current-row-form) before) row)
         (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
         (equal (svex-eval (ts-score-path-best-form) before) best)
         (equal (ts-score-path-ram-row row prior) score))))

(defthmd ts-score-path-addressed-score-and-maximum-supply-lookup-index
  (let* ((after-read (ts-row-state-after prior read-pins))
         (after-gap (ts-row-state-after after-read gap-pins))
         (lookup-env (ts-row-edge-env (car lookup-pins) (cadr lookup-pins) after-gap)))
    (implies (ts-score-path-read-window-p read-pins gap-pins lookup-pins prior row best score)
             (and (ts-control-live-phase-p 3 t lookup-env)
                  (equal (svex-eval (ts-sampler-current-row-form) lookup-env) row)
                  (equal (svex-eval (ts-probability-difference-var) lookup-env)
                         (logtail 8 (loghead 40 (- best score)))))))
  :hints (("Goal"
           :use ((:instance ts-score-path-live-read-and-gap-advance-with-the-same-row
                            (phase 1) (rst (car read-pins)) (rx (cadr read-pins))
                            (next-rst (car gap-pins)) (next-rx (cadr gap-pins)))
                 (:instance ts-score-path-live-read-and-gap-advance-with-the-same-row
                            (phase 2) (rst (car gap-pins)) (rx (cadr gap-pins))
                            (next-rst (car lookup-pins)) (next-rx (cadr lookup-pins))
                            (prior (ts-row-state-after prior read-pins)))
                 (:instance ts-score-path-live-score-read-captures-the-addressed-ram-row
                            (rst (car read-pins)) (rx (cadr read-pins))
                            (next-rst (car gap-pins)) (next-rx (cadr gap-pins)))
                 (:instance ts-score-path-maximum-state-at-the-next-edge
                            (rst (car read-pins)) (rx (cadr read-pins))
                            (next-rst (car gap-pins)) (next-rx (cadr gap-pins)))
                 (:instance ts-score-path-score-read-preserves-the-maximum
                            (env (ts-row-edge-env (car read-pins) (cadr read-pins) prior)))
                 (:instance ts-score-path-gap-captures-the-model-index
                            (env (ts-row-edge-env (car gap-pins) (cadr gap-pins) (ts-row-state-after prior read-pins))))
                 (:instance ts-score-path-gap-index-is-observed-at-the-next-edge
                            (rst (car gap-pins)) (rx (cadr gap-pins))
                            (next-rst (car lookup-pins)) (next-rx (cadr lookup-pins))
                            (prior (ts-row-state-after prior read-pins))))
           :in-theory (union-theories '(ts-score-path-read-window-p ts-control-live-phase-p
                                        ts-row-state-after car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-score-path-addressed-score-supplies-the-fourth-edge-mass-store
  (let* ((after-read (ts-row-state-after prior read-pins))
         (after-gap (ts-row-state-after after-read gap-pins))
         (after-lookup (ts-row-state-after after-gap lookup-pins))
         (store-env (ts-row-edge-env (car store-pins) (cadr store-pins) after-lookup))
         (mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))
    (implies (and (ts-score-path-read-window-p read-pins gap-pins lookup-pins prior row best score)
                  (bitp (car lookup-pins)) (bitp (cadr lookup-pins))
                  (equal (svex-eval (ts-control-cancel-form) store-env) 0)
                  (<= (logext 40 score) (logext 40 best))
                  (member-equal plane '(0 1)))
             (and (ts-sampler-mass-store-selected-p store-env)
                  (equal (svex-eval (ts-sampler-current-row-form) store-env) row)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store-env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store-env) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store-env)
                         (if (eql plane 0) mass 0)))))
  :hints (("Goal" :use (ts-score-path-addressed-score-and-maximum-supply-lookup-index
                        (:instance ts-control-live-lookup-writes-its-score-mass-on-the-next-clock
                                   (rst (car lookup-pins)) (rx (cadr lookup-pins))
                                   (next-rst (car store-pins)) (next-rx (cadr store-pins))
                                   (prior (ts-row-state-after (ts-row-state-after prior read-pins) gap-pins))))
           :in-theory (union-theories '(ts-score-path-read-window-p ts-row-state-after car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defund ts-score-path-later-mass-read-p (row store-pins middle read-pins before-store)
  (let* ((stored (ts-row-state-after before-store store-pins))
         (before-read (ts-row-replay (cons store-pins middle) before-store))
         (read-env (ts-row-edge-env (car read-pins) (cadr read-pins) before-read)))
    (and (bitp (car store-pins)) (bitp (cadr store-pins))
         (bitp (car read-pins)) (bitp (cadr read-pins))
         (ts-control-live-phase-p 8 nil read-env)
         (equal (svex-eval (ts-sampler-current-row-form) read-env) row)
         (ts-row-ready-writes 0 middle stored)
         (ts-row-ready-writes 1 middle stored)
         (ts-sampler-row-untouched-p 0 row middle stored)
         (ts-sampler-row-untouched-p 1 row middle stored))))

(local (defthmd ts-score-path-store-and-later-mass-read-meet-the-physical-row-windows
  (let ((store-env (ts-row-edge-env (car store-pins) (cadr store-pins) before-store)))
    (implies (and (unsigned-byte-p 9 row) (ts-sampler-mass-store-selected-p store-env)
                  (equal (svex-eval (ts-sampler-current-row-form) store-env) row)
                  (ts-score-path-later-mass-read-p row store-pins middle read-pins before-store))
             (and (ts-sampler-mass-row-window-p 0 row store-pins middle read-pins before-store)
                  (ts-sampler-mass-row-window-p 1 row store-pins middle read-pins before-store))))
  :hints (("Goal"
           :use ((:instance ts-control-live-read-enables-both-banks-at-its-current-row
                            (phase 8)
                            (env (ts-row-edge-env (car read-pins) (cadr read-pins)
                                                  (ts-row-replay (cons store-pins middle) before-store)))))
           :in-theory (union-theories '(ts-score-path-later-mass-read-p ts-sampler-mass-row-window-p
                                        ts-row-state-after car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-score-path-addressed-score-supplies-the-cumulative-scan
  (let* ((after-read (ts-row-state-after prior score-read))
         (after-gap (ts-row-state-after after-read gap-pins))
         (before-store (ts-row-state-after after-gap lookup-pins))
         (store-env (ts-row-edge-env (car store-pins) (cadr store-pins) before-store))
         (before-mass-read (ts-row-replay (cons store-pins middle) before-store))
         (after-mass-read (ts-row-state-after before-mass-read mass-read)))
    (implies (and (ts-score-path-read-window-p score-read gap-pins lookup-pins prior row best score)
                  (bitp (car lookup-pins)) (bitp (cadr lookup-pins))
                  (equal (svex-eval (ts-control-cancel-form) store-env) 0)
                  (<= (logext 40 score) (logext 40 best))
                  (ts-score-path-later-mass-read-p row store-pins middle mass-read before-store))
             (equal (svex-eval (ts-score-path-read-word-form) (ts-row-edge-env next-rst next-rx after-mass-read))
                    (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))))
  :hints (("Goal"
           :use ((:instance ts-score-path-addressed-score-and-maximum-supply-lookup-index (read-pins score-read))
                 (:instance ts-control-lookup-enables-probability-rom
                            (env (ts-row-edge-env (car lookup-pins) (cadr lookup-pins)
                                                  (ts-row-state-after (ts-row-state-after prior score-read) gap-pins))))
                 (:instance ts-score-path-addressed-score-supplies-the-fourth-edge-mass-store
                            (plane 0) (read-pins score-read))
                 (:instance ts-score-path-store-and-later-mass-read-meet-the-physical-row-windows
                            (read-pins mass-read)
                            (before-store (ts-row-state-after
                                           (ts-row-state-after (ts-row-state-after prior score-read) gap-pins)
                                           lookup-pins)))
                 (:instance ts-fitted-cumulative-scan-consumes-the-mass-from-the-earlier-lookup
                            (rst (car lookup-pins)) (rx (cadr lookup-pins))
                            (store store-pins) (gap middle) (read mass-read)
                            (prior (ts-row-state-after (ts-row-state-after prior score-read) gap-pins))))
           :in-theory (union-theories '(ts-score-path-read-window-p ts-control-live-phase-p
                                        ts-score-path-read-word-form ts-sampler-lookup-matches-scores-p
                                        ts-row-state-after car-cons cdr-cons
                                        ts-row-eval-of-integer (:e integerp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
