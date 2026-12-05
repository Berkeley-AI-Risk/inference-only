(in-package "SV")
(include-book "fitted-score-to-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-head-score-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-head-score-contact (name)
  (let* ((params (caddr (ts-machine-tables)))
         (env (acons "core_clk" 0 (s14-public-quote-env params))))
    (with-fast-alist env
      (svex-rewrite-top (svex-compose (svex-lookup name *ts-head-score-contact-table*) env)))))

(defun ts-head-score-word-bits (field bit left)
  (if (zp left) nil
    (cons (ts-head-score-contact (ts-head-score-contact-name field bit))
          (ts-head-score-word-bits field (1+ bit) (1- left)))))

(defun ts-head-score-word-form (field width)
  (svex-rewrite-top (ts-row-pack-bits (ts-head-score-word-bits field 0 width))))

(defun ts-head-score-index-form ()
  (ts-head-score-word-form "head_index" 9))

(defun ts-head-score-mac-form ()
  (ts-head-score-word-form "head_mac" 40))

; Low-to-high fields: PC, age, column, core busy, core fault, cancellation.
(defun ts-head-score-slot-form ()
  (svex-call 'concat
             (list 8 (ts-head-score-word-form "head_pc" 8)
                   (svex-call 'concat
                              (list 7 (ts-head-score-word-form "head_age" 7)
                                    (svex-call 'concat
                                               (list 8 (ts-head-score-word-form "head_column" 8)
                                                     (ts-row-pack-bits
                                                      (list (ts-control-core-busy-form)
                                                            (ts-head-score-contact "head_fault")
                                                            (ts-control-cancel-form))))))))))

(defconst *ts-head-score-slot-value* (+ 99 (ash 7 8) (ash 63 15) (ash 1 23)))

(defund ts-head-score-slot-p (env)
  (equal (svex-eval (ts-head-score-slot-form) env) *ts-head-score-slot-value*))

(defund ts-head-score-write-ready-p (env)
  (and (ts-head-score-slot-p env)
       (unsigned-byte-p 9 (svex-eval (ts-head-score-index-form) env))
       (unsigned-byte-p 40 (svex-eval (ts-head-score-mac-form) env))))

(defun ts-head-score-ready-form ()
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-head-score-slot-form) *ts-head-score-slot-value*))
                   (svex-call 'bitand
                              (list (svex-call '=== (list (s14-public-unsigned-check 9 (ts-head-score-index-form)) -1))
                                    (svex-call '=== (list (s14-public-unsigned-check 40 (ts-head-score-mac-form)) -1)))))))

(defun ts-head-score-when-ready (form)
  (svex-call '?* (list (ts-head-score-ready-form) form 0)))

(defun ts-head-score-expected-address ()
  (svex-call 'concat (list 5 0 (ts-head-score-index-form))))

(defun ts-head-score-expected-data (plane)
  (svex-call 'partsel (list (if (eql plane 0) 0 32) (if (eql plane 0) 32 8) (ts-head-score-mac-form))))

(local (defthmd ts-head-score-guard-is-true-for-defined-slot-words
  (implies (and (equal (svex-eval slot env) *ts-head-score-slot-value*)
                (unsigned-byte-p 9 (svex-eval index env))
                (unsigned-byte-p 40 (svex-eval mac env)))
           (equal (svex-eval
                   (svex-call 'bitand
                              (list (svex-call '=== (list slot *ts-head-score-slot-value*))
                                    (svex-call 'bitand
                                               (list (svex-call '=== (list (s14-public-unsigned-check 9 index) -1))
                                                     (svex-call '=== (list (s14-public-unsigned-check 40 mac) -1))))))
                   env)
                  -1))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 9) (form index))
                        (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 40) (form mac)))
           :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitand)
                            (s14-public-unsigned-check))
           :do-not-induct t))))

(local (defthmd ts-head-score-ready-selects-the-expression
  (implies (ts-head-score-write-ready-p env)
           (equal (svex-eval (ts-head-score-when-ready form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-head-score-guard-is-true-for-defined-slot-words
                                   (slot (ts-head-score-slot-form))
                                   (index (ts-head-score-index-form)) (mac (ts-head-score-mac-form)))
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-head-score-ready-form))))
           :in-theory (union-theories '(ts-head-score-write-ready-p ts-head-score-slot-p ts-head-score-ready-form
                                        ts-head-score-when-ready)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defun ts-head-score-prove-port (actual expected actual-term expected-term name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-head-score-when-ready actual))
       (rhs (ts-head-score-when-ready expected))
       (- (cw "Checking fitted head score port ~x0.~%" name))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (implies (ts-head-score-write-ready-p env)
                 (equal (svex-eval ,actual-term env) (svex-eval ,expected-term env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-head-score-when-ready ,actual-term))
                                  (rhs (ts-head-score-when-ready ,expected-term))
                                  (masks nil) (proof ',proof))
                        (:instance ts-head-score-ready-selects-the-expression (form ,actual-term))
                        (:instance ts-head-score-ready-selects-the-expression (form ,expected-term)))
                 :in-theory (union-theories '(,@(and (consp actual-term) (list (list :e (car actual-term))))
                                              ,@(and (consp expected-term) (list (list :e (car expected-term))))
                                              (:e ts-head-score-when-ready)
                                              (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                              (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not '(preprocess)
                 :do-not-induct t))))))

(defmacro ts-head-score-check (actual expected name)
  `(make-event (ts-head-score-prove-port ,actual ,expected ',actual ',expected ',name state)))

(ts-head-score-check (ts-sampler-store-score-form) 1 ts-head-score-strobe-is-the-final-head-mac-slot)
(ts-head-score-check (ts-head-score-word-form "head_score" 40) (ts-head-score-mac-form)
                     ts-head-score-wire-carries-the-final-mac-word)
(ts-head-score-check (ts-row-port-enable-form 0 t) 1 ts-head-score-slot-writes-low-bank)
(ts-head-score-check (ts-row-port-enable-form 1 t) 1 ts-head-score-slot-writes-high-bank)
(ts-head-score-check (ts-row-port-base-form 0 t) (ts-head-score-expected-address) ts-head-score-low-bank-uses-head-index)
(ts-head-score-check (ts-row-port-base-form 1 t) (ts-head-score-expected-address) ts-head-score-high-bank-uses-head-index)
(ts-head-score-check (ts-sampler-write-data-form 0) (ts-head-score-expected-data 0) ts-head-score-low-bank-carries-mac)
(ts-head-score-check (ts-sampler-write-data-form 1) (ts-head-score-expected-data 1) ts-head-score-high-bank-carries-mac)

(local (defthmd ts-head-score-address-and-data-denote-their-encoded-values
  (implies (and (unsigned-byte-p 9 index) (unsigned-byte-p 40 mac)
                (equal (svex-eval (ts-head-score-index-form) env) index)
                (equal (svex-eval (ts-head-score-mac-form) env) mac))
           (and (equal (svex-eval (ts-head-score-expected-address) env) (* 32 index))
                (equal (svex-eval (ts-head-score-expected-data 0) env) (4vec-part-select 0 32 mac))
                (equal (svex-eval (ts-head-score-expected-data 1) env) (4vec-part-select 32 8 mac))))
  :hints (("Goal" :use ((:instance ts-sampler-row-base-numerical-value (row index)))
           :in-theory (e/d (ts-head-score-expected-address ts-head-score-expected-data
                            svex-eval svexlist-eval svex-apply)
                           (ts-head-score-index-form ts-head-score-mac-form
                            4vec-concat 4vec-part-select unsigned-byte-p))
           :do-not-induct t))))

(defthmd ts-head-score-slot-writes-its-indexed-mac-word
  (implies (and (ts-head-score-slot-p env) (member-equal plane '(0 1))
                (unsigned-byte-p 9 index) (unsigned-byte-p 40 mac)
                (equal (svex-eval (ts-head-score-index-form) env) index)
                (equal (svex-eval (ts-head-score-mac-form) env) mac))
           (and (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                (equal (svex-eval (ts-head-score-word-form "head_score" 40) env) mac)
                (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 index))
                (equal (svex-eval (ts-sampler-write-data-form plane) env)
                       (if (equal plane 0) (4vec-part-select 0 32 mac) (4vec-part-select 32 8 mac)))))
  :hints (("Goal"
           :use (ts-head-score-address-and-data-denote-their-encoded-values
                 ts-head-score-strobe-is-the-final-head-mac-slot ts-head-score-wire-carries-the-final-mac-word
                 ts-head-score-slot-writes-low-bank ts-head-score-slot-writes-high-bank
                 ts-head-score-low-bank-uses-head-index ts-head-score-high-bank-uses-head-index
                 ts-head-score-low-bank-carries-mac ts-head-score-high-bank-carries-mac)
           :cases ((equal plane 0) (equal plane 1))
           :in-theory (union-theories '(ts-head-score-write-ready-p ts-row-eval-of-integer
                                        member-equal (:e member-equal) (:e integerp) (:e equal)
                                        (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-score-max-input-guard ()
  (svex-call 'bitor
             (list (svex-call '=== (list (ts-head-score-index-form) 0))
                   (svex-call '=== (list (s14-public-unsigned-check 40 (ts-score-path-best-form)) -1)))))

(defun ts-head-score-max-guarded (form)
  (ts-control-guarded 0 nil (svex-call '?* (list (ts-head-score-max-input-guard) form 0))))

(defun ts-head-score-select-max-form (index best mac)
  (let ((larger (svex-call '< (list (svex-call 'signx (list 40 best))
                                    (svex-call 'signx (list 40 mac))))))
    (svex-call '?* (list (svex-call '=== (list index 0))
                        mac (svex-call '?* (list larger mac best))))))

(defun ts-head-score-max-reference ()
  (ts-head-score-select-max-form (ts-head-score-index-form) (ts-score-path-best-form) (ts-head-score-mac-form)))

(defun ts-head-score-guarded-next-max ()
  (ts-head-score-max-guarded (ts-score-path-next-best-form)))

(defun ts-head-score-guarded-reference-max ()
  (ts-head-score-max-guarded (ts-head-score-max-reference)))

(ts-head-score-check (ts-head-score-guarded-next-max) (ts-head-score-guarded-reference-max)
                     ts-head-score-fitted-maximum-follows-the-signed-comparison)

(local (defthmd ts-head-score-max-guarded-operand-is-valid
  (implies (or (equal (svex-eval index env) 0) (unsigned-byte-p 40 (svex-eval best env)))
           (equal (svex-eval
                   (svex-call 'bitor
                              (list (svex-call '=== (list index 0))
                                    (svex-call '=== (list (s14-public-unsigned-check 40 best) -1))))
                   env)
                  -1))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                   (width 40) (form best)))
           :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitor 3vec-bitor
                            2vec-p 2vec->val 2vec 4vec bool->vec)
                            (s14-public-unsigned-check))
           :do-not-induct t))))

(local (defthmd ts-head-score-max-guard-removes-the-mux
  (implies (and (ts-control-live-phase-p 0 nil env)
                (or (equal (svex-eval (ts-head-score-index-form) env) 0)
                    (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) env))))
           (equal (svex-eval (ts-head-score-max-guarded form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-head-score-max-guarded-operand-is-valid
                                   (index (ts-head-score-index-form)) (best (ts-score-path-best-form)))
                        (:instance ts-control-live-phase-removes-guard
                                   (phase 0) (idle nil)
                                   (form (svex-call '?* (list (ts-head-score-max-input-guard) form 0))))
                        (:instance ts-sampler-svex-true-guard-selects-the-expression (guard (ts-head-score-max-input-guard))))
           :in-theory (union-theories '(ts-head-score-max-guarded ts-head-score-max-input-guard (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-score-max-expected-when-idle
  (implies (and (ts-control-live-phase-p 0 nil env) (ts-head-score-write-ready-p env)
                (or (equal (svex-eval (ts-head-score-index-form) env) 0)
                    (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) env))))
           (equal (svex-eval (ts-score-path-next-best-form) env)
                  (svex-eval (ts-head-score-max-reference) env)))
  :hints (("Goal" :use (ts-head-score-fitted-maximum-follows-the-signed-comparison
                        (:instance ts-head-score-max-guard-removes-the-mux (form (ts-score-path-next-best-form)))
                        (:instance ts-head-score-max-guard-removes-the-mux (form (ts-head-score-max-reference))))
           :in-theory (union-theories '(ts-head-score-guarded-next-max ts-head-score-guarded-reference-max)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-head-score-if-on-a-known-boolean
  (implies (or (equal (svex-eval test env) 0) (equal (svex-eval test env) -1))
           (equal (svex-eval (svex-call '?* (list test yes no)) env)
                  (if (equal (svex-eval test env) 0) (svex-eval no env) (svex-eval yes env))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*)
                                 ((tau-system)))))))

(local (defthmd ts-head-score-index-zero-test-has-a-known-result
  (equal (svex-eval (svex-call '=== (list index 0)) env)
         (if (equal (svex-eval index env) 0) -1 0))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-=== bool->vec 2vec 4vec)
                                 ((tau-system)))))))

(local (defthmd ts-head-score-signed-comparison-has-a-known-result
  (implies (and (integerp (svex-eval best env)) (integerp (svex-eval mac env)))
           (equal (svex-eval (svex-call '< (list (svex-call 'signx (list 40 best))
                                                (svex-call 'signx (list 40 mac)))) env)
                  (if (< (logext 40 (svex-eval best env)) (logext 40 (svex-eval mac env))) -1 0)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-< 4vec-sign-ext bool->vec
                                  2vec-p 2vec->val 2vec 4vec 4vec-p)
                                 (logext (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-score-select-max-denotes-signed-max-with-initialization
  (let ((i (svex-eval index env)) (old (svex-eval best env)) (new (svex-eval mac env)))
    (implies (and (integerp i) (integerp new) (or (equal i 0) (integerp old)))
             (equal (svex-eval (ts-head-score-select-max-form index best mac) env)
                    (if (or (equal i 0) (< (logext 40 old) (logext 40 new))) new old))))
  :hints (("Goal" :cases ((equal (svex-eval index env) 0)
                         (< (logext 40 (svex-eval best env)) (logext 40 (svex-eval mac env))))
           :in-theory (union-theories '(ts-head-score-select-max-form ts-head-score-if-on-a-known-boolean
                                        ts-head-score-index-zero-test-has-a-known-result
                                        ts-head-score-signed-comparison-has-a-known-result (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd ts-head-score-slot-updates-the-retained-signed-maximum
  (let ((env (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 0 nil env) (ts-head-score-slot-p env)
                  (unsigned-byte-p 9 index) (unsigned-byte-p 40 mac)
                  (equal (svex-eval (ts-head-score-index-form) env) index)
                  (equal (svex-eval (ts-head-score-mac-form) env) mac)
                  (or (equal index 0)
                      (and (unsigned-byte-p 40 best) (equal (svex-eval (ts-score-path-best-form) env) best))))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (if (or (equal index 0) (< (logext 40 best) (logext 40 mac))) mac best))))
  :hints (("Goal"
           :use (ts-score-path-maximum-state-at-the-next-edge
                 (:instance ts-head-score-max-expected-when-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-score-select-max-denotes-signed-max-with-initialization
                            (index (ts-head-score-index-form)) (best (ts-score-path-best-form))
                            (mac (ts-head-score-mac-form)) (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-score-write-ready-p ts-head-score-max-reference
                                        unsigned-byte-p integer-range-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defund ts-head-score-retained-row-p (write-pins gap read-pins prior row mac)
  (let* ((write-env (ts-row-edge-env (car write-pins) (cadr write-pins) prior))
         (stored (ts-row-state-after prior write-pins))
         (before-read (ts-row-replay (cons write-pins gap) prior))
         (read-env (ts-row-edge-env (car read-pins) (cadr read-pins) before-read)))
    (and (bitp (car write-pins)) (bitp (cadr write-pins))
         (bitp (car read-pins)) (bitp (cadr read-pins))
         (ts-head-score-slot-p write-env)
         (unsigned-byte-p 9 row) (unsigned-byte-p 40 mac)
         (equal (svex-eval (ts-head-score-index-form) write-env) row)
         (equal (svex-eval (ts-head-score-mac-form) write-env) mac)
         (ts-row-ready-writes 0 gap stored)
         (ts-row-ready-writes 1 gap stored)
         (ts-sampler-row-untouched-p 0 row gap stored)
         (ts-sampler-row-untouched-p 1 row gap stored)
         (ts-control-live-phase-p 1 nil read-env)
         (equal (svex-eval (ts-sampler-current-row-form) read-env) row))))

(local (defthmd ts-head-score-bank-slice-preserves-the-mac-bit
  (implies (and (natp bit) (< bit 40))
           (equal (4vec-part-select (ts-sampler-row-bit-offset bit) 1
                                     (if (equal (ts-sampler-row-bit-plane bit) 0)
                                         (4vec-part-select 0 32 mac) (4vec-part-select 32 8 mac)))
                  (4vec-part-select bit 1 mac)))
  :hints (("Goal" :cases ((< bit 32))
           :in-theory (e/d (ts-sampler-row-bit-offset ts-sampler-row-bit-plane
                            4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                            2vec-p 2vec->val bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                            unsigned-byte-p integer-range-p)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-head-score-retained-mac-supplies-each-live-score-read-bit
  (let* ((before-read (ts-row-replay (cons write-pins gap) prior))
         (after-read (ts-row-state-after before-read read-pins)))
    (implies (and (natp bit) (< bit 40) (ts-head-score-retained-row-p write-pins gap read-pins prior row mac))
             (equal (svex-eval (ts-sampler-cumulative-data-bit bit) (ts-row-edge-env next-rst next-rx after-read))
                    (4vec-part-select bit 1 mac))))
  :hints (("Goal"
           :use (ts-head-score-bank-slice-preserves-the-mac-bit
                 ts-sampler-cumulative-bus-bit-is-the-fitted-ram-output
                 ts-sampler-visible-row-bit-is-in-the-selected-bank
                 (:instance ts-head-score-slot-writes-its-indexed-mac-word
                            (index row) (plane (ts-sampler-row-bit-plane bit))
                            (env (ts-row-edge-env (car write-pins) (cadr write-pins) prior)))
                 (:instance ts-sampler-written-word-provides-the-data-port-lane
                            (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))
                            (env (ts-row-edge-env (car write-pins) (cadr write-pins) prior)))
                 (:instance ts-control-live-read-enables-both-banks-at-its-current-row
                            (phase 1)
                            (env (ts-row-edge-env (car read-pins) (cadr read-pins)
                                                  (ts-row-replay (cons write-pins gap) prior))))
                 (:instance ts-sampler-selected-ram-lane-reads-the-earlier-store
                            (rst (car read-pins)) (rx (cadr read-pins)) (write write-pins) (first prior)
                            (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))))
           :cases ((equal (ts-sampler-row-bit-plane bit) 0))
           :in-theory (union-theories '(ts-head-score-retained-row-p ts-row-state-after car-cons cdr-cons
                                        member-equal (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-head-score-retained-mac-provides-the-read-word-lanes
  (let* ((before-read (ts-row-replay (cons write-pins gap) prior))
         (after-read (ts-row-state-after before-read read-pins)))
    (implies (and (natp n) (natp bit) (<= (+ bit n) 40)
                  (ts-head-score-retained-row-p write-pins gap read-pins prior row mac))
             (ts-sampler-lane-list-matches-value (ts-sampler-cumulative-data-terms n bit) bit mac
                                                 (ts-row-edge-env next-rst next-rx after-read))))
  :hints (("Goal" :induct (ts-sampler-cumulative-data-terms n bit)
           :in-theory (e/d (ts-sampler-cumulative-data-terms ts-sampler-lane-list-matches-value)
                           (ts-sampler-cumulative-data-bit ts-head-score-retained-row-p
                            ts-row-state-after ts-row-replay ts-row-edge-env svex-eval))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ts-head-score-retained-mac-supplies-each-live-score-read-bit))))

(local (defthmd ts-head-score-defined-40-bit-mac-is-its-own-full-word
  (implies (unsigned-byte-p 40 mac)
           (equal (4vec-part-select 0 40 mac) mac))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                     2vec-p 2vec->val 4vec-concat unsigned-byte-p integer-range-p
                                     acl2::loghead-identity)))))

(defthmd ts-head-score-retained-mac-is-the-addressed-score-row
  (implies (ts-head-score-retained-row-p write-pins gap read-pins prior row mac)
           (equal (ts-score-path-ram-row row (ts-row-replay (cons write-pins gap) prior)) mac))
  :hints (("Goal"
           :use ((:instance ts-head-score-retained-mac-provides-the-read-word-lanes
                            (n 40) (bit 0) (next-rst 1) (next-rx 1))
                 (:instance ts-sampler-packed-lanes-are-the-corresponding-word-slice
                            (terms (ts-sampler-cumulative-data-terms 40 0)) (bit 0) (word mac)
                            (env (ts-row-edge-env 1 1
                                                   (ts-row-state-after (ts-row-replay (cons write-pins gap) prior)
                                                                       read-pins))))
                 (:instance ts-score-path-live-score-read-captures-the-addressed-ram-row
                            (rst (car read-pins)) (rx (cadr read-pins)) (next-rst 1) (next-rx 1)
                            (prior (ts-row-replay (cons write-pins gap) prior)))
                 ts-head-score-defined-40-bit-mac-is-its-own-full-word)
           :in-theory (union-theories '(ts-head-score-retained-row-p ts-score-path-read-word-form
                                        ts-sampler-cumulative-data-width-is-the-requested-width
                                        ts-row-state-after car-cons cdr-cons (:e nfix)
                                        (:e natp) (:e integerp) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
