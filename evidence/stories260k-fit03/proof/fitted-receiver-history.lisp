(in-package "SV")
(include-book "fitted-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rx-history" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun ts-rx-base (rst rx prior)
  (s14-public-base-env rst rx (caddr (ts-machine-tables)) prior))

(local (defthmd ts-rx-static-environment
  (svex-env-p (caddr (ts-machine-tables)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e svex-env-p) (:e car) (:e cdr))
                                            (theory 'minimal-theory))))))

(local (defthmd ts-rx-eval-of-unknown
  (equal (svex-eval (svex-quote (4vec-x)) env) (4vec-x))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd ts-rx-register-on-real-edge
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-env-lookup (s14-public-register-key name)
                                   (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (ts-register-equation name) (ts-rx-base rst rx prior))))
  :hints (("Goal" :use
           ((:instance s14-public-rising-form-meaning
                       (seq (car (ts-machine-tables))) (params (caddr (ts-machine-tables)))
                       (rhs (or (svex-lookup (s14-public-register-key name) (car (ts-machine-tables)))
                                (svex-quote (4vec-x))))))
           :in-theory (union-theories
             '(ts-machine-rise ts-machine-half-clock ts-register-equation ts-rx-base
               s14-public-base-env ts-rx-static-environment svex-env-lookup-of-svex-alist-eval
               ts-rx-eval-of-unknown mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
             (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-eval-limited-rx-projection
  (implies (member-equal width '(1 2 3 8))
           (equal (svex-eval (s14-public-limit-term width rhs) env)
                  (4vec-concat width (svex-eval rhs env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))

(local (defthmd ts-rx-actual-row-is-the-certified-equation
  (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 2 3 8)))
           (equal (svex-eval (s14-public-previous-term row)
                             (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                  (svex-eval (s14-public-limit-term (caddr row) (ts-register-equation (cadr row)))
                             (ts-rx-base rst rx prior))))
  :hints (("Goal"
           :use ((:instance ts-rx-register-on-real-edge (name (cadr row)))
                 (:instance s14-rx-eval-register-view-word
                            (env (mv-nth 0 (ts-machine-rise prior (list rst rx))))))
           :in-theory (union-theories
              '(ts-eval-limited-rx-projection)
              (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-rx-indexed-view-is-field-projection
  (implies (and (natp i) (< i (len fields)))
           (equal (nth i (s14-public-read-fields fields env))
                  (svex-eval (s14-public-previous-term (nth i fields)) env)))
  :hints (("Goal" :induct (nth i fields) :in-theory (enable s14-public-read-fields nth)))))

(local (defthmd ts-rx-indexed-field-has-a-supported-width
  (implies (and (natp i) (< i (len fields)) (s14-rx-view-widths-p fields))
           (member-equal (caddr (nth i fields)) '(1 2 3 8)))
  :hints (("Goal" :induct (nth i fields) :in-theory (enable s14-rx-view-widths-p nth)))))

(local (defthmd ts-rx-actual-field-is-the-certified-equation
  (implies (and (bitp rst) (bitp rx) (natp i) (< i 8))
           (equal (nth i (s14-fitted-receiver-view (mv-nth 0 (ts-machine-rise prior (list rst rx)))))
                  (svex-eval (ts-receiver-equation i) (ts-rx-base rst rx prior))))
  :hints (("Goal" :use ((:instance ts-rx-actual-row-is-the-certified-equation
                                 (row (nth i *s14-public-rx-fields*))))
           :in-theory (union-theories
             '(s14-fitted-receiver-view ts-rx-indexed-view-is-field-projection
               ts-rx-indexed-field-has-a-supported-width ts-receiver-equation
               (:e len) (:e s14-rx-view-widths-p))
             (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd ts-rx-lookup-of-binding
  (equal (svex-env-lookup key (cons (cons name word) env))
         (if (and (svar-p name) (equal (svar-fix key) name))
             (4vec-fix word)
           (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local (defthmd ts-rx-pin-lookups
  (implies (and (bitp rst) (bitp rx))
           (and (equal (svex-env-lookup "service_rst_n" (ts-rx-base rst rx prior)) rst)
                (equal (svex-env-lookup "uart_rx_d" (ts-rx-base rst rx prior)) rx)))
  :hints (("Goal" :in-theory (union-theories
             '(ts-rx-base s14-public-base-env ts-rx-lookup-of-binding bitp
               (:e svar-fix) (:e svar-p) (:e equal) (:e 4vec-fix))
             (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-rx-substitution-evaluation
  (equal (svex-alist-eval (s14-public-rx-subst) env)
         (let ((rst (svex-env-lookup "service_rst_n" env))
               (pin (svex-env-lookup "uart_rx_d" env)))
           (append (list (cons "clk" 1) (s14-old-pin "clk" 0) (cons "rst_n" rst)
                         (s14-old-pin "rst_n" rst) (s14-old-pin "serial_i" pin))
                   (s14-field-env *s14-rx-fields*
                                  (s14-public-read-fields *s14-public-rx-fields* env)))))
  :hints (("Goal" :in-theory (e/d (s14-public-rx-subst s14-public-rtl-prior-evaluation
              s14-old-pin s14-field-env s14-public-read-fields s14-public-previous-term
              s14-public-limit-term s14-public-register-key svex-alist-eval svex-eval)
             (s14-public-rtl-prior-fields s14-public-source-fields svex-env-lookup))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rx-eval-word
  (implies (and (natp i) (< i (len terms)))
           (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
  :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))

(local (defthmd ts-rx-equation-reference-value
  (implies (and (bitp rst) (bitp rx) (natp i) (< i 8))
           (equal (svex-eval (s14-public-rx-expected-term i) (ts-rx-base rst rx prior))
                  (nth i (s14-rx-next (s14-fitted-receiver-view (ts-rx-base rst rx prior)) rx rst))))
  :hints (("Goal" :in-theory (union-theories
             '(s14-public-rx-expected-term s14-rx-next s14-fitted-receiver-view ts-rx-substitution-evaluation
               ts-rx-pin-lookups svex-rewrite-top-correct svex-eval-of-svex-subst ts-rx-eval-word (:e len))
             (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rx-base-keeps-receiver-view
  (equal (s14-fitted-receiver-view (ts-rx-base rst rx prior)) (s14-fitted-receiver-view prior))
  :hints (("Goal" :in-theory (union-theories
             '(s14-fitted-receiver-view s14-public-read-fields s14-rx-eval-register-view-word
               ts-rx-base s14-public-base-env ts-rx-lookup-of-binding svex-env-lookup-of-append
               (:e s14-public-register-key) (:e svar-fix) (:e svar-p) (:e equal)
               (:e ts-machine-tables) (:e svex-env-boundp) (:e car) (:e cdr)
               member-equal (:e member-equal) car-cons cdr-cons endp)
             (theory 'minimal-theory))))))

(local (defthmd ts-rx-typed-view-implies-integer-fields
  (implies (s14-rxp (s14-fitted-receiver-view prior))
           (integer-listp (s14-fitted-receiver-view prior)))
  :hints (("Goal" :in-theory (enable s14-rxp s14-rx-widths s14-canonical-rx)))))

(local (defthmd ts-rx-base-view-has-integer-fields
  (implies (s14-rxp (s14-fitted-receiver-view prior))
           (integer-listp (s14-public-read-fields *s14-public-rx-fields*
                                                  (ts-rx-base rst rx prior))))
  :hints (("Goal"
           :use (ts-rx-base-keeps-receiver-view ts-rx-typed-view-implies-integer-fields)
           :in-theory (union-theories '(s14-fitted-receiver-view)
                                      (theory 'minimal-theory))))))

(local (defthmd ts-rx-typed-fields-justify-masks
  (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior)))
           (svex-env-boolmasks-ok (ts-rx-base rst rx prior) *s14-receiver-state-masks*))
  :hints (("Goal"
           :use ((:instance svex-env-check-boolmasks-correct
                            (boolmasks *s14-receiver-state-masks*) (env (ts-rx-base rst rx prior)))
                 (:instance s14-public-rx-view-implies-register-masks-check
                            (rows *s14-public-rx-fields*) (env (ts-rx-base rst rx prior)))
                 ts-rx-base-view-has-integer-fields)
           :in-theory (union-theories
              '(svex-env-check-boolmasks 4vec-boolmaskp ts-rx-pin-lookups s14-public-width-masks
                (:e s14-rx-view-widths-p) (:e svar-fix) (:e svar-p) (:e equal) bitp 4vec-fix 4vec-p
                (:e svar-boolmasks-p) (:e s14-public-register-key) (:e ash) (:e binary-+)
                (:e 4vec->upper) (:e 4vec->lower) (:e logand) (:e logxor)
                acons car-cons cdr-cons endp)
              (theory 'minimal-theory))))))

(defthmd ts-receiver-one-clock-matches-the-reference-state
  (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior)))
           (let ((next (s14-fitted-receiver-view (mv-nth 0 (ts-machine-rise prior (list rst rx))))))
             (equal next (s14-rx-next (s14-fitted-receiver-view prior) rx rst))))
  :hints (("Goal" :use (ts-rx-typed-fields-justify-masks
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 0))
                    (:instance ts-fitted-rx-mode-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 0))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 1))
                    (:instance ts-fitted-rx-counter-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 1))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 2))
                    (:instance ts-fitted-rx-bit-index-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 2))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 3))
                    (:instance ts-fitted-rx-shift-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 3))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 4))
                    (:instance ts-fitted-rx-meta-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 4))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 5))
                    (:instance ts-fitted-rx-sync-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 5))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 6))
                    (:instance ts-fitted-rx-valid-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 6))
                    (:instance ts-rx-actual-field-is-the-certified-equation (i 7))
                    (:instance ts-fitted-rx-byte-transition (env (ts-rx-base rst rx prior)))
                    (:instance ts-rx-equation-reference-value (i 7))
                    )
           :in-theory (union-theories
              '(ts-rx-base-keeps-receiver-view s14-fitted-receiver-view s14-public-read-fields
                s14-rx-next svexlist-eval nth (:e nth) car-cons cdr-cons (:e car) (:e cdr) (:e zp)
                (:e natp) (:e svex-kind) (:e binary-+))
              (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-receiver-clock-preserves-typing-and-emits-reference-state
  (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior)))
           (let* ((before (s14-fitted-receiver-view prior))
                  (after (s14-fitted-receiver-view (mv-nth 0 (ts-machine-rise prior (list rst rx))))))
             (and (s14-rxp after)
                  (equal (s14-rx-decode after)
                         (if (equal rst 0) (acl2::tp-rx-reset)
                           (acl2::tp-rx rx (s14-rx-decode before)))))))
  :hints (("Goal" :use (ts-receiver-one-clock-matches-the-reference-state
                        (:instance s14-rx-step-correspondence
                                   (s (s14-fitted-receiver-view prior)) (pin rx) (reset rst)))
           :in-theory (theory 'minimal-theory))))

(defun ts-receiver-history (samples prior)
  (if (endp samples) nil
    (b* (((mv next & &) (ts-machine-rise prior (car samples))))
      (cons (s14-rx-decode (s14-fitted-receiver-view next))
            (ts-receiver-history (cdr samples) next)))))

(local (defthmd ts-rx-two-pin-sample-is-canonical
  (implies (and (true-listp pins) (equal (len pins) 2))
           (equal (list (car pins) (cadr pins)) pins))
  :hints (("Goal" :expand ((len pins) (len (cdr pins)))
           :in-theory (enable true-listp)))))

(defthmd ts-fitted-receiver-matches-every-finite-serial-input-history
  (implies (and (acl2::tp-pins-p samples) (s14-rxp (s14-fitted-receiver-view prior)))
           (equal (ts-receiver-history samples prior)
                  (s14-m1-rx-history samples (s14-rx-decode (s14-fitted-receiver-view prior)))))
  :hints (("Goal" :induct (ts-receiver-history samples prior)
           :in-theory (union-theories
                       '(ts-receiver-history s14-m1-rx-history acl2::tp-pins-p
                         endp car-cons cdr-cons)
                       (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance ts-receiver-clock-preserves-typing-and-emits-reference-state
                            (rst (caar samples)) (rx (cadar samples)))
                 (:instance ts-rx-two-pin-sample-is-canonical (pins (car samples)))))))
