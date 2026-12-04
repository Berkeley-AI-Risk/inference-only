(in-package "SV")
(include-book "native-reached-arithmetic-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-writeback-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (defthmd s14-reached-iterative-read-field-at-sampled-clock
  (implies (and (natp (caddr field))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "service_rst_n"))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "uart_rx_d"))
                (not (svex-env-boundp (s14-public-register-key (cadr field)) (cadddr (s14-machine-tables)))))
    (equal (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior))
           (s14-scratch-base-register-word field prior)))
  :hints (("Goal" :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field (rst 1)))
    :in-theory (union-theories '(s14-scratch-base-register-word) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defun s14-reached-iterative-runtime-fields-p (fields)
  (if (endp fields) t
    (let ((key (s14-public-register-key (cadar fields))))
      (and (natp (caddar fields)) (not (equal (svar-fix key) "service_rst_n"))
           (not (equal (svar-fix key) "uart_rx_d"))
           (not (svex-env-boundp key (cadddr (s14-machine-tables))))
           (s14-reached-iterative-runtime-fields-p (cdr fields)))))))

(local (defthmd s14-reached-iterative-fields-are-delayed-cells
  (implies (booleanp rootp)
    (s14-reached-iterative-runtime-fields-p (s14-iterative-writeback-fields rootp)))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(booleanp (:e s14-reached-iterative-runtime-fields-p)
              (:e s14-iterative-writeback-fields)) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-iterative-known-test-list-matches-binary-record
  (implies (and (s14-reached-iterative-runtime-fields-p fields)
                (integer-listp (s14-read-prior-arithmetic-fields fields prior)))
    (s14-reached-arithmetic-tests-pass-p
       (s14-arithmetic-prior-known-terms fields) (s14-public-native-base 1 rx prior)))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) s14-reached-iterative-runtime-fields-p
       s14-reached-iterative-read-field-at-sampled-clock s14-read-prior-arithmetic-fields
       s14-arithmetic-prior-known-terms s14-reached-arithmetic-tests-pass-p
       s14-arithmetic-eval-known-word integer-listp endp car-cons cdr-cons)
      (theory 'minimal-theory))))))

(defthmd s14-reached-iterative-status-and-result-read-the-record
  (let* ((fields (s14-iterative-writeback-fields rootp))
         (view (s14-iterative-prior-register-view rootp prior))
         (env (s14-public-native-base 1 rx prior))
         (valid (if rootp 5 8))
         (result (if rootp 6 9)))
    (implies (booleanp rootp)
      (and (equal (svex-eval (s14-public-previous-term (car fields)) env) (nth 0 view))
           (equal (svex-eval (s14-public-previous-term (nth valid fields)) env) (s14-iterative-valid-view rootp prior))
           (equal (svex-eval (s14-public-previous-term (nth result fields)) env) (s14-iterative-result-view rootp prior))
           (equal (s14-iterative-valid-view rootp prior) (nth valid view))
           (equal (s14-iterative-result-view rootp prior) (nth result view)))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(s14-iterative-valid-view s14-iterative-result-view
       s14-iterative-prior-register-view s14-iterative-writeback-result-field
       s14-reached-iterative-read-field-at-sampled-clock s14-read-prior-arithmetic-fields
       (:e s14-iterative-writeback-fields) (:e s14-public-register-key) (:e svex-env-boundp)
       (:e s14-machine-tables) (:e svar-fix) (:e endp) (:e natp) (:e nth) (:e equal)
       nth (:e zp) (:e binary-+) booleanp car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t)))

(local (defthmd s14-reached-iterative-known-tick-words
  (implies (and (booleanp rootp) (integer-listp (s14-iterative-prior-register-view rootp prior)))
    (s14-reached-arithmetic-tests-pass-p
       (s14-arithmetic-prior-known-terms (s14-iterative-writeback-fields rootp))
       (s14-public-native-base 1 rx prior)))
  :hints (("Goal" :use (s14-reached-iterative-fields-are-delayed-cells
    (:instance s14-reached-iterative-known-test-list-matches-binary-record
               (fields (s14-iterative-writeback-fields rootp))))
    :in-theory (union-theories '(s14-iterative-prior-register-view) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-arithmetic-eval-signed-comparison
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (svex-call '< (list a b)) env)
           (if (< (svex-eval a env) (svex-eval b env)) -1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-<
     2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower bool->vec)))))

(local (defthmd s14-reached-iterative-width-passes-the-request-pin-test
  (let ((x (svex-eval (s14-iterative-request-numerator) env))
        (d (svex-eval (s14-iterative-request-denominator) env)))
    (implies (and (booleanp rootp) (unsigned-byte-p (if rootp 45 64) x)
                  (or rootp (and (unsigned-byte-p 64 d) (posp d))))
      (equal (svex-eval (s14-iterative-request-is-within-width rootp) env) 1)))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(s14-iterative-request-is-within-width s14-arithmetic-and
       s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word s14-reached-arithmetic-eval-and
       s14-reached-arithmetic-eval-signed-comparison s14-reached-arithmetic-eval-integer
       (:e ash) (:e expt) (:e svex-kind) (:e svex-quote->val) (:e bitp) (:e equal)
       natp booleanp unsigned-byte-p integer-range-p posp car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t))))

(defun s14-reached-iterative-idle-p (rootp prior)
  (and (equal (nth 0 (s14-iterative-prior-register-view rootp prior)) 0)
       (equal (s14-iterative-valid-view rootp prior) 0)))

(defun s14-reached-iterative-held-p (rootp prior)
  (and (equal (nth 0 (s14-iterative-prior-register-view rootp prior)) 0)
       (equal (s14-iterative-valid-view rootp prior) 1)
       (integerp (s14-iterative-result-view rootp prior))))

(defthmd s14-reached-iterative-phase-guard-from-cursor-and-local-words
  (let* ((env (s14-public-native-base 1 rx prior))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (svex-eval (s14-iterative-request-denominator) env))
         (rootp (s14-iterative-root-site-p pc))
         (view (s14-iterative-prior-register-view rootp prior))
         (finish (if rootp 26 67)))
    (implies (and (natp age) (natp pc)
                  (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
                  (m5d-vg-uncancelled prior rx)
                  (case phase
                    (:launch (and (equal age 2) (s14-reached-iterative-idle-p rootp prior)
                                  (unsigned-byte-p (if rootp 45 64) x)
                                  (or rootp (and (unsigned-byte-p 64 d) (posp d)))))
                    (:tick (and (< 2 age) (< age finish)
                                (equal (nth 0 view) 1) (equal (s14-iterative-valid-view rootp prior) 0)
                                (integer-listp view)))
                    (:hold (and (<= finish age) (< age 127)
                                (s14-reached-iterative-held-p rootp prior)))
                    (otherwise nil)))
      (equal (svex-eval (s14-iterative-writeback-guard pc rootp phase) env) 1)))
  :hints (("Goal" :cases ((equal phase :launch) (equal phase :tick) (equal phase :hold)
                            (s14-iterative-root-site-p pc))
    :use ((:instance s14-reached-arithmetic-controls-read-the-prior-cursor-and-real-pins (rst 1))
          (:instance s14-reached-iterative-status-and-result-read-the-record (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-known-tick-words (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-width-passes-the-request-pin-test
                     (rootp (s14-iterative-root-site-p pc)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(m5d-vg-uncancelled s14-iterative-root-site-p
       s14-iterative-writeback-guard s14-iterative-live-pc-guard s14-iterative-field-is
       s14-iterative-lookup-result-known s14-iterative-writeback-result-field
       s14-reached-iterative-idle-p s14-reached-iterative-held-p
       s14-reached-arithmetic-successful-tests-enable-the-guard s14-reached-arithmetic-tests-pass-p
       s14-reached-arithmetic-eval-signed-comparison s14-arithmetic-eval-case-equal
       s14-arithmetic-eval-known-word s14-reached-arithmetic-eval-integer
       s14-reached-arithmetic-eval-and s14-arithmetic-and
       natp booleanp nth (:e zp) (:e bitp) (:e equal) (:e not) (:e binary-+)
       (:e s14-iterative-writeback-fields) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s14-reached-iterative-unlisted-key-does-not-change-the-phase-words
  (implies (not (member-equal key fields))
    (equal (s14-iterative-phase-word-list fields (cons (cons key value) terms) env)
           (s14-iterative-phase-word-list fields terms env)))
  :hints (("Goal" :induct (len fields)
    :in-theory (enable s14-iterative-phase-word-list member-equal assoc-equal)))))

(local (defthmd s14-reached-iterative-phase-word-list-is-the-paired-expression-list
  (implies (and (no-duplicatesp-equal fields) (equal (len fields) (len values)))
    (equal (s14-iterative-phase-word-list fields (pairlis$ fields values) env)
           (svexlist-eval values env)))
  :hints (("Goal" :induct (pairlis$ fields values)
    :in-theory (e/d (s14-iterative-phase-word-list s14-reached-iterative-unlisted-key-does-not-change-the-phase-words
                    pairlis$ assoc-equal svexlist-eval)
                   (svex-eval))))))

(local (fgl::def-fgl-thm s14-reached-iterative-launch-sign-and-wrapped-magnitude
  (implies (unsigned-byte-p 64 x)
    (equal (loghead 64 (if (< (logext 64 x) 0) (- x) x)) (s14-div-magnitude x)))
  :rule-classes (:rewrite)))

(local (defthmd s14-reached-iterative-evaluate-unsigned-piece
  (implies (and (natp width) (integerp (svex-eval term env)))
    (equal (svex-eval (s14-public-limit-term width term) env)
           (loghead width (svex-eval term env))))
  :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
      svex-kind svex-quote->val 4vec-concat 4vec 4vec->upper 4vec->lower
      2vec-p 2vec->val bitops::logapp-of-j-0) (loghead))))))

(local (defthmd s14-reached-iterative-binary-launch-operation-evals
  (and (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'signx (list 64 x)) env) (logext 64 (svex-eval x env))))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call '< (list x 0)) env) (if (< (svex-eval x env) 0) -1 0)))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'b- (list 0 x)) env) (- (svex-eval x env)))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-<
      4vec-minus 2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower bool->vec)
      (logext))))))

(local (defthmd s14-reached-iterative-reference-zero-digit-has-the-launched-fields
  (implies (and (booleanp rootp) (unsigned-byte-p (if rootp 45 64) x)
                (or rootp (and (unsigned-byte-p 64 d) (posp d))))
    (equal (s14-iterative-reference-view rootp 0 x d)
           (if rootp (list 1 0 x 0 0 0 0)
             (list 1 0 (if (logbitp 63 x) 1 0) 0 d (s14-div-magnitude x) 0 0 0 0 0))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (e/d (s14-iterative-reference-view s14-iterative-retain-native-registers
      s14-root-slot-state s14-div-slot-state s14-root-digits s14-div-digits s14-root-work s14-div-work
      acl2::loghead-identity) (s14-div-magnitude loghead logext unsigned-byte-p))
    :do-not-induct t))))

(local (defthmd s14-reached-iterative-binary-launch-arguments-stay-numeric
  (and (implies (unsigned-byte-p 45 x) (and (integerp x) (equal (loghead 46 x) x)))
       (implies (unsigned-byte-p 64 x) (integerp x))
       (integerp (logext 64 x))
       (implies (integerp x) (integerp (- x))))))

(local (defthmd s14-reached-iterative-expected-launch-state-has-the-reference-words
  (let ((x (svex-eval (s14-iterative-request-numerator) env))
        (d (svex-eval (s14-iterative-request-denominator) env)))
    (implies (and (booleanp rootp) (unsigned-byte-p (if rootp 45 64) x)
                  (or rootp (and (unsigned-byte-p 64 d) (posp d))))
      (equal (svexlist-eval (s14-iterative-expected-launch-state rootp) env)
             (s14-iterative-reference-view rootp 0 x d))))
  :hints (("Goal" :cases ((equal rootp t)
                            (< (logext 64 (svex-eval (s14-iterative-request-numerator) env)) 0))
    :use ((:instance s14-div-sign-and-magnitude
             (x (svex-eval (s14-iterative-request-numerator) env)))
          (:instance s14-reached-iterative-launch-sign-and-wrapped-magnitude
             (x (svex-eval (s14-iterative-request-numerator) env))))
    :in-theory (union-theories '(s14-reached-iterative-reference-zero-digit-has-the-launched-fields
      s14-iterative-expected-launch-state s14-reached-iterative-evaluate-unsigned-piece
      s14-reached-iterative-binary-launch-operation-evals s14-arithmetic-eval-case-equal s14-arithmetic-eval-case-select
      s14-reached-iterative-binary-launch-arguments-stay-numeric svexlist-eval svexlist-eval-of-cons
      svex-eval-of-quoted booleanp bitp posp (:e natp) (:e equal) (:e integerp)
      (:e svex-kind) (:e svex-quote->val) (:e endp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-iterative-request-launched-onto-the-original-digit-zero
  (let* ((env (s14-public-native-base 1 rx prior))
         (rootp (s14-iterative-root-site-p pc))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (svex-eval (s14-iterative-request-denominator) env)))
    (implies (and (bitp rx) (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (unsigned-byte-p (if rootp 45 64) x)
                  (or rootp (and (unsigned-byte-p 64 d) (posp d)))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1))
      (equal (s14-iterative-prior-register-view rootp (s14-public-native-high prior 1 rx))
             (s14-iterative-reference-view rootp 0 x d))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use ((:instance s14-iterative-launch-and-tick-read-every-named-register (phase :launch))
          (:instance s14-reached-iterative-expected-launch-state-has-the-reference-words
              (rootp (s14-iterative-root-site-p pc)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-iterative-writeback-terms
      s14-reached-iterative-phase-word-list-is-the-paired-expression-list
      s14-reached-iterative-expected-launch-state-has-the-reference-words s14-iterative-expected-launch-state
      (:e s14-iterative-writeback-fields) (:e no-duplicatesp-equal) len (:e len) (:e endp)
      car-cons cdr-cons booleanp s14-iterative-root-site-p (:e equal) (:e member-equal))
      (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-iterative-word-widths-give-integer-values
  (implies (unsigned-byte-p width value) (integerp value))
  :rule-classes :forward-chaining))

(local (defthmd s14-reached-iterative-divider-magnitude-fits
  (unsigned-byte-p 64 (s14-div-magnitude x))
  :hints (("Goal" :in-theory (enable s14-div-magnitude)))))

(local (defthmd s14-reached-iterative-divider-response-is-binary
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (unsigned-byte-p 64 (s14-div-signed-result x d digits)))
  :hints (("Goal" :in-theory (enable s14-div-signed-result acl2::rmq-div-rounded)))))

(local (defthmd s14-reached-iterative-reference-record-qualifies-the-current-digit
  (let* ((digits (if rootp 23 64))
         (record (s14-iterative-reference-view rootp index x d)))
    (implies (and (booleanp rootp) (natp index) (<= index digits)
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d))
      (and (equal (nth 0 record) (if (< index digits) 1 0))
           (equal (nth (if rootp 5 8) record) (if (< index digits) 0 1))
           (integer-listp record))))
  :hints (("Goal" :cases ((equal rootp t) (equal index 23) (equal index 64))
    :use ((:instance s14-root-history-fits-the-native-registers-at-every-digit (i index) (rad x))
          (:instance s14-divider-reached-quotient-and-remainder-widths-include-divisor-zero
                      (i index) (m (s14-div-magnitude x))))
    :in-theory (e/d (s14-iterative-reference-view s14-iterative-retain-native-registers
                     s14-root-slot-state s14-div-slot-state s14-root-work s14-div-work
                     s14-root-answer s14-div-answer s14-reached-iterative-divider-magnitude-fits
                     s14-reached-iterative-word-widths-give-integer-values
                     s14-reached-iterative-divider-response-is-binary integer-listp)
                    (s14-root-digits s14-div-digits s14-div-magnitude s14-div-sign-and-magnitude
                     s14-div-signed-result loghead unsigned-byte-p))
    :do-not-induct t))))

(local (defthmd s14-reached-iterative-root-record-ignores-the-second-input
  (equal (s14-iterative-reference-view t index x d) (s14-iterative-reference-view t index x 0))
  :hints (("Goal" :in-theory (union-theories '(s14-iterative-reference-view) (theory 'minimal-theory))))))

(local (defthmd s14-reached-old-terms-agree
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))

(local (defthmd s14-reached-nth-of-expressions
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd s14-reached-decoded-environment
 (equal (svex-alist-eval (m5d-vg-decoder-bindings) env)
        (list (cons "pc" (nth 2 (m5d-vg-cursor-view env))) (cons "pos" (nth 8 (m5d-vg-cursor-view env)))))
 :hints (("Goal"
  :use ((:instance s14-reached-old-terms-agree (rows *m5d-vg-cursor-fields*)))
  :in-theory (union-theories '(m5d-vg-decoder-bindings m5d-vg-cursor-view svex-alist-eval s14-reached-nth-of-expressions
                   s14-reached-old-terms-agree (:e len) (:e m5d-vg-prior-terms) (:e natp) (:e <)
                   car-cons cdr-cons (:e svar-p) (:e svex-alist-eval) (:e svar-fix)) (theory 'minimal-theory))
  :do-not-induct t))))
(local (defthmd s14-reached-decoded-physical-prior
 (equal (svexlist-eval (m5d-vg-decoder) env)
        (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env))))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-decoder svexlist-eval-of-svexlist-subst
                                  s14-reached-decoded-environment s14-progress-decode) (theory 'minimal-theory))))))

(local (defthmd s14-reached-decode-term-at-index
 (implies (and (natp i) (< i 7))
  (equal (svex-eval (nth i (m5d-vg-decoder)) env)
         (nth i (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env))))))
 :hints (("Goal" :use ((:instance s14-reached-nth-of-expressions (terms (m5d-vg-decoder))) s14-reached-decoded-physical-prior)
     :in-theory (union-theories '((:e len) (:e m5d-vg-decoder)) (theory 'minimal-theory))))))
(local (defthmd s14-reached-nth-zero-is-the-first-word
  (equal (nth 0 words) (car words))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s14-reached-cursor-operation-code-is-the-real-decode
  (equal (svex-eval (car (m5d-vg-decoder)) (s14-public-native-base 1 rx prior))
         (car (s14-progress-decode (nth 2 (m5d-vg-cursor-view prior))
                                   (nth 8 (m5d-vg-cursor-view prior)))))
  :hints (("Goal"
    :use ((:instance s14-reached-decode-term-at-index (i 0) (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1)))
    :in-theory (union-theories '(s14-reached-nth-zero-is-the-first-word (:e zp) (:e natp) (:e <)) (theory 'minimal-theory))
    :do-not-induct t)))

(local (defun s14-reached-iterative-opcodes-agree (pcs pos)
  (if (endp pcs) t
    (and (equal (car (s14-progress-decode (car pcs) pos))
                (if (s14-iterative-root-site-p (car pcs)) 11 9))
         (s14-reached-iterative-opcodes-agree (cdr pcs) pos)))))

(local (defun s14-reached-iterative-opcodes-check-positions (positions)
  (if (zp positions) t
    (and (s14-reached-iterative-opcodes-check-positions (1- positions))
         (s14-reached-iterative-opcodes-agree (append *s14-root-sites* *s14-div-sites*)
                                             (1- positions))))))

(local (defthmd s14-reached-iterative-checked-position-selects-the-decode-row
  (implies (and (natp pos) (natp positions) (< pos positions)
                (s14-reached-iterative-opcodes-check-positions positions))
    (s14-reached-iterative-opcodes-agree (append *s14-root-sites* *s14-div-sites*) pos))
  :hints (("Goal" :induct (s14-reached-iterative-opcodes-check-positions positions)
    :in-theory (e/d (s14-reached-iterative-opcodes-check-positions)
                    (s14-reached-iterative-opcodes-agree s14-progress-decode member-equal
                     acl2::member-of-cons))))))

(local (defthmd s14-reached-iterative-decode-row-selects-the-current-operation
  (implies (and (member-equal pc pcs) (s14-reached-iterative-opcodes-agree pcs pos))
    (equal (car (s14-progress-decode pc pos)) (if (s14-iterative-root-site-p pc) 11 9)))
  :hints (("Goal" :induct (len pcs)
    :in-theory (e/d (member-equal s14-reached-iterative-opcodes-agree)
                    (s14-iterative-root-site-p s14-progress-decode))))))

(local (defthmd s14-reached-iterative-program-pc-selects-root-or-divider
  (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                (natp pos) (< pos 128))
    (equal (car (s14-progress-decode pc pos)) (if (s14-iterative-root-site-p pc) 11 9)))
  :hints (("Goal"
    :use ((:instance s14-reached-iterative-checked-position-selects-the-decode-row (positions 128))
          (:instance s14-reached-iterative-decode-row-selects-the-current-operation
                     (pcs (append *s14-root-sites* *s14-div-sites*))))
    :in-theory (union-theories '((:e s14-reached-iterative-opcodes-check-positions)
       (:e natp) (:e append)) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-reached-iterative-cursor-domain-selects-a-128-clock-slot
  (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (and (natp pc) (natp age) (< age 128) (natp pos) (< pos 128)
         (equal (acl2::m5d-pc-slot pc ell pos) 128)
         (equal (car (s14-progress-decode pc pos)) (if (s14-iterative-root-site-p pc) 11 9))))
  :hints (("Goal"
    :use (m5d-running-hardware-has-the-source-coordinate s14-reached-iterative-program-pc-selects-root-or-divider)
    :in-theory (union-theories '(s14-progress-domain m5d-clock-signals-p unsigned-byte-p
       integer-range-p natp nth (:e zp) (:e expt) (:e equal) (:e binary-+) member-equal
       car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd s14-reached-cursor-status-terms-are-the-iterative-prior-flags
  (let ((fields (s14-iterative-writeback-fields rootp)))
    (implies (booleanp rootp)
      (and (equal (m5d-vg-status-bit (if rootp "busy_q_0" "busy_q"))
                  (s14-public-previous-term (car fields)))
           (equal (m5d-vg-status-bit (if rootp "root_valid" "div_valid"))
                  (s14-public-previous-term (nth (if rootp 5 8) fields))))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(booleanp (:e equal) (:e m5d-vg-status-bit)
       (:e s14-public-previous-term) (:e s14-iterative-writeback-fields) (:e nth) (:e car))
      (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-cursor-equal-values
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                                    4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd s14-reached-prior-term-at-index
 (implies (and (natp i) (< i 10))
  (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance s14-reached-nth-of-expressions (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (:instance s14-reached-old-terms-agree (rows *m5d-vg-cursor-fields*)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms)) (theory 'minimal-theory))))))
(local (defthmd s14-reached-evaluate-fitted-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-reached-evaluate-fitted-implication
  (equal (svex-eval (m5d-vg-imp a b) env)
         (4vec-? (svex-eval a env) (svex-eval b env) 1))
  :hints (("Goal" :in-theory (enable m5d-vg-imp svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-reached-fitted-implication-follows-its-binary-test
  (and (equal (4vec-? 0 value 1) 1)
       (equal (4vec-? 1 (svex-eval term env) 1) (svex-eval term env)))
  :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))

(local (defthmd s14-reached-aligned-cursor-has-selected-instruction-age-and-position
  (implies (equal cursor (list 1 0 pc age i j k ell pos limit))
    (and (equal (nth 2 cursor) pc)
         (equal (nth 3 cursor) age)
         (equal (nth 8 cursor) pos)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s14-reached-iterative-cursor-health-before-retirement
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (natp age) (< age 127)
                  (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
                  (equal (car (s14-progress-decode pc pos)) (if rootp 11 9))
                  (implies (equal age 2) (s14-reached-iterative-idle-p rootp prior)))
      (m5d-vg-healthy-contacts prior rx)))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc) (equal age 2))
    :use ((:instance s14-reached-aligned-cursor-has-selected-instruction-age-and-position
                     (cursor (m5d-vg-cursor-view prior)))
          (:instance s14-reached-prior-term-at-index (i 3) (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
          s14-reached-cursor-operation-code-is-the-real-decode
          (:instance s14-reached-cursor-status-terms-are-the-iterative-prior-flags (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-status-and-result-read-the-record (rootp (s14-iterative-root-site-p pc))))
    :in-theory (union-theories '(m5d-vg-healthy-contacts m5d-vg-arithmetic-healthy m5d-vg-all
          s14-reached-cursor-equal-values
          s14-reached-evaluate-fitted-implication s14-reached-evaluate-fitted-bitand
          s14-reached-fitted-implication-follows-its-binary-test
          (:e 4vec-bitand) (:e 4vec-?) (:e integerp) s14-reached-nth-zero-is-the-first-word
          s14-reached-arithmetic-eval-integer s14-reached-iterative-idle-p
          s14-iterative-root-site-p booleanp (:e nth) (:e zp) (:e bitp) (:e natp) (:e <) (:e equal) (:e binary-+)
          (:e m5d-vg-prior-terms) (:e s14-iterative-writeback-fields)
          (:e s14-public-previous-term) (:e m5d-vg-status-bit)
          car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-reached-iterative-tick-state-p (pc index x d i j k ell pos limit prior)
  (let ((cursor (list 1 0 pc (+ 3 index) i j k ell pos limit))
        (rootp (s14-iterative-root-site-p pc)))
    (and (equal (m5d-vg-cursor-view prior) cursor)
         (s14-progress-domain cursor)
         (equal (s14-iterative-prior-register-view rootp prior)
                (s14-iterative-reference-view rootp index x d)))))

(defund s14-reached-iterative-hold-state-p (pc age i j k ell pos limit prior)
  (let ((cursor (list 1 0 pc age i j k ell pos limit)))
    (and (equal (m5d-vg-cursor-view prior) cursor)
         (s14-progress-domain cursor)
         (s14-reached-iterative-held-p (s14-iterative-root-site-p pc) prior))))

(local (defthmd s14-reached-iterative-tick-state-qualifies-its-current-clock
  (let ((rootp (s14-iterative-root-site-p pc)) (age (+ 3 index)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp index) (< index (if rootp 23 64))
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (s14-reached-iterative-tick-state-p pc index x d i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (and (s14-iterative-phase-window-p pc rootp :tick age prior (list rx))
           (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))
                  (list 1 0 pc (1+ age) i j k ell pos limit))
           (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use ((:instance s14-reached-iterative-reference-record-qualifies-the-current-digit
                     (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-status-and-result-read-the-record
                     (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-phase-guard-from-cursor-and-local-words
                     (age (+ 3 index)) (phase :tick))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock (age (+ 3 index)))
          (:instance s14-reached-iterative-cursor-domain-selects-a-128-clock-slot (age (+ 3 index)))
          (:instance s14-reached-iterative-cursor-health-before-retirement (age (+ 3 index)))
          (:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age (age (+ 3 index))))
    :in-theory (union-theories '(s14-reached-iterative-tick-state-p s14-reached-arithmetic-interval-p
        s14-iterative-phase-window-p s14-iterative-root-site-p booleanp natp
        (:e append) (:e binary-+) (:e equal) (:e <) (:e endp) car-cons cdr-cons
        acl2::fold-consts-in-+ fix-of-number) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-iterative-tick-advances-the-actual-cursor-and-digit
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp index) (< index (if rootp 23 64))
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (s14-reached-iterative-tick-state-p pc index x d i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (and (s14-iterative-phase-window-p pc rootp :tick (+ 3 index) prior (list rx))
           (s14-reached-iterative-tick-state-p pc (1+ index) x d i j k ell pos limit
                                             (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use (s14-reached-iterative-tick-state-qualifies-its-current-clock
          (:instance s14-real-engine-tick-history-keeps-the-original-digit-prefix (rx-bits (list rx))))
    :in-theory (union-theories '(s14-reached-iterative-tick-state-p s14-native-arithmetic-history
        natp len (:e endp) (:e len) (:e binary-+) car-cons cdr-cons fix-of-number acl2::fold-consts-in-+
        acl2::commutativity-of-+) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defun s14-reached-iterative-window-induction (age prior samples)
  (declare (xargs :measure (acl2-count samples)))
  (if (endp samples) (list age prior)
    (s14-reached-iterative-window-induction (1+ age)
       (s14-public-native-high prior 1 (car samples)) (cdr samples)))))

(defthmd s14-reached-iterative-ticks-derive-the-phase-window
  (let ((rootp (s14-iterative-root-site-p pc)) (end (+ index (len samples))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp index) (<= end (if rootp 23 64))
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (s14-reached-iterative-tick-state-p pc index x d i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior samples))
      (and (s14-iterative-phase-window-p pc rootp :tick (+ 3 index) prior samples)
           (s14-reached-iterative-tick-state-p pc end x d i j k ell pos limit
                                             (s14-native-arithmetic-history prior samples)))))
  :hints (("Goal" :induct (s14-reached-iterative-window-induction index prior samples)
    :in-theory (e/d (s14-reached-arithmetic-interval-p s14-native-arithmetic-history
                     s14-iterative-phase-window-p)
                    (s14-reached-iterative-tick-state-p s14-iterative-root-site-p
                     m5d-vg-uncancelled m5d-vg-known-words member-equal acl2::member-of-cons
                     s14-public-native-high s14-public-native-base unsigned-byte-p
                     s14-iterative-writeback-guard s14-arithmetic-live-at svex-eval)))
   ("Subgoal *1/2"
    :use ((:instance s14-reached-iterative-tick-advances-the-actual-cursor-and-digit
                      (rx (car samples)))))))

(local (defthmd s14-reached-iterative-result-field-integer-from-record
  (implies (and (integer-listp words) (natp n) (< n (len words)))
    (integerp (nth n words)))
  :hints (("Goal" :induct (nth n words) :in-theory (enable nth integer-listp)))))

(local (defthmd s14-reached-iterative-reference-record-has-all-selected-words
  (implies (booleanp rootp)
    (equal (len (s14-iterative-prior-register-view rootp prior)) (if rootp 7 11)))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(s14-iterative-prior-register-view
        s14-read-prior-arithmetic-fields booleanp (:e s14-iterative-writeback-fields)
        len (:e len) (:e endp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-iterative-final-digit-is-a-held-response
  (let* ((rootp (s14-iterative-root-site-p pc))
         (digits (if rootp 23 64)))
    (implies (and (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (s14-reached-iterative-tick-state-p pc digits x d i j k ell pos limit prior))
      (s14-reached-iterative-hold-state-p pc (+ 3 digits) i j k ell pos limit prior)))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use ((:instance s14-reached-iterative-reference-record-qualifies-the-current-digit
                     (rootp (s14-iterative-root-site-p pc)) (index (if (s14-iterative-root-site-p pc) 23 64)))
          (:instance s14-reached-iterative-reference-record-has-all-selected-words
                     (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-reached-iterative-result-field-integer-from-record
                     (words (s14-iterative-prior-register-view (s14-iterative-root-site-p pc) prior))
                     (n (if (s14-iterative-root-site-p pc) 6 9)))
          (:instance s14-reached-iterative-status-and-result-read-the-record
                     (rootp (s14-iterative-root-site-p pc)) (rx 0)))
    :in-theory (union-theories '(s14-reached-iterative-tick-state-p
        s14-reached-iterative-hold-state-p s14-reached-iterative-held-p
        s14-iterative-root-site-p booleanp (:e binary-+) (:e <) (:e equal) (:e natp))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-iterative-hold-pair-was-certified
  (implies (member-equal pc pcs)
    (member-equal (cons pc :hold) (s14-iterative-writeback-pairs pcs)))
  :hints (("Goal" :induct (len pcs)
    :in-theory (enable s14-iterative-writeback-pairs)))))

(local (defthmd s14-reached-iterative-hold-keeps-busy-low
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (bitp rx)
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :hold)
                                    (s14-public-native-base 1 rx prior)) 1))
      (equal (nth 0 (s14-iterative-prior-register-view rootp (s14-public-native-high prior 1 rx))) 0)))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use ((:instance s14-reached-iterative-hold-pair-was-certified
                     (pcs (append *s14-root-sites* *s14-div-sites*)))
          (:instance s14-iterative-actual-launch-tick-and-hold-use-the-certified-edges
                     (phase :hold) (field (car (s14-iterative-writeback-fields (s14-iterative-root-site-p pc))))))
    :in-theory (union-theories '(s14-iterative-root-site-p s14-iterative-writeback-terms
       s14-iterative-prior-register-view s14-read-prior-arithmetic-fields s14-scratch-base-register-word
       (:e s14-iterative-writeback-fields) (:e s14-public-register-key)
       (:e s14-iterative-writeback-pairs) (:e append) assoc-equal
       (:e svex-kind) (:e svex-quote->val) (:e endp) (:e natp) (:e nth)
       (:e equal) svex-eval-of-quoted nth (:e zp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-iterative-hold-advances-the-actual-cursor-and-keeps-the-result
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp age) (<= (if rootp 26 67) age) (< age 127)
                  (s14-reached-iterative-hold-state-p pc age i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior (list rx)))
      (and (s14-iterative-phase-window-p pc rootp :hold age prior (list rx))
           (s14-reached-iterative-hold-state-p pc (1+ age) i j k ell pos limit
                                             (s14-public-native-high prior 1 rx)))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-reached-iterative-cursor-domain-selects-a-128-clock-slot
          s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
          s14-reached-iterative-cursor-health-before-retirement
          s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
          s14-iterative-actual-response-holds-a-live-result-on-each-pre-retirement-clock
          s14-reached-iterative-hold-keeps-busy-low
          (:instance s14-reached-iterative-phase-guard-from-cursor-and-local-words (phase :hold)))
    :in-theory (union-theories '(s14-reached-iterative-hold-state-p s14-reached-iterative-held-p
       s14-reached-arithmetic-interval-p s14-iterative-phase-window-p s14-iterative-root-site-p
       natp (:e append) (:e binary-+) (:e equal) (:e <) (:e endp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-iterative-holds-derive-the-phase-window
  (let ((rootp (s14-iterative-root-site-p pc)) (end (+ age (len samples))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp age) (<= (if rootp 26 67) age) (<= end 127)
                  (s14-reached-iterative-hold-state-p pc age i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior samples))
      (and (s14-iterative-phase-window-p pc rootp :hold age prior samples)
           (s14-reached-iterative-hold-state-p pc end i j k ell pos limit
                                              (s14-native-arithmetic-history prior samples)))))
  :hints (("Goal" :induct (s14-reached-iterative-window-induction age prior samples)
    :in-theory (e/d (s14-reached-arithmetic-interval-p s14-native-arithmetic-history
                     s14-iterative-phase-window-p)
                    (s14-reached-iterative-hold-state-p s14-iterative-root-site-p
                     m5d-vg-uncancelled m5d-vg-known-words member-equal acl2::member-of-cons
                     s14-public-native-high s14-public-native-base s14-iterative-writeback-guard
                     s14-arithmetic-live-at svex-eval)))
   ("Subgoal *1/2"
    :use ((:instance s14-reached-iterative-hold-advances-the-actual-cursor-and-keeps-the-result
                     (rx (car samples)))))))

(local (defthmd s14-reached-iterative-age-two-launches-the-real-digit-zero
  (let* ((rootp (s14-iterative-root-site-p pc))
         (env (s14-public-native-base 1 rx prior))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (if rootp 0 (svex-eval (s14-iterative-request-denominator) env)))
         (cursor (list 1 0 pc 2 i j k ell pos limit)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (m5d-vg-cursor-view prior) cursor) (s14-progress-domain cursor)
                  (s14-reached-iterative-idle-p rootp prior)
                  (s14-reached-arithmetic-interval-p prior (list rx))
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (or rootp (posp d)))
      (and (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1)
           (s14-reached-iterative-tick-state-p pc 0 x d i j k ell pos limit
                                             (s14-public-native-high prior 1 rx)))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-reached-iterative-request-launched-onto-the-original-digit-zero
          (:instance s14-reached-iterative-cursor-domain-selects-a-128-clock-slot (age 2))
          (:instance s14-reached-iterative-phase-guard-from-cursor-and-local-words (age 2) (phase :launch))
          (:instance s14-reached-iterative-cursor-health-before-retirement (age 2))
          (:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age (age 2))
          (:instance s14-reached-iterative-root-record-ignores-the-second-input
                     (index 0)
                     (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 rx prior)))
                     (d (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 rx prior)))))
    :in-theory (union-theories '(s14-reached-iterative-tick-state-p s14-reached-arithmetic-interval-p
       s14-iterative-root-site-p booleanp (:e binary-+) (:e unsigned-byte-p) (:e endp)
       (:e append) (:e equal) (:e <) (:e natp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-iterative-sites-have-integer-pcs
  (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
    (natp pc))
  :hints (("Goal" :in-theory (enable member-equal)))))

(defthmd s14-reached-iterative-slot-derives-every-writeback-clock-premise
  (let* ((rootp (s14-iterative-root-site-p pc))
         (env (s14-public-native-base 1 issue-rx prior))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (if rootp 0 (svex-eval (s14-iterative-request-denominator) env)))
         (cursor (list 1 0 pc 2 i j k ell pos limit))
         (after-issue (s14-public-native-high prior 1 issue-rx))
         (ready (s14-native-arithmetic-history after-issue ticks))
         (retire-prior (s14-native-arithmetic-history ready holds)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (m5d-vg-cursor-view prior) cursor) (s14-progress-domain cursor)
                  (s14-reached-iterative-idle-p rootp prior)
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (or rootp (posp d))
                  (equal (len ticks) (if rootp 23 64))
                  (equal (len holds) (if rootp 101 60))
                  (s14-reached-arithmetic-interval-p prior
                    (cons issue-rx (append ticks (append holds (list retire-rx))))))
      (and (bitp issue-rx) (bitp retire-rx)
           (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1)
           (s14-iterative-phase-window-p pc rootp :tick 3 after-issue ticks)
           (s14-iterative-phase-window-p pc rootp :hold (+ 3 (len ticks)) ready holds)
           (equal (svex-eval (s14-arithmetic-live-at pc 127)
                             (s14-public-native-base 1 retire-rx retire-prior)) 1)
           (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire-prior) pc))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-reached-iterative-sites-have-integer-pcs
          (:instance s14-reached-iterative-age-two-launches-the-real-digit-zero (rx issue-rx))
          (:instance s14-reached-arithmetic-interval-splits-at-any-prefix
                     (prior (s14-public-native-high prior 1 issue-rx))
                     (prefix ticks) (suffix (append holds (list retire-rx))))
          (:instance s14-reached-arithmetic-interval-splits-at-any-prefix
                     (prior (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) ticks))
                     (prefix holds) (suffix (list retire-rx)))
          (:instance s14-reached-iterative-ticks-derive-the-phase-window
                     (index 0) (samples ticks) (prior (s14-public-native-high prior 1 issue-rx))
                     (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx prior)))
                     (d (if (s14-iterative-root-site-p pc) 0
                          (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx prior)))))
          (:instance s14-reached-iterative-final-digit-is-a-held-response
                     (prior (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) ticks))
                     (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx prior)))
                     (d (if (s14-iterative-root-site-p pc) 0
                          (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx prior)))))
          (:instance s14-reached-iterative-holds-derive-the-phase-window
                     (age (+ 3 (len ticks))) (samples holds)
                     (prior (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) ticks)))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
                     (age 127) (rx retire-rx)
                     (prior (s14-native-arithmetic-history
                               (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) ticks) holds)))
          (:instance s14-selected-result-pc-is-the-prior-cursor-pc
                     (prior (s14-native-arithmetic-history
                               (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) ticks) holds))))
    :in-theory (union-theories '(s14-reached-arithmetic-interval-p s14-reached-iterative-hold-state-p
        s14-iterative-root-site-p nth (:e zp) (:e append) (:e endp) (:e equal) (:e binary-+)
        (:e unsigned-byte-p) (:e natp) (:e <) car-cons cdr-cons acl2::unicity-of-0 fix-of-number)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-20-iterative-slots-deliver-the-original-transaction-at-age-127
  (let* ((rootp (s14-iterative-root-site-p pc))
         (env (s14-public-native-base 1 issue-rx prior))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (if rootp 0 (svex-eval (s14-iterative-request-denominator) env)))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (cursor (list 1 0 pc 2 i j k ell pos limit))
         (after-issue (s14-public-native-high prior 1 issue-rx))
         (ready (s14-native-arithmetic-history after-issue ticks))
         (retire-prior (s14-native-arithmetic-history ready holds))
         (snapshot (mv-nth 1 (s14-native-half-clock retire-prior 0 1 retire-rx nil))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (m5d-vg-cursor-view prior) cursor) (s14-progress-domain cursor)
                  (s14-reached-iterative-idle-p rootp prior)
                  (unsigned-byte-p (if rootp 45 64) x)
                  (s14-iterative-M1-operands-match rootp x d decoded ram rom tape)
                  (equal (len ticks) (if rootp 23 64))
                  (equal (len holds) (if rootp 101 60))
                  (s14-reached-arithmetic-interval-p prior
                    (cons issue-rx (append ticks (append holds (list retire-rx))))))
      (let ((word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-iterative-result-view rootp retire-prior) word)
             (equal (s14-native-store-result-projection 64 snapshot) word)
             (equal (s14-iterative-valid-view rootp retire-prior) 1)))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-reached-iterative-slot-derives-every-writeback-clock-premise
          (:instance s14-all-20-iterative-sites-write-the-original-word-on-the-real-age-127-clock
                     (issue-prior prior)))
    :in-theory (union-theories '(s14-iterative-M1-operands-match s14-iterative-root-site-p
       (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
