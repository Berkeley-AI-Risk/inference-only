(in-package "SV")
(include-book "native-iterative-writeback-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-writeback-bus" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "retained-routed-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s14-read-prior-arithmetic-fields (fields prior)
  (if (endp fields) nil
    (cons (s14-scratch-base-register-word (car fields) prior)
          (s14-read-prior-arithmetic-fields (cdr fields) prior))))

(defund s14-iterative-prior-register-view (rootp prior)
  (s14-read-prior-arithmetic-fields (s14-iterative-writeback-fields rootp) prior))

(defund s14-iterative-result-view (rootp prior)
  (s14-scratch-base-register-word (s14-iterative-writeback-result-field rootp) prior))

(defund s14-iterative-valid-view (rootp prior)
  (s14-scratch-base-register-word (nth (if rootp 5 8) (s14-iterative-writeback-fields rootp)) prior))

(defun s14-iterative-retain-native-registers (rootp logical)
  (if rootp (update-nth 3 (loghead 45 (nth 3 logical)) (take 7 logical))
    (update-nth 7 (loghead 64 (nth 7 logical))
      (update-nth 6 (loghead 63 (nth 6 logical)) logical))))

(defund s14-iterative-reference-view (rootp index x d)
  (s14-iterative-retain-native-registers rootp
    (if rootp (s14-root-slot-state (+ 3 index) x nil)
      (s14-div-slot-state (+ 3 index) x d nil))))

(defun s14-iterative-phase-window-p (pc rootp phase age prior rx-bits)
  (if (endp rx-bits) t
    (let* ((rx (car rx-bits)) (env (s14-public-native-base 1 rx prior)))
      (and (s14-iterative-phase-window-p pc rootp phase (1+ age)
             (s14-public-native-high prior 1 rx) (cdr rx-bits))
           (bitp rx)
           (equal (svex-eval (s14-iterative-writeback-guard pc rootp phase) env) 1)
           (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1)))))

(local (defthmd s14-read-previous-field-eval-for-iterative-cells
  (implies (and (natp (caddr field))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "service_rst_n"))
                (not (equal (svar-fix (s14-public-register-key (cadr field))) "uart_rx_d"))
                (not (svex-env-boundp (s14-public-register-key (cadr field))
                                       (cadddr (s14-machine-tables)))))
    (equal (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior))
           (s14-scratch-base-register-word field prior)))
  :hints (("Goal" :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field (rst 1)))
    :in-theory (union-theories '(s14-scratch-base-register-word) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-iterative-result-term-is-the-old-delay-register
  (implies (booleanp rootp)
    (equal (svex-eval (s14-public-previous-term (s14-iterative-writeback-result-field rootp))
                      (s14-public-native-base 1 rx prior))
           (s14-iterative-result-view rootp prior)))
  :hints (("Goal" :cases ((equal rootp t))
    :use ((:instance s14-read-previous-field-eval-for-iterative-cells
                     (field (s14-iterative-writeback-result-field rootp))))
    :in-theory (union-theories '(s14-iterative-result-view s14-iterative-writeback-result-field
       s14-iterative-writeback-fields booleanp (:e s14-public-register-key)
       (:e svex-env-boundp) (:e svar-fix) (:e equal) (:e natp) (:e s14-machine-tables)
       car-cons cdr-cons (:e nth)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-iterative-site-has-the-correct-clock-and-bus-class
  (implies (member-equal pc (append *s14-root-sites* *s14-div-sites*))
    (and (natp pc) (< pc 104)
         (equal (s14-scratch-output-operation pc)
                (if (s14-iterative-root-site-p pc) :root :division))
         (equal (car (nth pc *s14-pc-insns*))
                (if (s14-iterative-root-site-p pc) :isqrt :div))))
  :hints (("Goal" :in-theory (enable s14-iterative-root-site-p s14-scratch-output-operation)
           :do-not-induct t))))

(local (defthmd s14-iterative-checked-site-includes-the-relevant-phase
  (implies (and (member-equal pc sites) (member-equal phase '(:launch :tick :hold)))
    (member-equal (cons pc phase) (s14-iterative-writeback-pairs sites)))
  :hints (("Goal" :induct (len sites) :in-theory (enable s14-iterative-writeback-pairs)))))

(defthmd s14-iterative-actual-response-holds-a-live-result-on-each-pre-retirement-clock
  (let* ((rootp (s14-iterative-root-site-p pc)) (env (s14-public-native-base 1 rx prior)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*)) (bitp rx)
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :hold) env) 1))
      (and (equal (s14-iterative-result-view rootp (s14-public-native-high prior 1 rx))
                  (s14-iterative-result-view rootp prior))
           (equal (s14-iterative-valid-view rootp (s14-public-native-high prior 1 rx)) 1))))
  :hints (("Goal"
    :use ((:instance s14-iterative-checked-site-includes-the-relevant-phase
                     (sites (append *s14-root-sites* *s14-div-sites*)) (phase :hold))
          (:instance s14-iterative-actual-launch-tick-and-hold-use-the-certified-edges
                     (phase :hold) (field (s14-iterative-writeback-result-field (s14-iterative-root-site-p pc))))
          (:instance s14-iterative-actual-launch-tick-and-hold-use-the-certified-edges
                     (phase :hold)
                     (field (nth (if (s14-iterative-root-site-p pc) 5 8)
                              (s14-iterative-writeback-fields (s14-iterative-root-site-p pc)))))
          (:instance s14-iterative-result-term-is-the-old-delay-register (rootp (s14-iterative-root-site-p pc))))
    :in-theory (union-theories '(s14-iterative-writeback-terms s14-iterative-result-view s14-iterative-valid-view
           s14-scratch-base-register-word s14-iterative-root-site-p s14-iterative-writeback-result-field
           s14-iterative-writeback-fields (:e natp) (:e booleanp) (:e nth) assoc-equal
           (:e append) (:e member-equal) (:e s14-iterative-writeback-pairs)
           svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
           (:e bitp) car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-iterative-actual-history-keeps-the-response-ready-for-writeback
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (s14-iterative-phase-window-p pc rootp :hold age prior rx-bits))
      (and (equal (s14-iterative-result-view rootp (s14-native-arithmetic-history prior rx-bits))
                  (s14-iterative-result-view rootp prior))
           (implies (consp rx-bits)
             (equal (s14-iterative-valid-view rootp (s14-native-arithmetic-history prior rx-bits)) 1)))))
  :hints (("Goal" :induct (s14-iterative-phase-window-p pc (s14-iterative-root-site-p pc)
                                                             :hold age prior rx-bits)
    :in-theory (e/d (s14-iterative-phase-window-p s14-native-arithmetic-history)
                    (s14-iterative-root-site-p s14-iterative-result-view s14-iterative-valid-view
                     s14-arithmetic-live-at s14-iterative-writeback-guard svex-eval
                     s14-public-native-base s14-public-native-high member-equal acl2::member-of-cons)))
   ("Subgoal *1/2" :use ((:instance s14-iterative-actual-response-holds-a-live-result-on-each-pre-retirement-clock
                                     (rx (car rx-bits)))))))

(local (defthmd s14-iterative-observed-field-equals-its-phase-expression
  (let ((env (s14-public-native-base 1 rx prior))
        (terms (s14-iterative-writeback-terms (s14-iterative-root-site-p pc) phase))
        (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (natp (caddr field)) (assoc-equal field terms)
                  (member-equal (cons pc phase) *s14-iterative-writeback-pairs*)
                  (equal (svex-eval (s14-iterative-writeback-guard pc (s14-iterative-root-site-p pc) phase) env) 1))
      (equal (s14-scratch-base-register-word field next)
             (svex-eval (cdr (assoc-equal field terms)) env))))
  :hints (("Goal" :use s14-iterative-actual-launch-tick-and-hold-use-the-certified-edges
    :in-theory (union-theories '(s14-scratch-base-register-word) (theory 'minimal-theory))))))

(defun s14-iterative-phase-word-list (fields terms env)
  (if (endp fields) nil
    (cons (svex-eval (cdr (assoc-equal (car fields) terms)) env)
          (s14-iterative-phase-word-list (cdr fields) terms env))))

(defun s14-iterative-native-projected-fields-p (fields terms)
  (if (endp fields) t
    (and (natp (caddar fields)) (assoc-equal (car fields) terms)
         (s14-iterative-native-projected-fields-p (cdr fields) terms))))

(local (defthmd s14-iterative-collecting-named-registers-preserves-the-phase-equations
  (let ((env (s14-public-native-base 1 rx prior))
        (terms (s14-iterative-writeback-terms (s14-iterative-root-site-p pc) phase)))
    (implies (and (bitp rx) (s14-iterative-native-projected-fields-p fields terms)
                  (member-equal (cons pc phase) *s14-iterative-writeback-pairs*)
                  (equal (svex-eval (s14-iterative-writeback-guard pc (s14-iterative-root-site-p pc) phase) env) 1))
      (equal (s14-read-prior-arithmetic-fields fields (s14-public-native-high prior 1 rx))
             (s14-iterative-phase-word-list fields terms env))))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) s14-iterative-native-projected-fields-p
         s14-iterative-phase-word-list s14-read-prior-arithmetic-fields
         s14-iterative-observed-field-equals-its-phase-expression endp car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local (defun s14-iterative-register-widths-p (fields)
  (if (endp fields) t
    (and (natp (caddar fields)) (s14-iterative-register-widths-p (cdr fields))))))

(local (defthmd s14-iterative-paired-registers-have-all-the-listed-names
  (implies (member-equal field fields) (assoc-equal field (pairlis$ fields inputs)))
  :hints (("Goal" :induct (pairlis$ fields inputs)
    :in-theory (enable pairlis$ member-equal assoc-equal)))))

(local (defthmd s14-iterative-projection-contains-every-paired-native-register
  (implies (and (s14-iterative-register-widths-p fields) (subsetp-equal fields names))
    (s14-iterative-native-projected-fields-p fields (pairlis$ names inputs)))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) s14-iterative-register-widths-p subsetp-equal
       endp s14-iterative-native-projected-fields-p s14-iterative-paired-registers-have-all-the-listed-names)
      (theory 'minimal-theory))))))

(local (defthmd s14-iterative-launch-and-tick-terms-name-every-register-exactly
  (implies (and (booleanp rootp) (member-equal phase '(:launch :tick)))
    (s14-iterative-native-projected-fields-p (s14-iterative-writeback-fields rootp)
                                            (s14-iterative-writeback-terms rootp phase)))
  :hints (("Goal" :cases ((equal rootp t) (equal phase :launch))
    :in-theory (union-theories '(booleanp member-equal (:e equal)
          (:e s14-iterative-writeback-fields) s14-iterative-writeback-terms
          s14-iterative-projection-contains-every-paired-native-register
          (:e subsetp-equal) (:e s14-iterative-register-widths-p)) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-iterative-launch-and-tick-read-every-named-register
  (let* ((rootp (s14-iterative-root-site-p pc))
         (fields (s14-iterative-writeback-fields rootp))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (member-equal phase '(:launch :tick))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp phase) env) 1))
      (equal (s14-iterative-prior-register-view rootp (s14-public-native-high prior 1 rx))
             (s14-iterative-phase-word-list fields (s14-iterative-writeback-terms rootp phase) env))))
  :hints (("Goal"
    :use ((:instance s14-iterative-checked-site-includes-the-relevant-phase (sites (append *s14-root-sites* *s14-div-sites*)))
          (:instance s14-iterative-launch-and-tick-terms-name-every-register-exactly (rootp (s14-iterative-root-site-p pc)))
          (:instance s14-iterative-collecting-named-registers-preserves-the-phase-equations
            (fields (s14-iterative-writeback-fields (s14-iterative-root-site-p pc)))))
    :in-theory (union-theories '(s14-iterative-prior-register-view booleanp s14-iterative-root-site-p
           member-equal (:e bitp) car-cons cdr-cons (:e equal) (:e append) (:e s14-iterative-writeback-pairs))
          (theory 'minimal-theory))
    :do-not-induct t)))

(local (defthmd s14-iterative-unlisted-key-does-not-change-the-phase-words
  (implies (not (member-equal key fields))
    (equal (s14-iterative-phase-word-list fields (cons (cons key value) terms) env)
           (s14-iterative-phase-word-list fields terms env)))
  :hints (("Goal" :induct (len fields)
    :in-theory (enable s14-iterative-phase-word-list member-equal assoc-equal)))))

(local (defthmd s14-iterative-phase-word-list-is-the-paired-expression-list
  (implies (and (no-duplicatesp-equal fields) (equal (len fields) (len values)))
    (equal (s14-iterative-phase-word-list fields (pairlis$ fields values) env)
           (svexlist-eval values env)))
  :hints (("Goal" :induct (pairlis$ fields values)
    :in-theory (e/d (s14-iterative-phase-word-list s14-iterative-unlisted-key-does-not-change-the-phase-words
                    pairlis$ assoc-equal svexlist-eval)
                   (svex-eval))))))

(local (fgl::def-fgl-thm s14-iterative-launch-sign-and-wrapped-magnitude
  (implies (unsigned-byte-p 64 x)
    (equal (loghead 64 (if (< (logext 64 x) 0) (- x) x)) (s14-div-magnitude x)))
  :rule-classes (:rewrite)))

(local (defthmd s14-iterative-evaluate-unsigned-piece
  (implies (and (natp width) (integerp (svex-eval term env)))
    (equal (svex-eval (s14-public-limit-term width term) env)
           (loghead width (svex-eval term env))))
  :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply
      svex-kind svex-quote->val 4vec-concat 4vec 4vec->upper 4vec->lower
      2vec-p 2vec->val bitops::logapp-of-j-0) (loghead))))))

(local (defthmd s14-iterative-binary-launch-operation-evals
  (and (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'signx (list 64 x)) env) (logext 64 (svex-eval x env))))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call '< (list x 0)) env) (if (< (svex-eval x env) 0) -1 0)))
       (implies (integerp (svex-eval x env))
         (equal (svex-eval (svex-call 'b- (list 0 x)) env) (- (svex-eval x env)))))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-<
      4vec-minus 2vec-p 2vec->val 4vec 4vec-p 4vec->upper 4vec->lower bool->vec)
      (logext))))))

(local (defthmd s14-iterative-reference-zero-digit-has-the-launched-fields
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

(local (defthmd s14-iterative-binary-launch-arguments-stay-numeric
  (and (implies (unsigned-byte-p 45 x) (and (integerp x) (equal (loghead 46 x) x)))
       (implies (unsigned-byte-p 64 x) (integerp x))
       (integerp (logext 64 x))
       (implies (integerp x) (integerp (- x))))))

(local (defthmd s14-iterative-expected-launch-state-has-the-reference-words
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
          (:instance s14-iterative-launch-sign-and-wrapped-magnitude
             (x (svex-eval (s14-iterative-request-numerator) env))))
    :in-theory (union-theories '(s14-iterative-reference-zero-digit-has-the-launched-fields
      s14-iterative-expected-launch-state s14-iterative-evaluate-unsigned-piece
      s14-iterative-binary-launch-operation-evals s14-arithmetic-eval-case-equal s14-arithmetic-eval-case-select
      s14-iterative-binary-launch-arguments-stay-numeric svexlist-eval svexlist-eval-of-cons
      svex-eval-of-quoted booleanp bitp posp (:e natp) (:e equal) (:e integerp)
      (:e svex-kind) (:e svex-quote->val) (:e endp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-iterative-request-launched-onto-the-original-digit-zero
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
          (:instance s14-iterative-expected-launch-state-has-the-reference-words
              (rootp (s14-iterative-root-site-p pc)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-iterative-writeback-terms
      s14-iterative-phase-word-list-is-the-paired-expression-list
      s14-iterative-expected-launch-state-has-the-reference-words s14-iterative-expected-launch-state
      (:e s14-iterative-writeback-fields) (:e no-duplicatesp-equal) len (:e len) (:e endp)
      car-cons cdr-cons booleanp s14-iterative-root-site-p (:e equal) (:e member-equal))
      (theory 'minimal-theory))
    :do-not-induct t))))

(defun s14-iterative-project-each-register-width (fields words)
  (if (endp fields) nil
    (cons (4vec-concat (caddar fields) (car words) 0)
          (s14-iterative-project-each-register-width (cdr fields) (cdr words)))))

(defund s14-iterative-reference-next (rootp register-view)
  (s14-iterative-project-each-register-width (s14-iterative-writeback-fields rootp)
    (cdr (if rootp (s14-root-edge (append register-view '(0)) 1 0 0 0 0)
           (s14-div-edge register-view 1 0 0 0 0 0)))))

(local (defthmd s14-iterative-evaluation-preserves-physical-width
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width term) env)
           (4vec-concat width (svex-eval term env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
      svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-iterative-evaluate-the-physical-output-projection
  (implies (and (s14-iterative-register-widths-p fields) (<= (len fields) (len terms)))
    (equal (svexlist-eval (s14-slow-direct-expected-words fields terms) env)
           (s14-iterative-project-each-register-width fields (svexlist-eval terms env))))
  :hints (("Goal" :induct (s14-slow-direct-expected-words fields terms)
    :in-theory (e/d (s14-slow-direct-expected-words s14-iterative-project-each-register-width
                    s14-iterative-register-widths-p s14-iterative-evaluation-preserves-physical-width
                    svexlist-eval) (svex-eval s14-public-limit-term 4vec-concat))))))

(local (defthmd s14-iterative-projection-has-one-output-per-register
  (equal (len (s14-slow-direct-expected-words fields terms)) (len fields))
  :hints (("Goal" :induct (s14-slow-direct-expected-words fields terms)
    :in-theory (enable s14-slow-direct-expected-words len)))))

(local (defun s14-iterative-tick-aliases (rootp)
  (append (s14-slow-direct-old-env (s14-iterative-writeback-fields rootp))
          '(("rst_n" . 1) ("cancel_i" . 0) ("request_valid_i" . 0)
            ("request_value_i" . 0) ("request_numerator_i" . 0) ("request_denominator_i" . 0)
            ("response_ready_i" . 0) ("response_fault_o" . 0)))))

(local (defun s14-iterative-leaf-variables (rootp)
  (if rootp (append *s14-root-inputs* (strip-cars *s14-root-fields*))
    (append *s14-div-inputs* (strip-cars *s14-div-fields*)))))

(local (defun s14-iterative-leaf-tick-env (rootp register-view)
  (pairlis$ (s14-iterative-leaf-variables rootp)
            (if rootp (append '(1 0 0 0 0) register-view '(0))
              (append '(1 0 0 0 0 0) register-view)))))

(local (defthmd s14-iterative-tick-lookup-through-a-binding
  (equal (svex-env-lookup name (cons (cons key value) rest))
         (if (equal (svar-fix name) key) (4vec-fix value) (svex-env-lookup name rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local (defthmd s14-iterative-native-aliases-agree-with-the-numbered-leaf-fields
  (implies (booleanp rootp)
    (svex-envs-agree (s14-iterative-leaf-variables rootp)
       (svex-alist-eval (s14-iterative-tick-aliases rootp) (s14-public-native-base 1 rx prior))
       (s14-iterative-leaf-tick-env rootp (s14-iterative-prior-register-view rootp prior))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(booleanp svex-envs-agree s14-iterative-leaf-tick-env
      s14-iterative-tick-aliases s14-slow-direct-old-env (:e s14-iterative-leaf-variables)
      s14-iterative-prior-register-view (:e s14-iterative-writeback-fields) s14-read-prior-arithmetic-fields
      s14-read-previous-field-eval-for-iterative-cells svex-alist-eval
      s14-iterative-tick-lookup-through-a-binding
      svex-eval-of-quoted pairlis$ acons binary-append assoc-equal
      (:e svar-fix) (:e svar-p) (:e s14-public-register-key) (:e svex-env-boundp)
      (:e s14-machine-tables) (:e svex-kind) (:e svex-quote->val)
      (:e endp) (:e equal) (:e natp) (:e car) (:e cdr) (:e cons) (:e consp) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defund s14-iterative-reference-tick-expressions (rootp)
  (cdr (if rootp *s14-root-exprs* *s14-div-exprs*))))

(local (defthmd s14-iterative-every-reference-tick-input-is-bound
  (implies (booleanp rootp)
    (subsetp-equal (svarlist-fix (svexlist-vars (s14-iterative-reference-tick-expressions rootp)))
                   (svarlist-fix (s14-iterative-leaf-variables rootp))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (union-theories '(booleanp (:e equal) (:e subsetp-equal) (:e svarlist-fix)
      (:e svexlist-vars) (:e s14-iterative-reference-tick-expressions) (:e s14-iterative-leaf-variables))
      (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-iterative-exact-cdr-of-svexlist-eval
  (equal (cdr (svexlist-eval terms env)) (svexlist-eval (cdr terms) env))
  :hints (("Goal" :expand ((svexlist-eval terms env)
                           (svexlist-eval (cdr terms) env))
           :in-theory (union-theories '(cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-iterative-numbered-tick-aliases-drive-the-reference-leaf
  (let* ((terms (s14-iterative-reference-tick-expressions rootp))
         (record (s14-iterative-prior-register-view rootp prior))
         (aliases (svex-alist-eval (s14-iterative-tick-aliases rootp) (s14-public-native-base 1 rx prior))))
    (implies (booleanp rootp)
      (equal (svexlist-eval terms aliases)
             (cdr (if rootp (s14-root-edge (append record '(0)) 1 0 0 0 0)
                    (s14-div-edge record 1 0 0 0 0 0))))))
  :hints (("Goal" :cases ((equal rootp t))
    :use (s14-iterative-native-aliases-agree-with-the-numbered-leaf-fields
          s14-iterative-every-reference-tick-input-is-bound
          (:instance svex-envs-agree-when-subset
            (vars (s14-iterative-leaf-variables rootp))
            (vars2 (svexlist-vars (s14-iterative-reference-tick-expressions rootp)))
            (x (svex-alist-eval (s14-iterative-tick-aliases rootp) (s14-public-native-base 1 rx prior)))
            (y (s14-iterative-leaf-tick-env rootp (s14-iterative-prior-register-view rootp prior))))
          (:instance svexlist-eval-when-envs-agree
            (x (s14-iterative-reference-tick-expressions rootp))
            (env1 (svex-alist-eval (s14-iterative-tick-aliases rootp) (s14-public-native-base 1 rx prior)))
            (env2 (s14-iterative-leaf-tick-env rootp (s14-iterative-prior-register-view rootp prior)))))
    :in-theory (union-theories '(booleanp s14-root-edge s14-div-edge s14-iterative-leaf-tick-env
       s14-iterative-exact-cdr-of-svexlist-eval s14-iterative-reference-tick-expressions
       acl2::associativity-of-append (:e s14-iterative-leaf-variables) (:e strip-cars)
       binary-append car-cons cdr-cons (:e equal) (:e endp) (:e cdr)) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-iterative-tick-substitution-keeps-the-output-count
  (equal (len (svexlist-subst expressions aliases)) (len expressions))
  :hints (("Goal" :induct (len expressions)
    :in-theory (enable svexlist-subst len)))))

(local (defthmd s14-iterative-svex-tick-expression-executes-the-compiled-leaf
  (let* ((rootp (s14-iterative-root-site-p pc))
         (fields (s14-iterative-writeback-fields rootp))
         (env (s14-public-native-base 1 rx prior)))
    (equal (s14-iterative-phase-word-list fields (s14-iterative-writeback-terms rootp :tick) env)
           (s14-iterative-reference-next rootp (s14-iterative-prior-register-view rootp prior))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use ((:instance s14-iterative-numbered-tick-aliases-drive-the-reference-leaf
                     (rootp (s14-iterative-root-site-p pc))))
    :in-theory (union-theories '(s14-iterative-root-site-p s14-iterative-writeback-terms
       s14-iterative-phase-word-list-is-the-paired-expression-list
       s14-iterative-reference-next s14-iterative-reference-tick-expressions
       s14-slow-direct-expected s14-iterative-tick-aliases
       s14-iterative-projection-has-one-output-per-register s14-iterative-evaluate-the-physical-output-projection
       s14-iterative-tick-substitution-keeps-the-output-count len-of-svexlist-rewrite-top
       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst
       (:e s14-iterative-writeback-fields) (:e s14-iterative-register-widths-p) (:e no-duplicatesp-equal)
       (:e len) (:e <) (:e equal) (:e cdr) booleanp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-iterative-one-actual-tick-advances-the-projected-leaf
  (let* ((rootp (s14-iterative-root-site-p pc)) (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :tick) env) 1))
      (equal (s14-iterative-prior-register-view rootp (s14-public-native-high prior 1 rx))
             (s14-iterative-reference-next rootp (s14-iterative-prior-register-view rootp prior)))))
  :hints (("Goal" :use (s14-iterative-svex-tick-expression-executes-the-compiled-leaf
                        (:instance s14-iterative-launch-and-tick-read-every-named-register (phase :tick)))
    :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-iterative-root-record-reconstructs-the-working-state
  (implies (and (natp index) (< index 23) (unsigned-byte-p 45 x))
    (equal (append (s14-iterative-reference-view t index x d) '(0))
           (s14-root-slot-state (+ 3 index) x nil)))
  :hints (("Goal"
    :use ((:instance s14-root-history-fits-the-native-registers-at-every-digit (i index) (rad x)))
    :in-theory (e/d (s14-iterative-reference-view s14-iterative-retain-native-registers
                     s14-root-slot-state s14-root-work acl2::loghead-identity)
                    (s14-root-digits s14-root-answer unsigned-byte-p loghead))
    :do-not-induct t))))

(local (defthmd s14-iterative-divider-magnitude-is-a-word
  (unsigned-byte-p 64 (s14-div-magnitude x))
  :hints (("Goal" :in-theory (enable s14-div-magnitude)))))

(local (defthmd s14-iterative-divider-record-reconstructs-the-working-state
  (implies (and (natp index) (< index 64) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (equal (s14-iterative-reference-view nil index x d)
           (s14-div-slot-state (+ 3 index) x d nil)))
  :hints (("Goal"
    :use ((:instance s14-divider-reached-quotient-and-remainder-widths-include-divisor-zero
                     (i index) (m (s14-div-magnitude x))))
    :in-theory (e/d (s14-iterative-reference-view s14-iterative-retain-native-registers
                     s14-div-slot-state s14-div-work s14-iterative-divider-magnitude-is-a-word acl2::loghead-identity)
                    (s14-div-digits s14-div-answer s14-div-magnitude s14-div-sign-and-magnitude unsigned-byte-p loghead logext))
    :do-not-induct t))))

(local (defthmd s14-iterative-root-working-edge-ignores-the-request-word
  (implies (and (unsigned-byte-p 5 i) (unsigned-byte-p 46 shift)
                (unsigned-byte-p 47 remn) (unsigned-byte-p 23 root) (unsigned-byte-p 45 rad))
    (let ((st (s14-root-work i (list shift remn root))))
      (equal (s14-root-edge st 1 0 0 0 0) (s14-root-edge st 1 0 0 rad 0))))
  :hints (("Goal"
    :use ((:instance s14-root-every-fitted-edge (busy 1) (iter i) (valid 0) (result 0)
                      (fault 0) (rst 1) (cancel 0) (req 0) (arg 0) (consume 0))
          (:instance s14-root-every-fitted-edge (busy 1) (iter i) (valid 0) (result 0)
                      (fault 0) (rst 1) (cancel 0) (req 0) (arg rad) (consume 0)))
    :in-theory (e/d (s14-root-widths s14-root-work s14-root-edge-model s14-root-ready)
                    (s14-root-edge acl2::rmq-sqrt-step ash loghead))
    :do-not-induct t))))

(local (defthmd s14-iterative-divider-working-edge-ignores-the-request-words
  (implies (and (unsigned-byte-p 6 i) (unsigned-byte-p 64 shift)
                (unsigned-byte-p 64 q) (unsigned-byte-p 65 remn)
                (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (let ((st (s14-div-work i x d (list shift q remn))))
      (equal (s14-div-edge st 1 0 0 0 0 0) (s14-div-edge st 1 0 0 x d 0))))
  :hints (("Goal"
    :use ((:instance s14-divider-every-fitted-edge (busy 1) (iter i)
                      (neg (s14-div-port-neg x)) (zero (s14-div-port-zero d)) (divisor d)
                      (valid 0) (result 0) (fault 0) (rst 1) (cancel 0) (req 0) (x 0) (d 0) (consume 0))
          (:instance s14-divider-every-fitted-edge (busy 1) (iter i)
                      (neg (s14-div-port-neg x)) (zero (s14-div-port-zero d)) (divisor d)
                      (valid 0) (result 0) (fault 0) (rst 1) (cancel 0) (req 0) (consume 0)))
    :in-theory (e/d (s14-div-widths s14-div-work s14-div-edge-model s14-div-ready
                     s14-div-port-neg s14-div-port-zero)
                    (s14-div-edge acl2::rmq-div-step acl2::rmq-div-rounded ash loghead))
    :do-not-induct t))))

(local (defthmd s14-iterative-root-compiled-edge-advances-the-working-state
  (implies (and (natp index) (< index 23) (unsigned-byte-p 45 x))
    (equal (cdr (s14-root-edge (s14-root-slot-state (+ 3 index) x nil) 1 0 0 0 0))
           (s14-root-slot-state (+ 4 index) x nil)))
  :hints (("Goal"
    :use ((:instance s14-root-fitted-clock-at-every-slot-age
                      (age (+ 3 index)) (rad x) (iter 0) (shift 0) (remn 0) (root 0) (value 0) (fault 0))
          (:instance s14-slow-engine-issue-and-consume-from-the-core
                      (age (+ 3 index)) (rst 1) (cancel 0) (busy 1) (fault 0) (op 11))
          (:instance s14-root-history-fits-the-native-registers-at-every-digit (i index) (rad x))
          (:instance s14-iterative-root-working-edge-ignores-the-request-word
                      (i index) (rad x) (shift (car (s14-root-digits index x)))
                      (remn (cadr (s14-root-digits index x))) (root (caddr (s14-root-digits index x)))))
    :in-theory (e/d (s14-root-idle-inputsp s14-root-wordsp s14-root-slot-edge s14-root-slot-state
                     s14-root-work unsigned-byte-p integer-range-p)
                    (s14-root-edge s14-root-answer s14-root-digits s14-slow-requests))
    :do-not-induct t))))

(local (defthmd s14-iterative-divider-compiled-edge-advances-the-working-state
  (implies (and (natp index) (< index 64) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (equal (cdr (s14-div-edge (s14-div-slot-state (+ 3 index) x d nil) 1 0 0 0 0 0))
           (s14-div-slot-state (+ 4 index) x d nil)))
  :hints (("Goal"
    :use ((:instance s14-div-fitted-clock-at-every-slot-age
                      (age (+ 3 index)) (iter 0) (neg 0) (zero 0) (divisor 0)
                      (shift 0) (q 0) (remn 0) (value 0) (fault 0))
          (:instance s14-slow-engine-issue-and-consume-from-the-core
                      (age (+ 3 index)) (rst 1) (cancel 0) (busy 1) (fault 0) (op 9))
          (:instance s14-divider-reached-quotient-and-remainder-widths-include-divisor-zero
                      (i index) (m (s14-div-magnitude x)))
          (:instance s14-iterative-divider-working-edge-ignores-the-request-words
                      (i index) (shift (car (s14-div-digits index (s14-div-magnitude x) d)))
                      (q (cadr (s14-div-digits index (s14-div-magnitude x) d)))
                      (remn (caddr (s14-div-digits index (s14-div-magnitude x) d)))))
    :in-theory (e/d (s14-div-idle-inputsp s14-div-wordsp s14-div-slot-edge s14-div-slot-state
                     s14-div-work s14-iterative-divider-magnitude-is-a-word unsigned-byte-p integer-range-p)
                    (s14-div-edge s14-div-answer s14-div-digits s14-slow-requests s14-div-magnitude
                     s14-div-sign-and-magnitude loghead logext))
    :do-not-induct t))))

(local (defthmd s14-iterative-physical-width-on-an-integer-word
  (implies (and (natp width) (integerp value))
    (equal (4vec-concat width value 0) (loghead width value)))
  :hints (("Goal" :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
                                    2vec-p 2vec->val bitops::logapp-of-j-0)
                                (loghead))))))

(local (defthmd s14-iterative-finished-divider-result-fits-the-bus
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (unsigned-byte-p 64 (s14-div-signed-result x d ds)))
  :hints (("Goal" :in-theory (enable s14-div-signed-result acl2::rmq-div-rounded)))))

(local (defthmd s14-iterative-digit-counter-is-a-word
  (and (implies (and (natp index) (< index 23)) (unsigned-byte-p 5 index))
       (implies (and (natp index) (< index 64)) (unsigned-byte-p 6 index)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s14-iterative-unsigned-word-is-integer
  (implies (unsigned-byte-p width value) (integerp value))
  :rule-classes :forward-chaining))

(local (defthmd s14-iterative-divider-result-projects-unchanged
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d))
    (equal (4vec-concat 64 (s14-div-signed-result x d ds) 0) (s14-div-signed-result x d ds)))
  :hints (("Goal"
    :use (s14-iterative-finished-divider-result-fits-the-bus
          (:instance s14-iterative-physical-width-on-an-integer-word
                     (width 64) (value (s14-div-signed-result x d ds))))
    :in-theory (disable s14-div-signed-result 4vec-concat loghead unsigned-byte-p)
    :do-not-induct t))))

(local (defthmd s14-iterative-reference-view-is-the-physical-width-projection
  (implies (and (booleanp rootp) (natp index) (<= index (if rootp 23 64))
                (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d))
    (equal (s14-iterative-project-each-register-width (s14-iterative-writeback-fields rootp)
              (if rootp (s14-root-slot-state (+ 3 index) x nil)
                (s14-div-slot-state (+ 3 index) x d nil)))
           (s14-iterative-reference-view rootp index x d)))
  :hints (("Goal" :cases ((equal rootp t) (equal index 23) (equal index 64))
    :use ((:instance s14-root-history-fits-the-native-registers-at-every-digit (i index) (rad x))
          (:instance s14-divider-reached-quotient-and-remainder-widths-include-divisor-zero
                      (i index) (m (s14-div-magnitude x))))
    :in-theory
    (union-theories
     '(booleanp s14-iterative-project-each-register-width s14-iterative-writeback-fields
       s14-iterative-reference-view s14-iterative-retain-native-registers
       s14-root-slot-state s14-div-slot-state s14-root-work s14-div-work s14-root-answer s14-div-answer
       s14-iterative-divider-magnitude-is-a-word s14-iterative-physical-width-on-an-integer-word
       s14-iterative-divider-result-projects-unchanged acl2::loghead-identity
       acl2::take-of-cons update-nth nth car-cons cdr-cons
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number natp
       s14-iterative-digit-counter-is-a-word
       s14-iterative-unsigned-word-is-integer
       (:e natp) (:e zp) (:e endp) (:e equal) (:e loghead) (:e 4vec-concat) (:e logbitp)
       (:e unsigned-byte-p) (:e integerp) (:e <) (:e binary-+) (:e unary--))
     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-iterative-projected-leaf-advances-the-original-digit-count
  (implies (and (booleanp rootp) (natp index) (< index (if rootp 23 64))
                (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d))
    (equal (s14-iterative-reference-next rootp (s14-iterative-reference-view rootp index x d))
           (s14-iterative-reference-view rootp (1+ index) x d)))
  :hints (("Goal" :cases ((equal rootp t))
    :use (s14-iterative-root-record-reconstructs-the-working-state
          s14-iterative-divider-record-reconstructs-the-working-state
          s14-iterative-root-compiled-edge-advances-the-working-state
          s14-iterative-divider-compiled-edge-advances-the-working-state
          (:instance s14-iterative-reference-view-is-the-physical-width-projection (index (1+ index))))
    :in-theory (e/d (s14-iterative-reference-next)
                    (s14-iterative-reference-view s14-iterative-project-each-register-width
                     s14-iterative-writeback-fields s14-root-slot-state s14-div-slot-state
                     s14-root-edge s14-div-edge unsigned-byte-p loghead))
    :do-not-induct t))))

(local (defun s14-iterative-tick-history-induction (index prior rx-bits)
  (if (endp rx-bits) (list index prior)
    (s14-iterative-tick-history-induction
      (1+ index) (s14-public-native-high prior 1 (car rx-bits)) (cdr rx-bits)))))

(defthmd s14-real-engine-tick-history-keeps-the-original-digit-prefix
  (let* ((rootp (s14-iterative-root-site-p pc)) (end (+ index (len rx-bits))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (natp index) (<= end (if rootp 23 64))
                  (unsigned-byte-p (if rootp 45 64) x) (unsigned-byte-p 64 d)
                  (s14-iterative-phase-window-p pc rootp :tick (+ 3 index) prior rx-bits)
                  (equal (s14-iterative-prior-register-view rootp prior)
                         (s14-iterative-reference-view rootp index x d)))
      (equal (s14-iterative-prior-register-view rootp (s14-native-arithmetic-history prior rx-bits))
             (s14-iterative-reference-view rootp end x d))))
  :hints (("Goal" :induct (s14-iterative-tick-history-induction index prior rx-bits)
    :in-theory (e/d (s14-iterative-phase-window-p s14-native-arithmetic-history)
                    (s14-iterative-prior-register-view s14-iterative-reference-next
                     s14-iterative-reference-view s14-iterative-root-site-p
                     s14-arithmetic-live-at s14-iterative-writeback-guard svex-eval
                     s14-public-native-base s14-public-native-high unsigned-byte-p
                     member-equal acl2::member-of-cons)))
   ("Subgoal *1/2"
    :use ((:instance s14-iterative-one-actual-tick-advances-the-projected-leaf (rx (car rx-bits)))
          (:instance s14-iterative-projected-leaf-advances-the-original-digit-count
                     (rootp (s14-iterative-root-site-p pc)))))))

(local (defthmd s14-iterative-result-view-is-the-fitted-word-in-the-register-record
  (implies (booleanp rootp)
    (equal (s14-iterative-result-view rootp prior)
           (nth (if rootp 6 9) (s14-iterative-prior-register-view rootp prior))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (enable s14-iterative-result-view s14-iterative-prior-register-view
                       s14-iterative-writeback-result-field s14-iterative-writeback-fields
                       s14-read-prior-arithmetic-fields)))))

(local (defthmd s14-iterative-divider-result-matches-the-signed-reference
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))
    (equal (logext 64 (s14-div-signed-result x d (s14-div-digits 64 (s14-div-magnitude x) d)))
           (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
  :hints (("Goal" :use s14-divider-64-digits-equal-the-pilot-reference
    :in-theory (e/d (s14-div-signed-result s14-div-result-word)
                    (s14-div-magnitude s14-div-digits acl2::tp-value acl2::rmq-div-rounded loghead logext abs))
    :do-not-induct t))))

(local (defthmd s14-iterative-divider-result-matches-the-original-64-bit-reference
  (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))
    (equal (s14-div-signed-result x d (s14-div-digits 64 (s14-div-magnitude x) d))
           (loghead 64 (acl2::tp-value :div (list (list :immediate (logext 64 x))
                                                  (list :immediate d))))))
  :hints (("Goal"
    :use (s14-iterative-divider-result-matches-the-signed-reference
          (:instance s14-iterative-finished-divider-result-fits-the-bus
                     (ds (s14-div-digits 64 (s14-div-magnitude x) d))))
    :in-theory (e/d (bitops::cancel-logext-under-loghead acl2::loghead-identity)
                    (s14-div-signed-result s14-div-digits s14-div-magnitude s14-div-sign-and-magnitude
                     acl2::tp-value unsigned-byte-p logext loghead))
    :do-not-induct t))))

(local (defthmd s14-iterative-third-digit-word
  (equal (nth 2 words) (caddr words))
  :hints (("Goal" :expand ((nth 2 words) (nth 1 (cdr words)) (nth 0 (cddr words)))
           :in-theory (enable nth)))))

(local (defthmd s14-iterative-final-digit-converts-to-the-original-M1-arithmetic-value
  (implies (and (booleanp rootp) (unsigned-byte-p (if rootp 45 64) x)
                (unsigned-byte-p 64 d) (or rootp (posp d)))
    (equal (nth (if rootp 6 9) (s14-iterative-reference-view rootp (if rootp 23 64) x d))
           (loghead 64 (if rootp (acl2::tp-value :isqrt (list (list :immediate x)))
                         (acl2::tp-value :div (list (list :immediate (logext 64 x))
                                                    (list :immediate d)))))))
  :hints (("Goal" :cases ((equal rootp t))
    :use ((:instance s14-root-history-fits-the-native-registers-at-every-digit (i 23) (rad x))
          (:instance s14-23-digits-equal-the-pilot-reference (rad x))
          s14-iterative-divider-result-matches-the-original-64-bit-reference)
    :in-theory (e/d (s14-iterative-reference-view s14-iterative-retain-native-registers
                     s14-root-slot-state s14-div-slot-state s14-root-answer s14-div-answer
                     s14-iterative-third-digit-word acl2::loghead-identity)
                    (s14-root-digits s14-div-digits acl2::tp-value s14-div-signed-result
                     s14-div-magnitude s14-div-sign-and-magnitude unsigned-byte-p logext loghead))
    :do-not-induct t))))

(defthmd s14-iterative-final-register-is-the-actual-selected-bus
  (let ((rootp (s14-iterative-root-site-p pc)))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) prior) pc)
                  (integerp (s14-iterative-result-view rootp prior)))
      (equal (s14-native-store-result-projection 64 (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
             (s14-iterative-result-view rootp prior))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-iterative-site-has-the-correct-clock-and-bus-class
          s14-only-the-prior-pc-and-chosen-arithmetic-register-need-known-bits-for-the-actual-result-bus)
    :in-theory (union-theories '(s14-iterative-result-view s14-iterative-writeback-result-field
        s14-iterative-writeback-fields s14-scratch-stored-field-knownp s14-scratch-base-register-word
        s14-fitted-masked-word-is-binary-iff-the-low-width-is-binary (:e s14-scratch-selected-pc-field)
        (:e s14-scratch-selected-register-field) natp (:e nth) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not-induct t)))

(defund s14-iterative-M1-operands-match (rootp x d decoded ram rom tape)
  (let* ((reads (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape))
         (arg0 (cadar reads)))
    (if rootp (and (unsigned-byte-p 45 arg0) (equal x arg0))
      (let ((arg1 (cadadr reads)))
        (and (signed-byte-p 64 arg0) (unsigned-byte-p 64 arg1) (posp arg1)
             (equal (logext 64 x) arg0) (equal d arg1))))))

(local (defthmd s14-iterative-value-is-the-full-original-transaction-value
  (implies (and (booleanp rootp) (equal (caar decoded) (if rootp :isqrt :div))
                (s14-iterative-M1-operands-match rootp x d decoded ram rom tape))
    (equal (loghead 64 (if rootp (acl2::tp-value :isqrt (list (list :immediate x)))
                         (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
           (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
  :hints (("Goal" :cases ((equal rootp t))
    :in-theory (e/d (s14-iterative-M1-operands-match acl2::tp-transaction acl2::tp-value)
                    (acl2::tp-args acl2::tp-read acl2::tp-address acl2::tp-root-iter
                     acl2::rmq-div-rounded loghead)) :do-not-induct t))))

(local (defthmd s14-iterative-root-history-is-independent-of-the-divider-input
  (equal (s14-iterative-reference-view t index x d) (s14-iterative-reference-view t index x 0))
  :hints (("Goal" :in-theory (union-theories '(s14-iterative-reference-view) (theory 'minimal-theory))))))

(defthmd s14-all-20-iterative-sites-write-the-original-word-on-the-real-age-127-clock
  (let* ((rootp (s14-iterative-root-site-p pc))
         (env (s14-public-native-base 1 issue-rx issue-prior))
         (x (svex-eval (s14-iterative-request-numerator) env))
         (d (if rootp 0 (svex-eval (s14-iterative-request-denominator) env)))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (after-issue (s14-public-native-high issue-prior 1 issue-rx))
         (ready (s14-native-arithmetic-history after-issue ticks))
         (retire-prior (s14-native-arithmetic-history ready holds))
         (snapshot (mv-nth 1 (s14-native-half-clock retire-prior 0 1 retire-rx nil))))
    (implies (and (member-equal pc (append *s14-root-sites* *s14-div-sites*))
                  (bitp issue-rx) (bitp retire-rx)
                  (unsigned-byte-p (if rootp 45 64) x)
                  (s14-iterative-M1-operands-match rootp x d decoded ram rom tape)
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp :launch) env) 1)
                  (equal (len ticks) (if rootp 23 64))
                  (s14-iterative-phase-window-p pc rootp :tick 3 after-issue ticks)
                  (equal (len holds) (if rootp 101 60))
                  (s14-iterative-phase-window-p pc rootp :hold (+ 3 (len ticks)) ready holds)
                  (equal (svex-eval (s14-arithmetic-live-at pc 127)
                                    (s14-public-native-base 1 retire-rx retire-prior)) 1)
                  (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire-prior) pc))
      (let ((write-word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-iterative-result-view rootp retire-prior) write-word)
             (equal (s14-native-store-result-projection 64 snapshot) write-word)
             (equal (s14-iterative-valid-view rootp retire-prior) 1)))))
  :hints (("Goal" :cases ((s14-iterative-root-site-p pc))
    :use (s14-iterative-site-has-the-correct-clock-and-bus-class
          (:instance s14-iterative-request-launched-onto-the-original-digit-zero (prior issue-prior) (rx issue-rx))
          (:instance s14-iterative-root-history-is-independent-of-the-divider-input
            (index 0)
            (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx issue-prior)))
            (d (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx issue-prior))))
          (:instance s14-real-engine-tick-history-keeps-the-original-digit-prefix
            (index 0) (prior (s14-public-native-high issue-prior 1 issue-rx)) (rx-bits ticks)
            (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx issue-prior)))
            (d (if (s14-iterative-root-site-p pc) 0
                 (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx issue-prior)))))
          (:instance s14-iterative-actual-history-keeps-the-response-ready-for-writeback
            (age (+ 3 (len ticks))) (rx-bits holds)
            (prior (s14-native-arithmetic-history (s14-public-native-high issue-prior 1 issue-rx) ticks)))
          (:instance s14-iterative-final-register-is-the-actual-selected-bus
            (prior (s14-native-arithmetic-history
                     (s14-native-arithmetic-history (s14-public-native-high issue-prior 1 issue-rx) ticks) holds))
            (rx retire-rx))
          (:instance s14-iterative-final-digit-converts-to-the-original-M1-arithmetic-value
            (rootp (s14-iterative-root-site-p pc))
            (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx issue-prior)))
            (d (if (s14-iterative-root-site-p pc) 0
                 (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx issue-prior)))))
          (:instance s14-iterative-value-is-the-full-original-transaction-value
            (rootp (s14-iterative-root-site-p pc))
            (x (svex-eval (s14-iterative-request-numerator) (s14-public-native-base 1 issue-rx issue-prior)))
            (d (if (s14-iterative-root-site-p pc) 0
                 (svex-eval (s14-iterative-request-denominator) (s14-public-native-base 1 issue-rx issue-prior))))
            (decoded (list (nth pc *s14-pc-insns*) locals))))
    :in-theory
    (union-theories
     '(s14-iterative-M1-operands-match s14-iterative-root-site-p
       s14-iterative-result-view-is-the-fitted-word-in-the-register-record
       booleanp acl2::len-when-atom acl2::unicity-of-0 fix-of-number
       (:type-prescription len) (:type-prescription acl2::loghead-type)
       (:e append) (:e equal) (:e <) (:e binary-+) (:e unsigned-byte-p)
       (:e natp) (:e integerp) car-cons cdr-cons)
     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
