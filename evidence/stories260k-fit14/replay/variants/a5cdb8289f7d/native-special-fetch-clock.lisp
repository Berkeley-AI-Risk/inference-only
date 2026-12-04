; Relate a compiled operand contact to the two real fit14 clock edges.
(in-package "SV")

(include-book "native-fetch-reached-v2" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(defun s14-special-fetch-state-vars-p (vars)
  (if (endp vars) t
    (and (not (equal (svar-fix (car vars)) "service_rst_n"))
         (not (equal (svar-fix (car vars)) "uart_rx_d"))
         (not (svex-env-boundp (car vars) (cadddr (s14-machine-tables))))
         (s14-special-fetch-state-vars-p (cdr vars)))))

(local
 (defthmd s14-special-fetch-clock-input-lookup
   (equal (svex-env-lookup key (cons (cons pin word) env))
          (if (and (svar-p pin) (equal (svar-fix key) pin))
              (4vec-fix word)
            (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local
 (defthmd s14-special-fetch-sampled-state-vars-ignore-new-clock-inputs
   (implies (s14-special-fetch-state-vars-p vars)
     (svex-envs-agree vars (s14-public-native-base rst rx prior) prior))
   :hints (("Goal"
     :induct (s14-special-fetch-state-vars-p vars)
     :in-theory (union-theories '(s14-special-fetch-state-vars-p svex-envs-agree
          s14-public-native-base s14-public-base-env s14-special-fetch-clock-input-lookup
          svex-env-lookup-of-append endp car-cons cdr-cons (:e svar-p))
       (theory 'minimal-theory))))))

(defthmd s14-special-fetch-sampled-state-terms-ignore-new-clock-inputs
  (implies (s14-special-fetch-state-vars-p (svex-vars term))
    (equal (svex-eval term (s14-public-native-base rst rx prior))
           (svex-eval term prior)))
  :hints (("Goal"
    :use ((:instance svex-eval-when-envs-agree
            (x term) (env1 (s14-public-native-base rst rx prior)) (env2 prior)))
    :in-theory (union-theories '(s14-special-fetch-sampled-state-vars-ignore-new-clock-inputs)
       (theory 'minimal-theory)))))

(defund s14-special-fetch-risen-state-term (term)
  (let ((seq (car (s14-machine-tables))))
    (s14-public-rising-form (svex-subst term seq) seq (cadddr (s14-machine-tables)))))

(defthmd s14-special-fetch-risen-term-reads-the-actual-next-state
  (implies (bitp rx)
    (equal (svex-eval (s14-special-fetch-risen-state-term term)
                      (s14-public-native-base 1 rx prior))
           (svex-eval term (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use ((:instance s14-public-rising-form-meaning
            (rhs (svex-subst term (car (s14-machine-tables))))
            (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables))) (rst 1))
          s14-public-static-params-are-an-env)
    :in-theory (union-theories '(s14-special-fetch-risen-state-term
          s14-public-native-base s14-public-native-high s14-native-observed-rise
          s14-native-half-clock s14-public-base-env svex-eval-of-svex-subst
          (:e bitp) (:e mv-nth) mv-nth (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-special-fetch-risen-term-reaches-the-next-sampled-contact
  (implies (and (bitp rx) (s14-special-fetch-state-vars-p (svex-vars term)))
    (equal (svex-eval (s14-special-fetch-risen-state-term term)
                      (s14-public-native-base 1 rx prior))
           (svex-eval term (s14-public-native-base 1 next-rx (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use (s14-special-fetch-risen-term-reads-the-actual-next-state
          (:instance s14-special-fetch-sampled-state-terms-ignore-new-clock-inputs
            (rst 1) (rx next-rx) (prior (s14-public-native-high prior 1 rx))))
    :in-theory (theory 'minimal-theory))))

(defthmd s14-special-fetch-packed-contact-preserves-the-known-width
  (let ((word (svex-eval (s14-arithmetic-source-word field) env))
        (layout (assoc-equal field (s14-delivery-packed-field-layout))))
    (implies (and layout (unsigned-byte-p (cadr layout) word))
      (equal (s14-fast-source-word field (s14-fast-age-two-payload env)) word)))
  :hints (("Goal"
    :use s14-intake-packed-source-field-is-the-fitted-contact
    :in-theory (union-theories '(acl2::loghead-identity unsigned-byte-p integer-range-p ifix)
       (theory 'minimal-theory)))))

(defthmd s14-special-fetch-known-rom-contact-supplies-the-signed-payload
  (let* ((field (if (eq role :weights) "weights" "rotary"))
         (width (if (eq role :weights) 10 16))
         (word (svex-eval (s14-arithmetic-source-word field) env)))
    (implies (and (or (eq role :weights) (eq role :rotary))
                  (unsigned-byte-p width word))
      (and (equal (svex-eval (s14-fast-source-ready role) env) 1)
           (equal (s14-fast-role-value role (s14-fast-age-two-payload env))
                  (logext width word)))))
  :hints (("Goal"
    :cases ((eq role :weights))
    :use ((:instance s14-special-fetch-packed-contact-preserves-the-known-width
            (field (if (eq role :weights) "weights" "rotary")))
          (:instance s14-arithmetic-eval-known-word
            (term (s14-arithmetic-source-word (if (eq role :weights) "weights" "rotary")))))
    :in-theory (union-theories '(s14-fast-source-ready s14-fast-role-value s14-role-name
          s14-delivery-packed-field-layout unsigned-byte-p integer-range-p
          (:e equal) (:e assoc-equal) (:e endp) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-special-fetch-pre-word (lane)
  (s14-effect-word-expression (nth 6 lane)))

(defund s14-special-fetch-post-word (lane)
  (s14-fetch-compiled-post-vector (nth 6 lane)))

(defthmd s14-special-fetch-pre-word-is-the-signed-or-unsigned-observer-word
  (let* ((word (svex-eval (s14-special-fetch-pre-word lane) (s14-public-native-base 1 rx prior)))
         (wires (nth 6 lane)) (width (len wires)))
    (implies (and (s14-effect-word-contacts-listed wires) (unsigned-byte-p width word))
      (equal (s14-lane-word lane nil (s14-public-native-pre prior 1 rx))
             (if (equal (nth 8 lane) 0) word (logext width word)))))
  :hints (("Goal"
    :use ((:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
            (wires (nth 6 lane)) (rst 1)))
    :in-theory (union-theories '(s14-special-fetch-pre-word s14-lane-word
          s14-snapshot-classify-strobes unsigned-byte-p integer-range-p natp
          (:e equal) (:e natp))
       (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-special-fetch-post-word-is-the-signed-or-unsigned-observer-word
  (let* ((word (svex-eval (s14-special-fetch-post-word lane) (s14-public-native-base 1 rx prior)))
         (wires (nth 6 lane)) (width (len wires)))
    (implies (and (bitp rx) (s14-fetch-post-contacts-listed wires) (unsigned-byte-p width word))
      (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx))
             (if (equal (nth 8 lane) 0) word (logext width word)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-compiled-post-vector-preserves-the-observer-word (wires (nth 6 lane))))
    :in-theory (union-theories '(s14-special-fetch-post-word s14-lane-word
          s14-snapshot-classify-strobes unsigned-byte-p integer-range-p natp
          (:e equal) (:e natp))
       (theory 'minimal-theory))
    :do-not-induct t)))
