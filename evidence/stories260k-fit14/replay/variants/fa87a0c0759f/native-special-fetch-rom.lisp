; Carry the selected signed PROM word through its physical response and W10 selector.
(in-package "SV")

(include-book "native-special-fetch-rom-checks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(defun s14-special-rom-bank-p (role bank)
  (cond ((eq role :weights) (and (natp bank) (< bank 16)))
        ((eq role :rotary) (equal bank 0))
        (t nil)))

(defun s14-special-rom-lane-index (role bank)
  (if (eq role :weights) (+ 27 (nfix bank)) 43))

(defun s14-special-rom-width (role)
  (if (eq role :weights) 10 16))

(defthmd s14-special-rom-lane-is-the-fitted-signed-event-lane
  (b* ((lane (s14-special-rom-lane role bank))
       (wires (nth 6 lane)) (index (s14-special-rom-lane-index role bank)))
    (implies (s14-special-rom-bank-p role bank)
      (and (equal lane (nth index acl2::*s14-native-event-lanes*))
           (consp lane) (equal (car lane) role)
           (natp index) (< index (len acl2::*s14-native-event-lanes*))
           (equal (len wires) (s14-special-rom-width role))
           (equal (nth 8 lane) 1) (stringp (nth 2 lane))
           (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))
           (s14-effect-word-contacts-listed wires)
           (s14-fetch-post-contacts-listed wires)
           (s14-special-fetch-state-vars-p (svex-vars (s14-special-fetch-pre-word lane))))))
  :hints (("Goal"
    :cases ((equal bank 0) (equal bank 1) (equal bank 2) (equal bank 3)
            (equal bank 4) (equal bank 5) (equal bank 6) (equal bank 7)
            (equal bank 8) (equal bank 9) (equal bank 10) (equal bank 11)
            (equal bank 12) (equal bank 13) (equal bank 14) (equal bank 15))
    :in-theory (union-theories '(s14-special-rom-bank-p s14-special-rom-lane-index s14-special-rom-lane
          s14-special-rom-width natp (:e s14-fetch-weight-lane) (:e s14-fetch-rotary-lane)
          (:e s14-special-fetch-pre-word) (:e s14-effect-word-contacts-listed)
          (:e s14-fetch-post-contacts-listed) (:e s14-special-fetch-state-vars-p)
          (:e svex-vars) (:e svex-lookup) (:e s14-machine-tables) (:e stringp)
          (:e cdr) (:e nfix) (:e nth) (:e len) (:e equal) (:e <)
          (:e binary-+) (:e consp) (:e natp) (:e car))
       (theory 'minimal-theory))
    :do-not-induct t)))

(local
 (defthm s14-special-holder-frame-is-one-shared-comparison
   (equal (s14-special-rom-contact-miter :save :weights bank)
          (s14-special-rom-contact-miter :save :weights 0))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(s14-special-rom-contact-miter
           s14-special-rom-check-inputs s14-special-rom-check-terms (:e equal))
        (theory 'minimal-theory))))))

(local
 (defthm s14-special-rom-checked-miter-is-zero
   (implies (and (s14-special-rom-bank-p role bank)
                 (or (member-eq kind '(:capture :frame :mux))
                     (and (eq role :weights) (member-eq kind '(:select :save)))))
     (equal (svex-eval (s14-special-rom-contact-miter kind role bank) env) 0))
   :rule-classes nil
   :hints (("Goal"
     :use (s14-fitted-rotary-capture-frame-and-intake-mux-are-checked
           s14-fitted-w10-capture-frame-mux-and-holder-are-checked
           s14-fitted-weight-holder-frames-with-the-real-requests-off
           s14-special-holder-frame-is-one-shared-comparison)
     :in-theory (union-theories '(s14-special-rom-bank-p member-equal (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
  (let ((pair (s14-special-rom-check-terms kind role bank))
        (inputs (s14-special-rom-check-inputs kind role bank)))
    (implies (and (s14-special-rom-bank-p role bank)
                  (or (member-eq kind '(:capture :frame :mux))
                      (and (eq role :weights) (member-eq kind '(:select :save))))
                  (equal (svex-eval (s14-arithmetic-and inputs) env) 1))
      (equal (svex-eval (car pair) env) (svex-eval (cadr pair) env))))
  :hints (("Goal"
    :use s14-special-rom-checked-miter-is-zero
    :in-theory (union-theories '(s14-special-rom-contact-miter
          s14-effect-fit-selects-on-real-four-valued-equality
          s14-public-bit-difference-means-unequal s14-reached-arithmetic-eval-integer (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-special-rom-sampled-capture-p (role bank prior rx)
  (let* ((lane (s14-special-rom-lane role bank))
         (env (s14-public-native-base 1 rx prior))
         (word (svex-eval (s14-special-fetch-post-word lane) env)))
    (and (s14-special-rom-bank-p role bank) (bitp rx)
         (equal (svex-eval (s14-special-rom-request role bank) env) 1)
         (unsigned-byte-p (s14-special-rom-width role) word))))

(defund s14-special-rom-sampled-quiet-p (role bank prior rx)
  (let ((env (s14-public-native-base 1 rx prior)))
    (and (s14-special-rom-bank-p role bank) (bitp rx)
         (equal (svex-eval (s14-special-rom-request role bank) env) 0)
         (implies (eq role :weights) (equal (svex-eval (s14-special-weight-no-requests) env) 1)))))

(defund s14-special-rom-saved-p (role bank prior rx word)
  (let* ((lane (s14-special-rom-lane role bank))
         (env (s14-public-native-base 1 rx prior)))
    (and (unsigned-byte-p (s14-special-rom-width role) word)
         (equal (svex-eval (s14-special-fetch-pre-word lane) env) word)
         (implies (eq role :weights) (equal (svex-eval (s14-special-weight-holder) env) bank)))))

(defthmd s14-special-rom-capture-installs-the-observed-word-and-its-selector
  (let* ((lane (s14-special-rom-lane role bank))
         (word (svex-eval (s14-special-fetch-post-word lane) (s14-public-native-base 1 rx prior))))
    (implies (s14-special-rom-sampled-capture-p role bank prior rx)
      (and (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx))
                  (logext (s14-special-rom-width role) word))
           (s14-special-rom-saved-p role bank (s14-public-native-high prior 1 rx) next-rx word))))
  :hints (("Goal"
    :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
          (:instance s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
            (kind :capture) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
            (kind :select) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-special-fetch-post-word-is-the-signed-or-unsigned-observer-word
            (lane (s14-special-rom-lane role bank)))
          (:instance s14-special-fetch-risen-term-reaches-the-next-sampled-contact
            (term (s14-special-fetch-pre-word (s14-special-rom-lane role bank))))
          (:instance s14-special-fetch-risen-term-reaches-the-next-sampled-contact
            (term (s14-special-weight-holder))))
    :in-theory (union-theories '(s14-special-rom-sampled-capture-p s14-special-rom-saved-p
          s14-special-rom-check-terms s14-special-rom-check-inputs
          s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
          s14-reached-arithmetic-eval-integer s14-arithmetic-and s14-reached-arithmetic-eval-and
          s14-special-rom-bank-p natp unsigned-byte-p integer-range-p bitp
          (:e s14-special-weight-holder) (:e svex-vars) (:e s14-special-fetch-state-vars-p)
          (:e endp) (:e equal) (:e member-equal) (:e natp) (:e expt) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-special-rom-disabled-clock-keeps-the-selected-word-and-selector
  (implies (and (s14-special-rom-saved-p role bank prior rx word)
                (s14-special-rom-sampled-quiet-p role bank prior rx))
    (s14-special-rom-saved-p role bank (s14-public-native-high prior 1 rx) next-rx word))
  :hints (("Goal"
    :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
          (:instance s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
            (kind :frame) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
            (kind :save) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-special-fetch-risen-term-reaches-the-next-sampled-contact
            (term (s14-special-fetch-pre-word (s14-special-rom-lane role bank))))
          (:instance s14-special-fetch-risen-term-reaches-the-next-sampled-contact
            (term (s14-special-weight-holder))))
    :in-theory (union-theories '(s14-special-rom-saved-p s14-special-rom-sampled-quiet-p
          s14-special-rom-check-terms s14-special-rom-check-inputs
          s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
          s14-reached-arithmetic-eval-integer s14-arithmetic-and s14-reached-arithmetic-eval-and
          s14-special-rom-bank-p natp unsigned-byte-p integer-range-p bitp
          (:e s14-special-weight-holder) (:e svex-vars) (:e s14-special-fetch-state-vars-p)
          (:e endp) (:e equal) (:e member-equal) (:e natp) (:e expt) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-special-rom-mux-delivers-the-held-lane-to-the-packed-payload
  (let* ((env (s14-public-native-base 1 rx prior))
         (value (logext (s14-special-rom-width role) word)))
    (implies (and (s14-special-rom-bank-p role bank)
                  (s14-special-rom-saved-p role bank prior rx word))
      (and (equal (svex-eval (s14-fast-source-ready role) env) 1)
           (equal (s14-fast-role-value role (s14-fast-age-two-payload env)) value)
           (equal (s14-lane-word (s14-special-rom-lane role bank) nil
                                  (s14-public-native-pre prior 1 rx)) value))))
  :hints (("Goal"
    :use (s14-special-rom-lane-is-the-fitted-signed-event-lane
          (:instance s14-special-rom-checked-contacts-equal-when-the-selected-guards-hold
            (kind :mux) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-special-fetch-pre-word-is-the-signed-or-unsigned-observer-word
            (lane (s14-special-rom-lane role bank)))
          (:instance s14-special-fetch-known-rom-contact-supplies-the-signed-payload
            (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-special-rom-saved-p s14-special-rom-bank-p
          s14-special-rom-check-terms s14-special-rom-check-inputs s14-special-rom-operand
          s14-special-rom-width s14-arithmetic-and s14-reached-arithmetic-eval-and
          s14-arithmetic-eval-case-equal s14-arithmetic-eval-known-word
          s14-reached-arithmetic-eval-integer unsigned-byte-p integer-range-p natp bitp
          (:e endp) (:e equal) (:e member-equal) (:e natp) (:e expt) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-age-zero-rom-capture-and-age-one-hold-supply-the-special-intake
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (lane (s14-special-rom-lane role bank))
       (value (s14-lane-word lane nil (s14-public-native-post prior 1 rx0))))
    (implies (and (s14-special-rom-sampled-capture-p role bank prior rx0)
                  (s14-special-rom-sampled-quiet-p role bank middle rx1))
      (and (s14-intake-special-source-p role 0 prior rx0 rx1 rx2 value)
           (equal (s14-lane-word lane nil (s14-public-native-pre issue 1 rx2)) value))))
  :hints (("Goal"
    :use ((:instance s14-special-rom-capture-installs-the-observed-word-and-its-selector
            (rx rx0) (next-rx rx1))
          (:instance s14-special-rom-disabled-clock-keeps-the-selected-word-and-selector
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (next-rx rx2)
            (word (svex-eval (s14-special-fetch-post-word (s14-special-rom-lane role bank))
                              (s14-public-native-base 1 rx0 prior))))
          (:instance s14-special-rom-mux-delivers-the-held-lane-to-the-packed-payload
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
            (word (svex-eval (s14-special-fetch-post-word (s14-special-rom-lane role bank))
                              (s14-public-native-base 1 rx0 prior))))
          (:instance s14-special-rom-mux-delivers-the-held-lane-to-the-packed-payload
            (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2)
            (word (svex-eval (s14-special-fetch-post-word (s14-special-rom-lane role bank))
                              (s14-public-native-base 1 rx0 prior)))))
    :in-theory (union-theories '(s14-special-rom-sampled-capture-p s14-special-rom-bank-p
          s14-intake-age-two-state s14-intake-special-source-p (:e equal) (:e member-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-age-one-weight-capture-supplies-embedding-at-the-physical-issue-edge
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (lane (s14-special-rom-lane :weights bank))
       (value (s14-lane-word lane nil (s14-public-native-post middle 1 rx1))))
    (implies (s14-special-rom-sampled-capture-p :weights bank middle rx1)
      (and (s14-intake-special-source-p :weights 1 prior rx0 rx1 rx2 value)
           (equal (s14-lane-word lane nil (s14-public-native-pre issue 1 rx2)) value))))
  :hints (("Goal"
    :use ((:instance s14-special-rom-capture-installs-the-observed-word-and-its-selector
            (role :weights) (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (next-rx rx2))
          (:instance s14-special-rom-mux-delivers-the-held-lane-to-the-packed-payload
            (role :weights) (prior (s14-intake-age-two-state prior rx0 rx1)) (rx rx2)
            (word (svex-eval (s14-special-fetch-post-word (s14-special-rom-lane :weights bank))
                              (s14-public-native-base 1 rx1 (s14-public-native-high prior 1 rx0))))))
    :in-theory (union-theories '(s14-special-rom-sampled-capture-p s14-intake-age-two-state
          s14-intake-special-source-p (:e equal) (:e member-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
