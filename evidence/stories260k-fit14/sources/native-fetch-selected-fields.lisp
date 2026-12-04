; The dispatcher needs the numeric weight address or the old A operand.
(in-package "SV")

(include-book "native-fetch-observer-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-exp-observer-meaning" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-original-immutable-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (make-event
   (b* ((lhs (nth 20 (s14-snapshot-field-equations)))
        (rhs (s14-fetch-exp-operand-term))
        (masks *s14-exp-operand-prior-masks*)
        (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) masks)))
     (value
      `(defthmd s14-fetch-board-a-cone-is-the-exp-operand-cone
         (implies (svex-env-boolmasks-ok env *s14-exp-operand-prior-masks*)
           (equal (svex-eval (nth 20 (s14-snapshot-field-equations)) env)
                  (svex-eval (s14-fetch-exp-operand-term) env)))
         :hints (("Goal"
           :use ((:instance s14-public-verified-outputs-agree
                   (lhs (nth 20 (s14-snapshot-field-equations)))
                   (rhs (s14-fetch-exp-operand-term)) (masks *s14-exp-operand-prior-masks*)
                   (proof ',proof)))
           :in-theory (union-theories '((:e s14-snapshot-field-equations)
                 (:e s14-fetch-exp-operand-term) (:e s14-public-bit-difference)
                 (:e nth) (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
              (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))))))

(defthmd s14-qualified-exp-operand-types-the-fitted-dispatch-field
  (implies (and (eq (s14-effect-fetch-bank-family pc age) :exp)
                (s14-fetch-exp-qualified-request-p prior rx))
    (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
  :hints (("Goal"
    :use ((:instance s14-event-routed-nth-of-terms (i 20) (terms (s14-snapshot-field-equations))
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fetch-board-a-cone-is-the-exp-operand-cone
            (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-fetch-selected-field-known-p s14-snapshot-board-fields
          s14-fetch-exp-qualified-request-p s14-fetch-exp-operand-bits unsigned-byte-p integer-range-p
          (:e len) (:e s14-snapshot-field-equations) (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-board-weight-field-is-the-measured-address-cone
   (equal (nth 19 (s14-snapshot-board-fields env))
          (svex-eval (s14-fetch-physical-rom-address-term :weights) env))
   :hints (("Goal"
     :use ((:instance s14-event-routed-nth-of-terms
             (i 19) (terms (s14-snapshot-field-equations))))
     :in-theory (union-theories '(s14-snapshot-board-fields s14-fetch-physical-rom-address-term
                   (:e natp) (:e <) (:e len) (:e s14-snapshot-field-equations) (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-selected-fitted-weight-address-supplies-the-dispatch-field
  (b* ((base (s14-public-native-base 1 rx prior))
       (pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (natp pc) (< pc 104)
                  (4vec-p (nth 4 (m5d-vg-cursor-view prior)))
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks :weights))
                  (integerp (car (s14-fetch-physical-instruction-rom-addresses prior rx))))
      (implies (eq (s14-effect-fetch-bank-family pc age) :weights)
        (s14-fetch-selected-field-known-p pc age base))))
  :hints (("Goal"
    :use ((:instance s14-fetch-board-weight-field-is-the-measured-address-cone
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-fetch-full-fitted-rom-address-is-its-issued-clock-address (family :weights)))
    :in-theory (union-theories '(s14-fetch-selected-field-known-p
          (:e equal) (:e member-equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-selected-original-weight-operand-types-the-fitted-dispatch-field
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (base (s14-public-native-base 1 rx prior)))
    (implies (and (natp pc) (< pc 104)
                  (eq (s14-effect-fetch-bank-family pc age) :weights)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks :weights))
                  (if (equal age 0)
                      (and (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                           (eq (s14-read-bank arg) :weights))
                    (eq (car (nth pc *s14-pc-insns*)) :embed)))
      (s14-fetch-selected-field-known-p pc age base)))
  :hints (("Goal"
    :cases ((equal (nth 3 (m5d-vg-cursor-view prior)) 0))
    :use ((:instance s14-selected-fitted-weight-address-supplies-the-dispatch-field
            (age (nth 3 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-compiled-immutable-instruction-selects-the-exact-reference-address
            (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (token (svex-eval (s14-fetch-original-physical-token-term)
                              (s14-public-native-base 1 rx prior))))
          (:instance s14-fetch-compiled-embedding-selects-the-exact-token-and-column
            (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (token (svex-eval (s14-fetch-original-physical-token-term)
                              (s14-public-native-base 1 rx prior)))))
    :in-theory (union-theories '(s14-fetch-clock-rom-address-domain
          s14-fetch-physical-instruction-rom-addresses s14-in-address-domain
          unsigned-byte-p integer-range-p 4vec-p (:e equal) (:e member-equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-fetch-dispatch-inputs-p (prior rx weight-arg)
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (base (s14-public-native-base 1 rx prior)))
    (case (s14-effect-fetch-bank-family pc age)
      (:weights
       (and (s14-fetch-clock-rom-address-domain prior rx)
            (s14-fetch-address-clock-selected-p :weights prior rx)
            (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks :weights))
            (if (equal age 0)
                (and (member-equal weight-arg (cddr (nth pc *s14-pc-insns*)))
                     (eq (s14-read-bank weight-arg) :weights))
              (eq (car (nth pc *s14-pc-insns*)) :embed))))
      (:exp (s14-fetch-exp-qualified-request-p prior rx))
      (otherwise t))))

(defthmd s14-only-selected-indexed-fetches-need-dispatch-inputs
  (b* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (natp pc) (< pc 104) (s14-fetch-dispatch-inputs-p prior rx weight-arg))
      (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))))
  :hints (("Goal"
    :use ((:instance s14-selected-original-weight-operand-types-the-fitted-dispatch-field
            (arg weight-arg))
          (:instance s14-qualified-exp-operand-types-the-fitted-dispatch-field
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fetch-dispatch-inputs-p s14-fetch-selected-field-known-p
          (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-original-fetch-with-a-typed-dispatch-field-qualifies-the-observer
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pins (list 1 rx))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
      (and (s14-fetch-qualified-observer-phase-p prior rx ref)
           (s14-fetch-reference-cursor-aligned-p prior ref))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx)))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx)))
          (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx)))
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner)
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
          s14-joint-public-and-storage-alignment s14-joint-service-agrees (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
