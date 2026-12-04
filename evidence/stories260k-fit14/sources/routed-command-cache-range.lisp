(in-package "SV")
(include-book "routed-command-step-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(defund m5ds-old-public-cache-agreement (prior ref)
 (equal (nth 3 (s14-fitted-public-mode prior)) (nfix (acl2::tp-get :cached ref))))
(local (defthmd m5ds-previous-cached-register-has-seven-known-bits
 (implies (s14-native-previous-controls-known prior)
   (4vec-boolmaskp (svex-env-lookup (s14-public-register-key "cached") prior) 255))
 :hints (("Goal" :in-theory (union-theories '(s14-native-previous-controls-known svex-env-check-boolmasks
        (:e s14-public-register-key) (:e svar-p) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-seven-fixed-native-bits-form-a-bounded-number
 (implies (4vec-boolmaskp val 255) (unsigned-byte-p 7 (4vec-concat 7 val 0)))
 :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec->upper 4vec->lower 4vec))
          (bitops::logbitp-reasoning))))
(local (defthmd m5ds-legal-mode-has-the-true-model-range
 (let* ((mode (s14-fitted-public-mode prior)) (cached (nth 3 mode)) (length (caddr mode)))
  (implies (and (s14-native-legal-control-statep prior) (< 0 length) (< length 129))
    (and (unsigned-byte-p 7 (m5d-kv-entry-cached prior)) (equal length (m5d-kv-entry-length prior))
       (equal cached (m5d-kv-entry-cached prior)) (< (m5d-kv-entry-cached prior) length))))
 :hints (("Goal" :use (m5ds-previous-cached-register-has-seven-known-bits
         (:instance m5ds-seven-fixed-native-bits-form-a-bounded-number (val (svex-env-lookup (s14-public-register-key "cached") prior))))
      :in-theory (e/d (s14-native-legal-control-statep s14-mode-valid s14-fitted-public-mode s14-public-cache-view
        m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words m5d-kv-entry-cached m5d-kv-entry-count)
       (s14-physical-owner-field s14-native-previous-controls-known s14-frontp s14-native-front-view
        m5d-kv-entry-length 4vec-concat svex-env-lookup s14-public-register-key))
      :do-not-induct t))))
(local (defthmd m5ds-owner-mode-length-is-the-raw-count
 (equal (caddr (s14-fitted-public-mode prior)) (m5d-kv-entry-length prior))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-public-mode m5ds-raw-busy-serializer-length-and-cache-are-the-original-public-ownership-words
       car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd m5ds-actual-launch-is-in-the-exact-cached-range-of-the-old-service
 (let* ((length (m5d-kv-entry-length prior)) (cached (m5d-kv-entry-cached prior)))
  (implies (and (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref)
       (m5ds-old-public-cache-agreement prior ref) (equal (acl2::m5ds-phase pins ref) :launch))
    (and (integerp length) (< 0 length) (<= length 128)
         (equal cached (nfix (acl2::tp-get :cached ref))) (equal length (len (acl2::tp-get :tape ref)))
         (unsigned-byte-p 7 cached) (< cached length))))
 :hints (("Goal" :use (m5ds-legal-mode-has-the-true-model-range
       (:instance acl2::m5ds-phase-launch-has-admitted-length (acl2::pins pins) (acl2::s ref)))
    :in-theory (e/d (m5ds-owner-mode-length-is-the-raw-count m5ds-old-public-cache-agreement m5ds-five-previous-owner-fields)
       (s14-native-legal-control-statep m5d-kv-entry-length m5d-kv-entry-cached s14-fitted-public-mode
        acl2::m5ds-phase acl2::tp-get m5d-kv-entry-count s14-prefix))
      :do-not-induct t)))
