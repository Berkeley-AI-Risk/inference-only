(in-package "SV")
(include-book "native-joint-command-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-tape-counter-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local
 (defthmd s14-tape-small-counter-is-its-raw-delayed-slice
   (equal (s14-physical-owner-field :cached prior)
          (4vec-concat 7 (svex-env-lookup (s14-public-register-key "cached") prior) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-physical-owner-field s14-public-control-word s14-public-limit-term
           (:e s14-public-mode-location) svex-eval svexlist-eval svex-apply)
        (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-known-raw-cache-mask-qualifies-the-seven-bit-slice
   (implies (4vec-boolmaskp word 255)
     (unsigned-byte-p 7 (4vec-concat 7 word 0)))
   :hints (("Goal"
     :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec 4vec->upper 4vec->lower
                        2vec-p 2vec->val unsigned-byte-p integer-range-p))
    (bitops::logbitp-reasoning))))

(defthmd s14-legal-fitted-prior-state-has-a-seven-bit-raw-cache-count
  (implies (s14-native-legal-control-statep prior)
    (unsigned-byte-p 7 (s14-physical-owner-field :cached prior)))
  :hints (("Goal"
    :use (s14-tape-small-counter-is-its-raw-delayed-slice
          (:instance svex-env-check-boolmasks-correct
            (env prior) (boolmasks (cdr *s14-fitted-completion-inputs*)))
          (:instance svex-env-boolmasks-ok-necc
            (v (s14-public-register-key "cached")) (env prior)
            (boolmasks (cdr *s14-fitted-completion-inputs*)))
          (:instance s14-known-raw-cache-mask-qualifies-the-seven-bit-slice
            (word (svex-env-lookup (s14-public-register-key "cached") prior))))
    :in-theory (union-theories '(s14-native-legal-control-statep s14-native-previous-controls-known
                  (:e s14-public-register-key) (:e svar-boolmasks-lookup) (:e svar-boolmasks-p) (:e cdr))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joint-noncancelled-command-samples-the-original-tape-write
  (let* ((rx (cadr pins))
         (writep (if (or (equal (acl2::m5ds-phase pins ref) :append)
                         (m5ds-source-commit pins rom ref)) 1 0)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (not (member-eq (acl2::m5ds-phase pins ref) '(:reset :clear))))
      (equal (svex-env-lookup "chip/service/n135_3" (s14-public-native-pre prior 1 rx)) writep)))
  :hints (("Goal"
    :use (s14-joint-service-supplies-the-released-owner-and-engine-inputs
          s14-joint-noncancelled-command-samples-the-literal-source-done
          m5ds-all-tape-ownership-ports-and-the-literal-source-command-follow-from-old-public-fields
          (:instance m5d-tape-native-strobe-is-exactly-good-append-or-completion (rx (cadr pins)))
          (:instance m5d-tape-native-write-enable-is-the-real-service-strobe (rx (cadr pins)))
          (:instance s14-routed-probe-reads-the-actual-released-snapshot-contact
            (wire "chip/service/n135_3") (rx (cadr pins)))
          (:instance s14-routed-probe-reads-the-actual-released-snapshot-contact
            (wire "chip/service/done_Z") (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
        m5ds-tape-phase-inputs m5d-tap-service-write-typed m5d-tap-index-p m5d-kv-entry-length natp (:type-prescription len)
        (:e s14-machine-tables) (:e svex-lookup) (:e bitp) (:e equal)
        member-equal (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
