(in-package "SV")
(include-book "native-lower" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defthmd s14-fully-known-physical-probe-agrees-in-every-refinement
 (implies (and (svex-env-<<= lower real) (bitp (svex-env-lookup name lower)))
   (equal (svex-env-lookup name real) (svex-env-lookup name lower)))
 :hints (("Goal" :use ((:instance svex-env-<<=-necc (x lower) (y real) (var name)))
          :in-theory (e/d (4vec-<<=-2vec 2vec-p 4vec-equiv) (svex-env-<<=-necc)))))
(defthmd s14-known-contact-lookup-is-its-raw-snapshot-entry
 (implies (and (svex-env-p env) (stringp name) (bitp (svex-env-lookup name env)))
    (equal (cdr (hons-assoc-equal name env)) (svex-env-lookup name env)))
 :hints (("Goal" :in-theory (enable svex-env-lookup svar-fix))))
(defthmd s14-fully-known-native-sample-survives-raw-lookup
 (implies (and (svex-env-<<= lower real) (svex-env-p real) (stringp name)
               (bitp (svex-env-lookup name lower)))
  (equal (cdr (hons-assoc-equal name real)) (svex-env-lookup name lower)))
 :hints (("Goal" :use (s14-fully-known-physical-probe-agrees-in-every-refinement
                       (:instance s14-known-contact-lookup-is-its-raw-snapshot-entry (env real)))
          :in-theory (theory 'minimal-theory))))
