(in-package "SV")
(include-book "native-machine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defthmd s14-native-half-returns-environments
 (and (svex-env-p (mv-nth 0 (s14-native-half-clock prior level rst rx postp)))
      (svex-env-p (mv-nth 1 (s14-native-half-clock prior level rst rx postp))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-half-clock svex-env-p-of-svex-alist-eval
          mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s14-native-contact-snapshots-are-environments
 (let ((probes (s14-native-contact-snapshots powerup pins)))
   (and (svex-env-p (car probes)) (svex-env-p (cadr probes))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-contact-snapshots s14-native-observed-rise
          s14-native-half-returns-environments s14-half-clock-has-pair-shape
          mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
