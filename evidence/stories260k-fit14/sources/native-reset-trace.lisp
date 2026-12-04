(in-package "SV")
(include-book "native-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-native-phase-has-output-triple
 (and (consp (s14-native-observed-rise physical pins))
      (consp (cdr (s14-native-observed-rise physical pins)))
      (consp (cddr (s14-native-observed-rise physical pins))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-observed-rise cdr-cons)
                              (theory 'minimal-theory)))))

(defthm s14-compulsory-physical-reset-is-the-first-inference-only-record
 (equal (car (acl2::stories260k-board-run-from-reset powerup history))
        '(((:uart-tx . 1)) ((:reset))))
 :hints (("Goal"
   :use ((:instance s14-physical-reset-sampling-emits-the-authenticated-record (edge 0) (ghost nil)))
   :expand ((s14-physical-history (cons '(0 1) history) (s14-native-cold powerup) nil 0))
   :in-theory (union-theories '(acl2::stories260k-board-run-from-reset s14-physical-record
                  s14-native-contact-snapshots s14-native-phase-has-output-triple
                  mv-nth (:e mv-nth) (:e zp) endp car-cons cdr-cons)
                  (theory 'minimal-theory)))))
