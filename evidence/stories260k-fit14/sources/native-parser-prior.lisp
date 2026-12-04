(in-package "SV")
(include-book "native-parser-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rx-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthm s14-parser-lookup-of-pin-binding
   (equal (svex-env-lookup key (cons (cons name word) env))
          (if (and (svar-p name) (equal (svar-fix key) name))
              (4vec-fix word)
            (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(defthmd s14-fitted-parser-view-is-from-the-previous-board-registers
  (equal (s14-native-parser-view (s14-public-native-base rst rx prior))
         (s14-native-parser-view prior))
  :hints (("Goal" :in-theory
    (union-theories '(s14-native-parser-view s14-public-read-fields
                      s14-rx-eval-register-view-word
                      s14-public-native-base s14-public-base-env
                      s14-parser-lookup-of-pin-binding svex-env-lookup-of-append
                      (:e s14-public-register-key) (:e svar-fix) (:e svar-p) (:e equal)
                      (:e s14-machine-tables) (:e svex-env-boundp) (:e car) (:e cdr)
                      member-equal (:e member-equal) car-cons cdr-cons endp)
                     (theory 'minimal-theory))
    :do-not-induct t)))
