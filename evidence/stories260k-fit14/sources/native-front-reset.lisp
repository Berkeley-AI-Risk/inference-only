(in-package "SV")
(include-book "native-front-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-parser-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-rx-projection-matches-the-reset-field-slice
   (implies (and (natp width) (4vec-p word))
     (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core
                        4vec-zero-ext 4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
            :do-not-induct t))))

(local
 (defthm s14-frontend-prior-register-is-a-four-vector
   (4vec-p (svex-env-lookup key env))))

(local
 (defthmd s14-fitted-rx-words-are-the-first-eight-startup-fields
   (equal (s14-fitted-receiver-view env)
          (take 8 (s14-select-native-state *s14-reset-public-physical-words* env)))
   :hints (("Goal" :in-theory
     (union-theories '(s14-fitted-receiver-view s14-public-read-fields
         s14-rx-eval-register-view-word s14-select-native-state s14-native-state-slice
         s14-frontend-prior-register-is-a-four-vector s14-rx-projection-matches-the-reset-field-slice
         s14-public-register-key take (:e nth) (:e nfix) (:e natp) (:e binary-+) (:e zp)
         member-equal (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons endp)
       (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-native-serial-frontend-has-its-m1-reset-state
   (implies (bitp rx)
     (equal (s14-native-front-view (s14-reset-state-actual old rx)) *s14-reset-front*))
   :hints (("Goal" :use (s14-actual-native-parser-starts-with-no-partial-packet
          s14-fitted-receiver-parser-and-transmitter-start-in-reset-state
          (:instance s14-fitted-rx-words-are-the-first-eight-startup-fields
                 (env (s14-reset-state-actual old rx))))
     :in-theory (union-theories '(s14-native-front-view (:e take)) (theory 'minimal-theory))
     :do-not-induct t)))
