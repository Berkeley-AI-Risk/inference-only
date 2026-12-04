(in-package "SV")
(include-book "native-parser-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-parser-zero-offset-slice-agrees-with-projected-field
   (implies (and (natp width) (4vec-p word))
     (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core
                      4vec-zero-ext 4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
                   :do-not-induct t))))

(local
 (defthmd s14-parser-eval-projected-field
   (implies (member-equal (caddr row) '(3 8))
     (equal (svex-eval (s14-public-previous-term row) env)
            (4vec-concat (caddr row)
                         (svex-env-lookup (s14-public-register-key (cadr row)) env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-previous-term s14-public-limit-term
                               member-equal svex-eval svexlist-eval svex-apply)))))

(local (defthm s14-parser-state-lookup-is-a-native-vector
  (4vec-p (svex-env-lookup key env))))

(local
 (defthmd s14-parser-view-is-five-reset-projections
   (equal (s14-native-parser-view env)
          (take 5 (nthcdr 8 (s14-select-native-state *s14-reset-public-physical-words* env))))
   :hints (("Goal" :in-theory
            (union-theories '(s14-native-parser-view s14-public-read-fields s14-parser-eval-projected-field
                s14-select-native-state s14-native-state-slice s14-public-register-key
                s14-parser-zero-offset-slice-agrees-with-projected-field
                s14-parser-state-lookup-is-a-native-vector
                take nthcdr (:e nth) (:e nfix) (:e natp) (:e binary-+) (:e zp)
                member-equal (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons endp)
              (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-actual-native-parser-starts-with-no-partial-packet
  (implies (bitp rx)
    (equal (s14-native-parser-view (s14-reset-state-actual old rx))
           '(0 0 0 0 0)))
  :hints (("Goal" :use (s14-fitted-receiver-parser-and-transmitter-start-in-reset-state
                        (:instance s14-parser-view-is-five-reset-projections
                          (env (s14-reset-state-actual old rx))))
            :in-theory (union-theories '((:e take) (:e nthcdr)) (theory 'minimal-theory))
            :do-not-induct t)))
