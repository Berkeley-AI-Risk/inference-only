(in-package "SV")
(include-book "native-public-mode-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-owner-zero-based-reset-slice
   (implies (and (natp width) (4vec-p word))
     (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
   :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core
                    4vec-zero-ext 4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
                   :do-not-induct t))))

(local
 (defthm s14-owner-reset-field-lookup-gives-a-four-vector
   (4vec-p (svex-env-lookup key env))))

(local
 (defthmd s14-owner-environment-old-field-agrees-with-its-state-slice
   (implies (and (member-equal width '(1 7 8)))
     (equal (svex-eval (s14-public-control-word (list name path width) :old) env)
            (s14-native-state-slice path width 0 env)))
   :hints (("Goal" :use ((:instance s14-owner-zero-based-reset-slice
                          (word (svex-env-lookup (s14-public-register-key path) env))))
             :in-theory
            (e/d (s14-public-control-word s14-public-limit-term
                  s14-native-state-slice s14-public-register-key svex-eval svexlist-eval
                  svex-apply)
                 (svex-env-lookup 4vec-part-select 4vec-concat))
             :do-not-induct t))))

(local
 (defthmd s14-owner-public-reset-fields-are-their-four-slices
   (let ((all (s14-select-native-state *s14-reset-public-physical-words* env)))
     (and (equal (nth 13 all) (s14-native-state-slice "busy_Z" 1 0 env))
          (equal (nth 14 all) (s14-native-state-slice "sending" 1 0 env))
          (equal (nth 15 all) (s14-native-state-slice "length" 8 0 env))
          (equal (nth 16 all) (s14-native-state-slice "cached" 8 0 env))))
   :hints (("Goal" :in-theory
      (union-theories '(s14-select-native-state nth endp (:e nfix)
                   (:e nth) (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
      :do-not-induct t))))

(local
 (defthmd s14-known-zero-cache-byte-has-no-low-bits
   (implies (and (4vec-p raw) (equal (4vec-part-select 0 8 raw) 0))
     (equal (4vec-part-select 0 7 raw) 0))
   :hints (("Goal" :use ((:instance s14-owner-zero-based-reset-slice (width 7) (word raw))
                       (:instance s14-owner-zero-based-reset-slice (width 8) (word raw))
                       (:instance bitops::loghead-of-loghead-1 (m 7) (n 8) (x (4vec->lower raw)))
                       (:instance bitops::loghead-of-loghead-1 (m 7) (n 8) (x (4vec->upper raw))))
     :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 4vec 4vec-p)
                    (4vec-part-select bitops::loghead-of-loghead-1))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-owner-mode-is-empty-after-qualified-reset
   (implies (bitp rx)
     (equal (s14-fitted-public-mode (s14-reset-state-actual old rx)) '(0 0 0 0)))
   :hints (("Goal"
     :use (s14-fitted-receiver-parser-and-transmitter-start-in-reset-state
           (:instance s14-owner-public-reset-fields-are-their-four-slices
               (env (s14-reset-state-actual old rx)))
           (:instance s14-known-zero-cache-byte-has-no-low-bits
               (raw (svex-env-lookup (s14-public-register-key "cached")
                               (s14-reset-state-actual old rx)))))
     :in-theory (union-theories '(s14-fitted-public-mode s14-physical-owner-field
            s14-owner-environment-old-field-agrees-with-its-state-slice
            s14-native-state-slice s14-public-register-key (:e s14-public-mode-location)
            (:e s14-public-cache-view) (:e nth) (:e member-equal) member-equal
            s14-owner-reset-field-lookup-gives-a-four-vector
            (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t)))
