(in-package "SV")
(include-book "native-parser-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rx-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defconst *s14-front-mode-mask-fields*
  '(("busy" "busy_Z" 1) ("sending" "sending" 1) ("length" "length" 8)))

(defconst *s14-front-old-mask-fields*
  (append *s14-public-parser-state*
          (nthcdr 6 *s14-public-rx-fields*)
          *s14-front-mode-mask-fields*))

(local
 (defthmd s14-parser-state-has-five-integer-fields
   (implies (s14-parserp (s14-native-parser-view env))
            (integer-listp (s14-native-parser-view env)))
   :hints (("Goal" :in-theory
            (e/d (s14-parserp s14-parser-valid s14-native-parser-view
                  s14-public-read-fields integer-listp)
                 (s14-public-previous-term svex-eval unsigned-byte-p
                   acl2::tp-crc s14-prefix))
            :do-not-induct t))))

(local
 (defthmd s14-rx-byte-fields-are-two-integers
   (implies (s14-rxp (s14-fitted-receiver-view env))
            (integer-listp (s14-public-read-fields (nthcdr 6 *s14-public-rx-fields*) env)))
   :hints (("Goal" :in-theory
            (e/d (s14-rxp s14-rx-widths s14-fitted-receiver-view
                  s14-public-read-fields integer-listp)
                 (s14-public-previous-term svex-eval unsigned-byte-p
                   s14-canonical-rx))
            :do-not-induct t))))

(local
 (defthmd s14-all-parser-source-words-are-integer
   (implies (and (s14-rxp (s14-fitted-receiver-view env))
                 (s14-parserp (s14-native-parser-view env))
                 (integer-listp (s14-public-read-fields *s14-front-mode-mask-fields* env)))
            (integer-listp (s14-public-read-fields *s14-front-old-mask-fields* env)))
   :hints (("Goal" :use (s14-parser-state-has-five-integer-fields s14-rx-byte-fields-are-two-integers)
            :in-theory (union-theories '(s14-native-parser-view s14-public-read-fields
                           integer-listp endp car-cons cdr-cons
                           (:e car) (:e cdr) (:e nthcdr))
                          (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-actual-native-reset-bit-seen-by-parser
   (implies (bitp rst)
     (4vec-boolmaskp (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) 1))
   :hints (("Goal" :in-theory
            (union-theories '(s14-public-native-base s14-public-base-env
                svex-env-lookup hons-get acl2::hons-assoc-equal-of-cons
                4vec-boolmaskp bitp 4vec-fix 4vec-p
                (:e svar-fix) (:e svar-p) (:e equal) (:e 4vec->upper)
                (:e 4vec->lower) (:e logand) (:e logxor)
                car-cons cdr-cons) (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-typed-native-front-supplies-the-fitted-parser-mask
   (let ((base (s14-public-native-base rst rx prior)))
     (implies (and (bitp rst)
                   (s14-rxp (s14-fitted-receiver-view base))
                   (s14-parserp (s14-native-parser-view base))
                   (integer-listp (s14-public-read-fields *s14-front-mode-mask-fields* base)))
              (svex-env-boolmasks-ok base *s14-public-parser-masks*)))
   :hints (("Goal"
            :use ((:instance s14-all-parser-source-words-are-integer
                        (env (s14-public-native-base rst rx prior)))
                  (:instance s14-public-rx-view-implies-register-masks-check
                        (env (s14-public-native-base rst rx prior)) (rows *s14-front-old-mask-fields*))
                  s14-actual-native-reset-bit-seen-by-parser
                  (:instance svex-env-check-boolmasks-correct
                    (boolmasks *s14-public-parser-masks*) (env (s14-public-native-base rst rx prior))))
            :in-theory (union-theories '(svex-env-check-boolmasks car-cons cdr-cons
                      (:e s14-rx-view-widths-p) (:e s14-public-width-masks)
                      (:e svar-boolmasks-p) (:e car) (:e cdr)
                      (:e endp) (:e nfix) (:e acl2::natp)
                      (:e binary-+) (:e ash)
                      (:e s14-public-register-key))
                     (theory 'minimal-theory))
            :do-not-induct t)))
