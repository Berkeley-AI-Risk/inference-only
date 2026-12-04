(in-package "SV")
(include-book "native-front-serial-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-front-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-parser-prior" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-front-mode-fields-are-in-the-packed-sample
   (let* ((source (s14-native-parser-source-inputs env))
          (sample (s14-native-front-sample rst rx source)))
     (equal (s14-public-read-fields *s14-front-mode-mask-fields* env)
            (list (nth 3 sample) (nth 2 sample) (nth 5 sample))))
   :hints (("Goal" :in-theory
     (union-theories '(s14-public-read-fields s14-native-parser-source-inputs
          s14-native-front-sample svex-env-lookup-of-svex-alist-eval
          (:e s14-public-parser-sources) (:e s14-public-previous-term)
          (:e svex-lookup) (:e nth) nth (:e zp) (:e binary-+) (:e endp)
          (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-typed-native-front-sample-supplies-integer-mode-fields
   (implies (s14-control-samplep
                 (s14-native-front-sample rst rx (s14-native-parser-source-inputs env)))
      (integer-listp (s14-public-read-fields *s14-front-mode-mask-fields* env)))
   :hints (("Goal" :use (s14-front-mode-fields-are-in-the-packed-sample)
             :in-theory (e/d (s14-control-samplep integer-listp)
                             (s14-public-read-fields s14-native-front-sample
                              s14-native-parser-source-inputs unsigned-byte-p))
             :do-not-induct t))))

(defthmd s14-fitted-front-view-is-a-view-of-the-prior-registers
 (equal (s14-native-front-view (s14-public-native-base rst rx prior))
        (s14-native-front-view prior))
 :hints (("Goal" :use (s14-fitted-parser-view-is-from-the-previous-board-registers
                      s14-fitted-receiver-view-ignores-public-pins-and-static-params)
   :in-theory (union-theories '(s14-native-front-view) (theory 'minimal-theory)))))

(defthmd s14-fitted-serial-front-step-from-typed-observed-words
   (let* ((base (s14-public-native-base rst rx prior))
          (front (s14-native-front-view prior))
          (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base)))
          (next (s14-native-front-view (s14-public-native-high prior rst rx)))
          (expected (s14-ref-clear-step (s14-front-view front) sample)))
     (implies (and (bitp rst) (bitp rx) (s14-frontp front) (s14-control-samplep sample))
       (and (s14-frontp next)
            (equal (s14-front-view next) (cadr expected))
            (equal (svex-env-lookup "chip/service/n216_7"
                            (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
                   (4vec-concat 1 (4vec-bitnot (car expected)) 0)))))
   :hints (("Goal"
    :use (s14-fitted-front-view-is-a-view-of-the-prior-registers
          s14-fitted-receiver-view-justifies-field-masks
          s14-fitted-receiver-view-ignores-public-pins-and-static-params
          s14-fitted-parser-view-is-from-the-previous-board-registers
          s14-fitted-frontend-matches-serial-m1-on-the-sampled-clock
          s14-typed-native-front-supplies-the-fitted-parser-mask
          (:instance s14-typed-native-front-sample-supplies-integer-mode-fields
             (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-native-front-view s14-frontp car-cons cdr-cons)
                               (theory 'minimal-theory))
    :do-not-induct t)))
