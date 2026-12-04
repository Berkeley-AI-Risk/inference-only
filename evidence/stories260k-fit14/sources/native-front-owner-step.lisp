(in-package "SV")
(include-book "native-front-owner-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-owner-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-native-serial-and-owner-control-step
   (let* ((front (s14-native-front-view prior))
          (base (s14-public-native-base rst rx prior))
          (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base)))
          (expected (s14-ref-clear-step (s14-front-view front) sample))
          (next (s14-public-native-high prior rst rx))
          (front-next (s14-native-front-view next)))
      (implies (and (bitp rst) (bitp rx)
                    (s14-frontp front)
                    (s14-mode-valid (s14-fitted-public-mode prior))
                    (s14-fitted-owner-inputs-known prior rst rx))
        (and (s14-frontp front-next)
             (s14-mode-valid (s14-fitted-public-mode next))
             (equal (s14-front-view front-next) (cadr expected))
             (equal (svex-env-lookup "chip/service/n216_7"
                              (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
                    (4vec-concat 1 (4vec-bitnot (car expected)) 0)))))
   :hints (("Goal"
     :use (s14-actual-owner-registers-determine-the-source-prior-mode
           s14-actual-fitted-owner-mode-preserves-legality
           s14-native-owner-state-types-the-actual-frontend-sample
           s14-fitted-serial-front-step-from-typed-observed-words)
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
