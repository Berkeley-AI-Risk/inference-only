(in-package "SV")

(include-book "native-iterative-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-cursor-known-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(defconst *s14-arithmetic-service-successor-masks*
  (s14-public-width-masks
    '((nil "n216_7" 1)
      (nil ("rx" . "n160_9") 1)
      (nil ("rx" . "VCC") 1)
      (nil "n6_6" 1))))

(assert-event
 (and (equal (len *s14-iterative-cursor-successor-masks*) 15)
      (equal (len *s14-arithmetic-service-successor-masks*) 4)
      (subsetp-equal *s14-arithmetic-service-successor-masks*
                     *s14-cursor-status-after-iterative-and-raw-exp-masks*)
      (s14-exp-mask-rows-covered-p *s14-arithmetic-service-successor-masks*
                                   *s14-non-exp-cursor-additional-status-masks*)))

(defthmd s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
  (implies (s14-native-cursor-status-state-known prior)
    (s14-native-non-exp-cursor-status-state-known prior))
  :hints (("Goal"
    :use ((:instance svex-env-check-boolmasks-correct
                     (env prior) (boolmasks *s14-cursor-additional-status-masks*))
          (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                     (needed *s14-non-exp-cursor-additional-status-masks*)
                     (supplied *s14-cursor-additional-status-masks*) (env prior)))
    :in-theory (union-theories '(s14-native-cursor-status-state-known
        s14-native-non-exp-cursor-status-state-known
        (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-positive-fitted-request-types-the-sampled-denominator
   (implies (s14-divider-request-denominator-positive env)
     (s14-divider-request-denominator-known env))
   :hints (("Goal"
     :in-theory (union-theories '(s14-divider-request-denominator-positive
                                 s14-divider-request-denominator-known posp)
                                (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-non-exp-successor-status-covers-the-four-service-rows
   (implies (s14-native-non-exp-cursor-status-state-known state)
     (svex-env-check-boolmasks *s14-arithmetic-service-successor-masks* state))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env state) (boolmasks *s14-non-exp-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (env state) (needed *s14-arithmetic-service-successor-masks*)
                      (supplied *s14-non-exp-cursor-additional-status-masks*)))
     :in-theory (union-theories '(s14-native-non-exp-cursor-status-state-known
                                  (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; The four service rows are independent of the EXP response. A reset needs
; no old control state or operand. On release the denominator condition is
; guarded by the actual load edge, so idle clocks do not type unused data.
(defthmd s14-the-real-clock-preserves-nineteen-non-exp-arithmetic-status-masks
  (let* ((base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx)
                  (implies (equal rst 1)
                    (and (s14-native-legal-control-statep prior)
                         (s14-native-cursor-status-state-known prior)
                         (s14-slow-extra-registers-known prior)
                         (s14-divider-request-denominator-positive base))))
      (and (s14-iterative-registers-known next)
           (s14-native-non-exp-cursor-status-state-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next)
           (svex-env-check-boolmasks *s14-arithmetic-service-successor-masks* next))))
  :hints (("Goal"
    :cases ((equal rst 0))
    :use (s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
          (:instance s14-positive-fitted-request-types-the-sampled-denominator
            (env (s14-public-native-base rst rx prior)))
          s14-reached-iterative-status-masks-advance-with-the-public-clock
          s14-iterative-status-and-counters-are-binary-from-every-physical-reset
          (:instance s14-non-exp-successor-status-covers-the-four-service-rows
            (state (s14-public-native-high prior rst rx))))
    :in-theory (union-theories '(bitp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
