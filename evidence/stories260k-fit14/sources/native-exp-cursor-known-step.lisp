(in-package "SV")
(include-book "native-exp-idle-status" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-cursor-mask-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-endpoint-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defthmd s14-actual-reset-edge-establishes-both-raw-exp-status-masks
  (implies (bitp rx)
    (s14-exp-raw-status-masks-known (s14-public-native-high prior 0 rx)))
  :hints (("Goal"
    :use (s14-twenty-four-extra-fitted-status-bits-are-known-after-every-reset
          (:instance svex-env-check-boolmasks-correct
             (env (s14-reset-state-actual prior rx)) (boolmasks *s14-cursor-reset-status-masks*))
          (:instance svex-env-boolmasks-ok-necc
             (env (s14-reset-state-actual prior rx)) (boolmasks *s14-cursor-reset-status-masks*)
             (v (s14-public-register-key '("core" "exponential" . "range_fault_o_5"))))
          (:instance svex-env-boolmasks-ok-necc
             (env (s14-reset-state-actual prior rx)) (boolmasks *s14-cursor-reset-status-masks*)
             (v (s14-public-register-key '("core" "exponential" . "n217_6")))))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high s14-exp-raw-status-masks-known
        (:e s14-public-register-key) (:e svar-boolmasks-p) (:e svar-boolmasks-lookup) (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-actual-exp-clock-keeps-both-raw-status-masks-known
  (let* ((base (s14-public-native-base rst rx prior))
         (request (svex-eval (s14-exp-native-next-request) base)))
    (implies (and (bitp rst) (bitp rx)
                  (implies (equal rst 1)
                    (if (equal request 1)
                        (svex-env-boolmasks-ok base *s14-exp-request-shadow-input-masks*)
                      (s14-native-cursor-small-mask-known base))))
      (s14-exp-raw-status-masks-known (s14-public-native-high prior rst rx))))
  :hints (("Goal" :cases ((equal rst 1)
                         (equal (svex-eval (s14-exp-native-next-request)
                                           (s14-public-native-base rst rx prior)) 1))
    :use (s14-actual-reset-edge-establishes-both-raw-exp-status-masks
          s14-released-unrequested-exp-edge-preserves-both-raw-status-masks
          s14-real-qualified-exp-request-establishes-both-raw-status-masks
          (:instance s14-physical-exp-request-expression-is-binary-for-any-prior-values
             (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(bitp s14-exp-raw-status-masks-known)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defconst *s14-exp-request-prior-flag-masks*
  (s14-public-width-masks '((nil ("core" "exponential" . "VCC") 1)
                            (nil ("core" . "exp_valid") 1)
                            (nil ("core" . "exp_range") 1)
                            (nil ("core" . "endpoint_select_q") 1)))))

(local (defthmd s14-reduced-cursor-mask-supplies-all-four-exp-side-flag-masks
  (implies (s14-native-cursor-small-mask-known env)
    (svex-env-boolmasks-ok env *s14-exp-request-prior-flag-masks*))
  :hints (("Goal"
    :use ((:instance s14-exp-covered-mask-rows-supply-a-known-environment
                     (needed *s14-exp-request-prior-flag-masks*)
                     (supplied *s14-native-cursor-small-mask*)))
    :in-theory (union-theories '(s14-native-cursor-small-mask-known
        (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-full-prior-cursor-status-supplies-the-non-exp-status
  (implies (s14-native-cursor-status-state-known prior)
    (s14-native-non-exp-cursor-status-state-known prior))
  :hints (("Goal"
    :use ((:instance svex-env-check-boolmasks-correct
                     (env prior) (boolmasks *s14-cursor-additional-status-masks*))
          (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                     (needed *s14-non-exp-cursor-additional-status-masks*)
                     (supplied *s14-cursor-additional-status-masks*) (env prior)))
    :in-theory (union-theories '(s14-native-cursor-status-state-known s14-native-non-exp-cursor-status-state-known
        (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-known-exp-latches-pass-the-all-nibble-request-checker
  (implies (and (natp lanes) (<= lanes 8) (s14-native-exp-latches-binary-p lanes prior))
    (svex-env-check-boolmasks (s14-exp-lane-boolean-masks lanes) (s14-public-native-base rst rx prior)))
  :hints (("Goal" :induct (s14-exp-lane-boolean-masks lanes)
    :in-theory (e/d (s14-exp-lane-boolean-masks s14-native-exp-latches-binary-p svex-env-check-boolmasks)
                    (s14-exp-disabled-lane-register s14-exp-latch-word s14-public-native-base
                     s14-machine-tables (:e s14-machine-tables))))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-native-base-reads-the-physical-exp-latch-word (lane (1- lanes)))
          (:instance s14-binary-exp-latch-justifies-the-real-low-nibble-mask
                     (lane (1- lanes)) (sequential prior)))))))

(local (defthmd s14-known-exp-latches-supply-the-all-nibble-request-masks
  (implies (s14-native-exp-latches-binary-p 8 prior)
    (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) (s14-exp-lane-boolean-masks 8)))
  :hints (("Goal"
    :use ((:instance s14-known-exp-latches-pass-the-all-nibble-request-checker (lanes 8))
          (:instance svex-env-check-boolmasks-correct
                     (env (s14-public-native-base rst rx prior)) (boolmasks (s14-exp-lane-boolean-masks 8))))
    :in-theory (union-theories '((:e natp) (:e <) (:e not) (:e svar-boolmasks-p) (:e s14-exp-lane-boolean-masks))
      (theory 'minimal-theory))
    :do-not-induct t))))

(local (defconst *s14-exp-request-source-and-status-masks*
  (append *s14-exp-request-prior-flag-masks* *s14-exp-operand-prior-masks*)))

(local (defconst *s14-exp-request-fitted-supply-masks*
  (append (s14-exp-lane-boolean-masks 8) *s14-exp-request-source-and-status-masks*)))

(assert-event
 (s14-exp-mask-rows-covered-p *s14-exp-request-shadow-input-masks* *s14-exp-request-fitted-supply-masks*))

(defthmd s14-selected-exp-source-and-known-cursor-supply-the-physical-request-shadow-mask
  (let ((base (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (integerp (s14-scalar-actual-word :a t prior))
                  (s14-native-cursor-small-mask-known base))
      (svex-env-boolmasks-ok base *s14-exp-request-shadow-input-masks*)))
  :hints (("Goal"
    :use (s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls
          (:instance s14-reduced-cursor-mask-supplies-all-four-exp-side-flag-masks
                     (env (s14-public-native-base rst rx prior)))
          s14-known-exp-latches-supply-the-all-nibble-request-masks
          (:instance s14-known-bits-cover-the-combined-mask-list
             (env (s14-public-native-base rst rx prior))
             (front *s14-exp-request-prior-flag-masks*) (back *s14-exp-operand-prior-masks*))
          (:instance s14-known-bits-cover-the-combined-mask-list
             (env (s14-public-native-base rst rx prior))
             (front (s14-exp-lane-boolean-masks 8)) (back *s14-exp-request-source-and-status-masks*))
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
             (env (s14-public-native-base rst rx prior)) (needed *s14-exp-request-shadow-input-masks*)
             (supplied *s14-exp-request-fitted-supply-masks*)))
    :in-theory (union-theories '((:e binary-append) (:e s14-exp-lane-boolean-masks)
        (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fit14-clock-supplies-the-full-arithmetic-cursor-mask-and-preserves-exp-state
  (let* ((base (s14-public-native-base rst rx prior))
         (request (svex-eval (s14-exp-native-next-request) base))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (implies (equal request 1)
                    (integerp (s14-scalar-actual-word :a t prior))))
      (and (m5d-vg-known-words base)
           (s14-exp-raw-status-masks-known next)
           (s14-native-exp-latches-binary-p 8 next))))
  :hints (("Goal"
    :use (s14-full-prior-cursor-status-supplies-the-non-exp-status
          s14-running-cursor-mask-follows-from-native-control-and-status
          s14-full-arithmetic-cursor-demand-follows-from-sampled-control-and-physical-exp-latches
          s14-selected-exp-source-and-known-cursor-supply-the-physical-request-shadow-mask
          s14-actual-exp-clock-keeps-both-raw-status-masks-known
          s14-actual-exp-fetch-keeps-all-eight-latches-binary)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-fit14-reset-establishes-exp-latches-and-cursor-status
  (let ((next (s14-public-native-high (s14-native-cold powerup) 0 rx)))
    (implies (bitp rx)
      (and (s14-native-cursor-status-state-known next)
           (s14-exp-raw-status-masks-known next)
           (s14-native-exp-latches-binary-p 8 next))))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-the-entire-small-cursor-status
          (:instance s14-actual-reset-edge-establishes-both-raw-exp-status-masks
                     (prior (s14-native-cold powerup)))
          (:instance s14-the-fitted-exp-latches-start-binary-at-compulsory-reset (lanes 8)))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high
        (:e natp) (:e <) (:e not)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defconst *s14-cursor-raw-exp-status-masks*
  (s14-public-width-masks '((nil ("core" "exponential" . "range_fault_o_5") 1)
                            (nil ("core" "exponential" . "n217_6") 1))))

(defconst *s14-cursor-status-without-raw-exp-masks*
  (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "range_fault_o_5"))
    (remove-assoc-equal (s14-public-register-key '("core" "exponential" . "n217_6"))
                        *s14-cursor-additional-status-masks*)))

(local (defconst *s14-exp-reassembled-cursor-status-masks*
  (append *s14-cursor-raw-exp-status-masks* *s14-cursor-status-without-raw-exp-masks*)))

(assert-event
 (and (equal (len *s14-cursor-status-without-raw-exp-masks*)
             (- (len *s14-cursor-additional-status-masks*) 2))
      (s14-exp-mask-rows-covered-p *s14-cursor-additional-status-masks*
                                   *s14-exp-reassembled-cursor-status-masks*)))

(local (defthmd s14-two-raw-exp-bits-pass-their-dedicated-mask-check
  (implies (s14-exp-raw-status-masks-known state)
    (svex-env-check-boolmasks *s14-cursor-raw-exp-status-masks* state))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-raw-status-masks-known svex-env-check-boolmasks
        (:e s14-public-register-key) (:e svar-p) (:e endp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-raw-exp-status-completes-the-other-known-cursor-status-masks
  (implies (and (s14-exp-raw-status-masks-known state)
                (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* state))
    (s14-native-cursor-status-state-known state))
  :hints (("Goal"
    :use (s14-two-raw-exp-bits-pass-their-dedicated-mask-check
          (:instance svex-env-check-boolmasks-correct
                     (boolmasks *s14-cursor-raw-exp-status-masks*) (env state))
          (:instance svex-env-check-boolmasks-correct
                     (boolmasks *s14-cursor-status-without-raw-exp-masks*) (env state))
          (:instance s14-known-bits-cover-the-combined-mask-list
                     (front *s14-cursor-raw-exp-status-masks*)
                     (back *s14-cursor-status-without-raw-exp-masks*) (env state))
          (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                     (needed *s14-cursor-additional-status-masks*)
                     (supplied *s14-exp-reassembled-cursor-status-masks*) (env state)))
    :in-theory (union-theories '(s14-native-cursor-status-state-known
       (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p) (:e binary-append))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
