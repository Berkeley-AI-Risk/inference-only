(in-package "SV")
(include-book "native-exp-latch-request-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-selected-operand-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-native-exp-latches-binary-p (lanes physical)
  (if (zp lanes) t
    (and (integerp (s14-exp-latch-word (1- lanes) physical))
         (s14-native-exp-latches-binary-p (1- lanes) physical))))

(defthmd s14-the-fitted-exp-latches-start-binary-at-compulsory-reset
  (implies (and (bitp rx) (natp lanes) (<= lanes 8))
    (s14-native-exp-latches-binary-p
      lanes (s14-public-native-high (s14-native-cold powerup) 0 rx)))
  :hints (("Goal"
     :induct (s14-native-exp-latches-binary-p lanes
              (s14-public-native-high (s14-native-cold powerup) 0 rx))
     :in-theory (e/d (s14-native-exp-latches-binary-p
                       s14-each-exp-latch-is-binary-after-compulsory-physical-reset)
                     (s14-exp-latch-word s14-public-native-high s14-native-cold
                      s14-machine-tables (:e s14-machine-tables))))))

(local
 (defthmd s14-fetched-exp-operand-types-the-real-mask-on-the-request-clock
   (let* ((base (s14-public-native-base rst rx prior))
          (request (svex-eval (s14-exp-native-next-request) base)))
     (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (implies (equal request 1) (integerp (s14-scalar-actual-word :a t prior))))
       (implies (equal request 1)
          (svex-env-boolmasks-ok base *s14-exp-operand-prior-masks*))))
   :hints (("Goal"
     :use (s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls)
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch
  (let* ((base (s14-public-native-base rst rx prior))
         (request (svex-eval (s14-exp-native-next-request) base)))
    (implies (and (bitp rst) (bitp rx) (natp lane) (< lane 8)
                  (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (integerp (s14-exp-latch-word lane prior))
                  (implies (equal request 1) (integerp (s14-scalar-actual-word :a t prior))))
      (integerp (s14-exp-latch-word lane (s14-public-native-high prior rst rx)))))
  :hints (("Goal"
     :use (s14-fetched-exp-operand-types-the-real-mask-on-the-request-clock
           s14-typed-selected-exp-request-preserves-every-physical-latch-value-type)
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-actual-exp-fetch-keeps-all-eight-latches-binary
  (let* ((base (s14-public-native-base rst rx prior))
         (request (svex-eval (s14-exp-native-next-request) base)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (implies (equal request 1) (integerp (s14-scalar-actual-word :a t prior))))
      (s14-native-exp-latches-binary-p 8 (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use (
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 0))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 1))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 2))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 3))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 4))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 5))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 6))
          (:instance s14-actual-exp-fetch-preserves-the-binary-type-of-each-rom-latch (lane 7)))
    :in-theory (union-theories '(s14-native-exp-latches-binary-p (:e zp) (:e <)
                     (:e natp) (:e binary-+) (:e equal))
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
