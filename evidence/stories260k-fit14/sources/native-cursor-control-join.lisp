(in-package "SV")
(include-book "native-cursor-parked-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-known-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-control-typed-next" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-native-winner-bits-known (registers)
  (4vec-boolmaskp (svex-env-lookup (s14-public-register-key "winner") registers) 511))

(local
 (defthmd s14-next-core-typing-from-six-cursor-words-and-the-winner
   (implies (and (s14-native-winner-bits-known registers)
                 (or (s14-parked-cursor-words-known registers)
                     (s14-native-cursor-control-words-known registers)))
     (s14-core-control-words-known registers))
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-winner-bits-known s14-core-control-words-known
                    s14-parked-cursor-words-known s14-native-cursor-control-words-known
                    (:e s14-public-width-masks) (:e s14-public-register-key)
                    svex-env-check-boolmasks (:e svar-p) (:e car) (:e cdr) (:e endp)
                    car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-native-public-control-stays-legal-on-a-parked-cursor-edge
  (let ((next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-parked-cursor-edge-p prior rst rx)
                  (s14-native-winner-bits-known next))
      (s14-native-legal-control-statep next)))
  :hints (("Goal"
     :use ((:instance s14-next-core-typing-from-six-cursor-words-and-the-winner
             (registers (s14-public-native-high prior rst rx)))
           s14-parked-cursor-preserves-all-six-physical-control-masks
           s14-native-legal-control-state-preserved-with-known-core-successor)
     :in-theory (theory 'minimal-theory)
     :do-not-induct t)))

(defthmd s14-native-public-control-stays-legal-on-a-healthy-running-edge
  (let ((s (list 1 0 pc age i j k ell pos limit))
        (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx)
                  (s14-native-winner-bits-known next))
      (s14-native-legal-control-statep next)))
  :hints (("Goal"
     :use ((:instance s14-next-core-typing-from-six-cursor-words-and-the-winner
             (registers (s14-public-native-high prior 1 rx)))
           s14-fitted-running-cursor-has-known-successor-words
           (:instance s14-native-legal-control-state-preserved-with-known-core-successor (rst 1)))
     :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory))
     :do-not-induct t)))
