(in-package "SV")
(include-book "source-pre-head-projection-mac-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-product-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-trained-projection-clock-controls-p (pre age)
  (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre)
         (list (if (equal age 2) 1 0) 1 1 6 1 age)))

(defund s03-trained-projection-issue-operands-match-p (pre accumulator weight activation)
  (and (equal (s03-head-contact "arg0" pre) (loghead 64 accumulator))
       (equal (s03-head-contact "arg1" pre) (loghead 64 weight))
       (equal (s03-head-contact "arg2" pre) (loghead 64 activation))))

(defund s03-trained-projection-stage-p (age saved accumulator weight activation)
  (let ((registers (s03-physical-head-mac-registers saved)))
    (case age
      (3 (and (equal (nth 3 registers) (loghead 16 activation))
              (equal (nth 4 registers) (loghead 10 weight))
              (equal (nth 5 registers) (loghead 64 accumulator))))
      (4 (and (equal (nth 5 registers) (loghead 64 accumulator))
              (equal (nth 6 registers)
                     (loghead 64 (logext 26 (loghead 26
                          (* (logext 10 (loghead 10 weight)) (logext 16 (loghead 16 activation)))))))))
      ((5 6 7) (equal (nth 7 registers) (loghead 64 (+ accumulator (* weight activation)))))
      (otherwise t))))

(local (defthmd s03-the-trained-projection-controls-project-to-the-observed-pipeline-ports
  (implies (s03-trained-projection-clock-controls-p pre age)
    (and (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                (list (if (equal age 2) 1 0) 1 1 6
                      (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
                      (s03-head-contact "activation" pre) (s03-head-contact "coefficient" pre)
                      (s03-head-contact "mul_a" pre) (s03-head-contact "mul_b" pre) (s03-head-contact "accumulator" pre)))
         (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
                (list 1 age 1 6 (s03-head-contact "accumulator" pre)
                      (s03-head-contact "product" pre) (s03-head-contact "mac_value" pre)))
         (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                (list 6 (s03-head-contact "mac_value" pre) (s03-head-contact "quotient" pre)
                      (s03-head-contact "root_value" pre) (s03-head-contact "simple_value" pre)))))
  :hints (("Goal"
           :in-theory (enable s03-trained-projection-clock-controls-p s03-measured-paths s03-head-contact s260-pipeline-inputs)
           :do-not-induct t))))

(local (defthmd s03-the-projection-accumulation-and-result-singletons-project-to-their-measured-ports
  (and (equal (s03-measured-paths (s260-pipeline-outputs :accumulate) sample)
              (list (s03-head-contact "mac_value" sample)))
       (equal (s03-measured-paths (s260-pipeline-outputs :result) sample)
              (list (s03-head-contact "result" sample))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-outputs)))))

(defthmd s03-the-trained-projection-issue-clock-latches-the-reference-operands
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-trained-projection-clock-controls-p pre 2)
                  (s03-trained-projection-issue-operands-match-p pre accumulator weight activation))
      (s03-trained-projection-stage-p 3 next accumulator weight activation)))
  :hints (("Goal"
           :use ((:instance s03-the-trained-projection-controls-project-to-the-observed-pipeline-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) (age 2))
                 (:instance stories260k-fit03-the-mac-issue-clock-saves-the-measured-accumulator-coefficient-and-activation
                            (a (loghead 64 accumulator)) (b (loghead 64 weight)) (c (loghead 64 activation))
                            (act (s03-head-contact "activation" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (coeff (s03-head-contact "coefficient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-trained-projection-stage-p s03-trained-projection-issue-operands-match-p
                                        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp)
                                        bitops::loghead-of-loghead-1
                                        cons-equal car-cons cdr-cons (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-trained-projection-product-clock-establishes-the-saved-product-stage
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-trained-projection-clock-controls-p pre 3)
                  (s03-trained-projection-stage-p 3 prior accumulator weight activation))
      (s03-trained-projection-stage-p 4 next accumulator weight activation)))
  :hints (("Goal"
           :use ((:instance s03-an-active-narrow-product-clock-saves-the-trained-projection-product-and-holds-the-accumulator
                            (pin pins)))
           :in-theory (union-theories '(s03-trained-projection-stage-p s03-trained-projection-clock-controls-p
                                        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-trained-projection-add-clock-saves-the-exact-reference-accumulation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-trained-projection-clock-controls-p pre 4)
                  (s03-trained-projection-stage-p 4 prior accumulator weight activation)
                  (integerp accumulator) (signed-byte-p 10 weight) (signed-byte-p 16 activation))
      (s03-trained-projection-stage-p 5 next accumulator weight activation)))
  :hints (("Goal"
           :use ((:instance s03-the-trained-projection-controls-project-to-the-observed-pipeline-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) (age 4))
                 stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-mac-accumulation-clock-saves-the-sum-of-its-measured-operands
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (old (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 s03-the-fitted-trained-projection-mac-word-is-the-reference-accumulator-plus-the-exact-product)
           :in-theory (union-theories '(s03-trained-projection-stage-p bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp)
                                        cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-a-trained-projection-hold-clock-preserves-its-previously-saved-result
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (member-equal age '(5 6)) (s03-trained-projection-clock-controls-p pre age)
                  (s03-trained-projection-stage-p age prior accumulator weight activation))
      (s03-trained-projection-stage-p (1+ age) next accumulator weight activation)))
  :hints (("Goal"
           :use ((:instance s03-the-trained-projection-controls-project-to-the-observed-pipeline-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-projection-accumulation-and-result-singletons-project-to-their-measured-ports
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-a-measured-product-hold-clock-preserves-the-known-result
                            (env (s03-source-edge-environment prior pins common)) (op 6)
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (old (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-trained-projection-stage-p bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp)
                                        member-equal cons-equal car-cons cdr-cons (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-trained-projection-retirement-port-reads-the-exact-saved-accumulated-value
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-trained-projection-clock-controls-p pre 7)
                  (s03-trained-projection-stage-p 7 prior accumulator weight activation))
      (equal (s03-head-contact "result" pre) (loghead 64 (+ accumulator (* weight activation))))))
  :hints (("Goal"
           :use ((:instance s03-the-trained-projection-controls-project-to-the-observed-pipeline-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) (age 7))
                 stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-head-mac-register-contact-positions
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-projection-accumulation-and-result-singletons-project-to-their-measured-ports
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-a-measured-product-result-selects-the-known-saved-word
                            (env (s03-source-edge-environment prior pins common)) (op 6)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-trained-projection-stage-p bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp)
                                        member-equal cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
