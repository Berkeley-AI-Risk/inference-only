(in-package "SV")
(include-book "source-final-normalization-two-products"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-reference-quotient"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-trained-final-gain-read-depends-only-on-the-rom-and-lane
  (equal (acl2::tp-read (list :rom :final 0 0 lane) ram rom tape)
         (acl2::tp-read (list :rom :final 0 0 lane) nil rom nil))
  :hints (("Goal"
           :expand ((acl2::tp-read (list :rom :final 0 0 lane) ram rom tape)
                    (acl2::tp-read (list :rom :final 0 0 lane) nil rom nil))
           :in-theory (union-theories '(car-cons (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-fresh-final-normalization-reference-denominator-fits-the-physical-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape))
      (unsigned-byte-p 48 (acl2::s03-final-normalization-reference-denominator ram rom tape))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
                            (acl2::lane 0) (acl2::tape tape))
                 (:instance acl2::stories260k-fit03-the-final-divider-reference-inputs-are-the-two-gain-products-and-root-of-the-fresh-activation-bank
                            (acl2::lane 0) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
           :in-theory (union-theories '(signed-byte-p unsigned-byte-p integer-range-p posp (:e natp) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-144-released-gain-scale-and-divider-clocks-prepare-the-reference-saturation-argument
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (end (list 1 0 97 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (quotient (acl2::s03-reference-final-normalization-divided-word lane rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 144)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient))
           (signed-byte-p 64 quotient)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 16) (common (s260-source-configuration)))
                 s03-the-fresh-final-normalization-reference-denominator-fits-the-physical-word
                 (:instance s03-the-trained-final-gain-read-depends-only-on-the-rom-and-lane
                            (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior) (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-sixteen-released-gain-and-scale-clocks-prepare-the-reference-numerator-and-preserve-existing-data
                            (pins (take 16 pins))
                            (ram (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape))
                            (x (acl2::tp-read (list :x lane)
                                  (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                                  (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-a-released-physical-final-divider-slot-prepares-the-reference-saturation-argument-and-preserves-the-other-lanes
                            (pins (nthcdr 16 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 16 pins) prior (s260-source-configuration)))))
           :in-theory (union-theories '((:e equal) (:e <) (:e natp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
