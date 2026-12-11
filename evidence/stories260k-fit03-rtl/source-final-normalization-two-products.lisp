(in-package "SV")
(include-book "source-final-normalization-gain-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-slots"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-engine-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-fast-bank-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-two-reference-gain-products-equal-the-rms-numerator-and-fit-the-signed-issue-width
  (let* ((product (acl2::s14-m1-op :mul x gain 0))
         (scaled (acl2::s14-m1-op :mul product 512 0)))
    (implies (and (integerp x) (integerp gain) (signed-byte-p 47 product))
      (and (equal scaled (acl2::s14-rms-gained-numerator x gain))
           (signed-byte-p 64 scaled))))
  :hints (("Goal"
           :in-theory (enable acl2::s14-m1-op acl2::tp-value acl2::s14-rms-gained-numerator
                              signed-byte-p integer-range-p)
           :do-not-induct t)))

(defthm stories260k-fit03-sixteen-released-gain-and-scale-clocks-prepare-the-reference-numerator-and-preserve-existing-data
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (end (list 1 0 96 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))
       (numerator (acl2::s14-rms-gained-numerator x gain))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (divider (s03-iterative-engine-saved :divider prior)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 16)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (signed-byte-p 16 x) (unsigned-byte-p 48 den)
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x))
                  (s03-typed-idle-engine-p :divider divider))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 numerator))
           (signed-byte-p 64 numerator)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (s03-iterative-engine-saved :divider next) divider))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 8) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-eight-released-final-gain-clocks-retire-the-trained-product-to-the-physical-numerator-register
                            (pins (take 8 pins)))
                 (:instance stories260k-fit03-eight-released-bias-or-scale-clocks-retire-the-reference-value-from-the-physical-scalar
                            (pc 95) (pins (nthcdr 8 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration)))
                            (operand (acl2::s14-m1-op :mul x
                                       (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape) 0)))
                 (:instance s03-the-two-reference-gain-products-equal-the-rms-numerator-and-fit-the-signed-issue-width
                            (gain (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-complete-released-gain-scale-and-saturation-slots-preserve-the-denominator-and-unwritten-banks
                            (pc 94) (pins (take 8 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-complete-released-gain-scale-and-saturation-slots-preserve-the-denominator-and-unwritten-banks
                            (pc 95) (pins (nthcdr 8 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration))))
                 (:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 94) (pins (take 8 pins)) (common (s260-source-configuration)) (engine :divider))
                 (:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 95) (pins (nthcdr 8 pins)) (common (s260-source-configuration)) (engine :divider)
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration))))
                 (:instance acl2::s14-arbitrary-reference-read-is-integral
                            (acl2::addr (list :rom :final 0 0 lane)) (acl2::ram ram)
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor (:e equal) (:e member-equal)
                                        (:e <) (:e natp) (:e binary-+) (:e unary--)
                                        signed-byte-p integer-range-p (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
