(in-package "SV")
(include-book "source-layer-normalization-gain-product"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-gain-scale"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-non-saturation-slots"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-normalize/rms-normalize" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-a-sixteen-bit-activation-times-a-ten-bit-gain-fits-the-layer-scale-input
  (implies (and (signed-byte-p 16 x) (signed-byte-p 10 gain))
    (signed-byte-p 47 (acl2::s14-m1-op :mul x gain 0)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-layer-gain-and-scale-pcs-select-multiplication
  (implies (and (member-equal pc '(6 7 63 64)) (unsigned-byte-p 7 pos))
    (equal (car (s14-progress-decode pc pos)) 5))
  :rule-classes nil))

(local (defthmd s03-the-two-layer-products-compute-the-reference-numerator
  (let* ((product (acl2::s14-m1-op :mul x gain 0))
         (scaled (acl2::s14-m1-op :mul product 512 0)))
    (implies (and (integerp x) (integerp gain) (signed-byte-p 47 product))
      (and (equal scaled (acl2::s14-rms-gained-numerator x gain))
           (signed-byte-p 64 scaled))))
  :hints (("Goal"
           :in-theory (enable acl2::s14-m1-op acl2::tp-value acl2::s14-rms-gained-numerator
                              signed-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-the-layer-gain-entry-uses-two-fast-multiply-instructions
  (implies (and (member-equal pc '(6 63)) (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit)))
    (and (member-equal (+ 1 pc) '(7 64))
         (< pc 98) (< (+ 1 pc) 98)
         (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
         (not (member-equal (car (s14-progress-decode (+ 1 pc) pos)) '(2 9 11)))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 s03-the-layer-gain-and-scale-pcs-select-multiplication
                 (:instance s03-the-layer-gain-and-scale-pcs-select-multiplication (pc (+ 1 pc))))
           :in-theory (union-theories '(member-equal len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e <) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-layer-gain-coordinate-uses-a-signed-trained-coefficient
  (let ((gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                             ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit))
                  (unsigned-byte-p 6 lane))
      (signed-byte-p 10 gain)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-trained-weight-coordinate-agrees-with-the-signed-reference-coefficient
                            (bank (s03-layer-rms-gain-bank pc)) (row 0) (col lane)))
           :in-theory (union-theories '(s03-layer-rms-gain-bank s03-trained-weight-coordinate-p
                                        s14-progress-domain unsigned-byte-p integer-range-p natp
                                        member-equal len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e <) (:e binary-+) (:e expt) (:e equal) (:e assoc-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-matching-reference-layer-gain-product-fits-the-scale-input
  (b* ((rom (acl2::stories260k-fixed-rom))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape)))
    (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 6 lane)
                  (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit))
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape))
      (and (signed-byte-p 47 (acl2::s14-m1-op :mul x gain 0))
           (signed-byte-p 64 (acl2::s14-rms-gained-numerator x gain))
           (equal (acl2::s14-m1-op :mul (acl2::s14-m1-op :mul x gain 0) 512 0)
                  (acl2::s14-rms-gained-numerator x gain)))))
  :hints (("Goal"
           :use (s03-the-released-layer-gain-coordinate-uses-a-signed-trained-coefficient
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-sixteen-bit-activation-times-a-ten-bit-gain-fits-the-layer-scale-input
                            (x (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape))
                            (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                 ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-two-layer-products-compute-the-reference-numerator
                            (x (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape))
                            (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                 ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(signed-byte-p integer-range-p (:e <) (:e expt) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-sixteen-released-layer-gain-and-scale-clocks-prepare-the-reference-divider-numerator
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (+ 2 pc) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane) ram rom tape))
       (num (acl2::s14-rms-gained-numerator x gain))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (registers (s03-iterative-engine-saved engine prior)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (true-listp pins) (equal (len pins) 16)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine registers))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 num))
           (signed-byte-p 64 num)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (s03-iterative-engine-saved engine next) registers))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 8) (common (s260-source-configuration)))
                 s03-the-layer-gain-entry-uses-two-fast-multiply-instructions
                 s03-the-matching-reference-layer-gain-product-fits-the-scale-input
                 (:instance stories260k-fit03-eight-released-layer-gain-clocks-retire-the-reference-activation-times-its-trained-coefficient
                            (pins (take 8 pins)))
                 (:instance stories260k-fit03-eight-released-layer-scale-clocks-retire-the-signed-numerator-for-division
                            (pc (+ 1 pc)) (pins (nthcdr 8 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration)))
                            (operand (acl2::s14-m1-op :mul
                                       (acl2::tp-read (list :x lane) ram (acl2::stories260k-fixed-rom) tape)
                                       (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 lane)
                                                     ram (acl2::stories260k-fixed-rom) tape)
                                       0)))
                 (:instance stories260k-fit03-an-eight-clock-layer-gain-or-scale-slot-frames-denominator-and-normalized-words
                            (pins (take 8 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-an-eight-clock-layer-gain-or-scale-slot-frames-denominator-and-normalized-words
                            (pc (+ 1 pc)) (pins (nthcdr 8 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration))))
                 (:instance stories260k-fit03-a-complete-released-fast-pre-head-instruction-preserves-either-idle-engine
                            (i lane) (j 0) (k 0) (pins (take 8 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-complete-released-fast-pre-head-instruction-preserves-either-idle-engine
                            (pc (+ 1 pc)) (i lane) (j 0) (k 0) (pins (nthcdr 8 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration)))))
           :cases ((equal pc 6))
           :in-theory (union-theories '(member-equal (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
