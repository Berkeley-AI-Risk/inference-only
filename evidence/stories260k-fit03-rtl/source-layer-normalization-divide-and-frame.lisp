(in-package "SV")
(include-book "source-layer-normalization-divide-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-non-saturation-slots"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "attention-ranges/attention-ranges" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm s03-a-typed-idle-layer-divider-accepts-the-encoded-signed-division
  (implies (and (s03-typed-idle-engine-p :divider regs) (unsigned-byte-p 64 x)
                (signed-byte-p 48 den) (posp den))
    (and (equal regs (s14-div-cold (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                                  (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs)))
         (s14-div-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                              (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs) x den)))
  :hints (("Goal"
           :in-theory (e/d (s03-typed-idle-engine-p s14-div-idle-inputsp
                            signed-byte-p unsigned-byte-p integer-range-p posp)
                           (s14-div-cold s14-div-wordsp nth))))
  :rule-classes nil))

(local (defthmd s03-the-layer-divider-saved-scalars-supply-the-entry-operands
  (let ((scalars (s03-normalization-scalars t saved)))
    (implies (and (equal (nth 1 scalars) den) (equal (nth 2 scalars) x))
      (s03-final-divider-scalar-inputs-match-p 0 saved x den)))
  :hints (("Goal" :in-theory (enable s03-normalization-scalars s03-final-divider-scalar-inputs-match-p nth)))))

(local (defthmd s03-the-third-immediate-does-not-affect-the-reference-division
  (equal (acl2::tp-value :div (list (list :immediate num) (list :immediate den)))
         (acl2::s14-m1-op :div num den 0))
  :hints (("Goal" :in-theory (e/d (acl2::s14-m1-op acl2::tp-value) (round))))))

(local (defthmd s03-rounding-the-signed-layer-numerator-by-the-positive-root-fits-the-signed-word
  (implies (and (signed-byte-p 64 num) (posp den))
    (and (signed-byte-p 64 (acl2::s14-m1-op :div num den 0))
         (unsigned-byte-p 64 (loghead 64 num))
         (equal (acl2::tp-value :div (list (list :immediate (logext 64 (loghead 64 num))) (list :immediate den)))
                (acl2::s14-m1-op :div num den 0))))
  :hints (("Goal"
           :use ((:instance acl2::s14-rounded-ratio-preserves-integer-endpoints
                            (acl2::lo -9223372036854775808) (acl2::hi 9223372036854775807)
                            (acl2::x num) (acl2::d den)))
           :in-theory (e/d (s03-the-third-immediate-does-not-affect-the-reference-division
                            acl2::s14-integer-between posp
                            signed-byte-p integer-range-p bitops::unsigned-byte-p-of-loghead
                            bitops::cancel-loghead-under-logext acl2::logext-identity)
                           (acl2::s14-m1-op acl2::tp-value round))
           :nonlinearp t
           :do-not-induct t))))

(defthm stories260k-fit03-a-layer-divider-slot-produces-the-signed-reference-quotient-and-preserves-the-activation-and-output-banks
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (1+ pc) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (quotient (acl2::s14-m1-op :div num den 0)))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (signed-byte-p 64 num) (signed-byte-p 48 den) (posp den)
                  (equal (nth 2 (s03-normalization-scalars t prior)) (loghead 64 num))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient))
           (signed-byte-p 64 quotient)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-rounding-the-signed-layer-numerator-by-the-positive-root-fits-the-signed-word
                            (den (nth 1 (s03-normalization-scalars t prior))))
                 (:instance s03-the-layer-divider-saved-scalars-supply-the-entry-operands
                            (saved prior) (den (nth 1 (s03-normalization-scalars t prior))) (x (loghead 64 num)))
                 (:instance s03-a-typed-idle-layer-divider-accepts-the-encoded-signed-division
                            (regs (s03-iterative-engine-saved :divider prior))
                            (den (nth 1 (s03-normalization-scalars t prior))) (x (loghead 64 num)))
                 (:instance stories260k-fit03-128-released-layer-rms-divider-clocks-retire-the-exact-quotient-and-preserve-the-defined-layer-data
                            (d (nth 1 (s03-normalization-scalars t prior))) (x (loghead 64 num))
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior))))
                 (:instance stories260k-fit03-all-128-layer-divider-clocks-preserve-every-normalized-word
                            (d (nth 1 (s03-normalization-scalars t prior))) (x (loghead 64 num))
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior)))))
           :in-theory (union-theories '(signed-byte-p unsigned-byte-p integer-range-p posp
                                        acl2::commutativity-of-+ (:e expt) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
