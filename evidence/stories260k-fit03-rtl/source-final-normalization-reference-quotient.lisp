(in-package "SV")
(include-book "source-final-normalization-divider-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-divider-bank-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-defined-final-denominator-and-numerator-at-slot-entry-are-the-physical-saved-scalars
  (let ((scalars (s03-normalization-scalars t saved)))
    (implies (and (equal (nth 1 scalars) den) (equal (nth 2 scalars) x))
      (s03-final-divider-scalar-inputs-match-p 0 saved x den)))
  :hints (("Goal" :in-theory (enable s03-normalization-scalars s03-final-divider-scalar-inputs-match-p nth)))))

(local (defthm s03-the-idle-divider-register-layout-is-the-cold-slot-state-for-the-current-fitted-divisor
  (implies (and (s03-typed-idle-engine-p :divider regs) (unsigned-byte-p 64 x)
                (signed-byte-p 48 den) (posp den))
    (and (equal regs (s14-div-cold (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                                  (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs)))
         (s14-div-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                              (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs) x den)))
  :hints (("Goal" :in-theory (e/d (s03-typed-idle-engine-p s14-div-idle-inputsp
                                   signed-byte-p unsigned-byte-p integer-range-p posp)
                                  (s14-div-cold s14-div-wordsp nth))))
  :rule-classes nil))

(local (defthm s03-the-encoded-final-numerator-is-a-defined-64-bit-word
  (unsigned-byte-p 64 (loghead 64 numerator))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))
  :rule-classes nil))

(local (defthm s03-the-final-reference-division-result-is-the-value-of-the-two-transaction-words
  (let* ((tx (acl2::s03-reference-final-normalization-division lane rom tape))
         (left (cadar (cadr tx)))
         (right (cadadr (cadr tx))))
    (implies (natp lane)
      (equal (acl2::s03-reference-final-normalization-divided-word lane rom tape)
             (round left (max 1 right)))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-division-transaction-reads-the-reference-numerator-and-root
                            (acl2::rom rom) (acl2::lane lane) (acl2::tape tape))
                 (:instance acl2::stories260k-fit03-the-final-normalization-division-retirement-supplies-the-next-saturation-argument
                            (acl2::rom rom) (acl2::lane lane) (acl2::tape tape)))
           :in-theory (union-theories '(acl2::tp-value nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm s03-the-signed-final-numerator-recovers-its-reference-value-from-the-physical-word
  (implies (signed-byte-p 64 numerator)
    (equal (logext 64 (loghead 64 numerator)) numerator))
  :hints (("Goal"
           :in-theory (enable bitops::cancel-loghead-under-logext acl2::logext-identity)))
  :rule-classes nil))

(local (defthmd s03-the-reference-saturated-lane-reads-the-fitted-rounded-quotient-of-its-gained-numerator-and-denominator
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) nil rom nil))
       (numerator (acl2::s14-rms-gained-numerator x gain))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (ref (acl2::s03-reference-final-normalization-divided-word lane rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane))
      (and (signed-byte-p 64 numerator) (unsigned-byte-p 64 (loghead 64 numerator))
           (signed-byte-p 48 den) (posp den) (unsigned-byte-p 48 den)
           (signed-byte-p 64 ref)
           (equal (acl2::tp-value :div (list (list :immediate (logext 64 (loghead 64 numerator))) (list :immediate den)))
                  ref))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-divider-reference-inputs-are-the-two-gain-products-and-root-of-the-fresh-activation-bank
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::lane lane) (acl2::tape tape))
                 (:instance s03-the-encoded-final-numerator-is-a-defined-64-bit-word
                            (numerator (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                       lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance acl2::stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
                            (acl2::lane lane) (acl2::tape tape))
                 (:instance s03-the-final-reference-division-result-is-the-value-of-the-two-transaction-words
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::stories260k-fit03-the-final-normalization-division-retirement-supplies-the-next-saturation-argument
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::lane lane) (acl2::tape tape))
                 (:instance s03-the-signed-final-numerator-recovers-its-reference-value-from-the-physical-word
                            (numerator (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                       lane (acl2::stories260k-fixed-rom) tape))))))
           :in-theory (union-theories '(signed-byte-p unsigned-byte-p integer-range-p posp natp
                                        bitops::unsigned-byte-p-of-loghead bitops::cancel-loghead-under-logext acl2::logext-identity
                                        acl2::tp-value nth car-cons cdr-cons (:e expt) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-physical-final-divider-slot-prepares-the-reference-saturation-argument-and-preserves-the-other-lanes
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 96 0 lane 0 0 0 pos pos))
       (end (list 1 0 97 0 lane 0 0 0 pos pos))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (gain (acl2::tp-read (list :rom :final 0 0 lane) nil rom nil))
       (numerator (loghead 64 (acl2::s14-rms-gained-numerator x gain)))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (ref (acl2::s03-reference-final-normalization-divided-word lane rom tape))
       (scalars (s03-normalization-scalars t prior))
       (regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (equal (nth 1 scalars) den) (equal (nth 2 scalars) numerator)
                  (s03-typed-idle-engine-p :divider regs))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 ref)) (signed-byte-p 64 ref)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next) (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next) (s03-physical-final-normalization-word probe prior))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use (s03-the-reference-saturated-lane-reads-the-fitted-rounded-quotient-of-its-gained-numerator-and-denominator
                 (:instance s03-the-defined-final-denominator-and-numerator-at-slot-entry-are-the-physical-saved-scalars
                            (saved prior) (den (nth 1 (s03-normalization-scalars t prior)))
                            (x (nth 2 (s03-normalization-scalars t prior))))
                 (:instance s03-the-idle-divider-register-layout-is-the-cold-slot-state-for-the-current-fitted-divisor
                            (regs (s03-iterative-engine-saved :divider prior)) (den (nth 1 (s03-normalization-scalars t prior)))
                            (x (nth 2 (s03-normalization-scalars t prior))))
                 (:instance stories260k-fit03-the-complete-released-normalization-divide-clocks-retire-the-exact-quotient-and-restore-typed-idle
                            (x (nth 2 (s03-normalization-scalars t prior))) (d (nth 1 (s03-normalization-scalars t prior))))
                 (:instance stories260k-fit03-128-released-divider-clocks-preserve-the-physical-activation-bank-normalized-bank-and-denominator
                            (x (nth 2 (s03-normalization-scalars t prior))) (d (nth 1 (s03-normalization-scalars t prior)))
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
