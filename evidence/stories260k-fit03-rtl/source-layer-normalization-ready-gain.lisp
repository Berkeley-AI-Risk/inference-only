(in-package "SV")
(include-book "source-layer-normalization-biased-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-fast-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-root-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthm s03-the-idle-layer-root-can-accept-its-defined-radicand
  (implies (and (s03-typed-idle-engine-p :root regs) (unsigned-byte-p 45 radicand))
    (and (equal regs (s14-root-cold (nth 1 regs) (nth 2 regs) (nth 3 regs)
                                   (nth 4 regs) (nth 6 regs) (nth 7 regs)))
         (s14-root-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs)
                               (nth 4 regs) (nth 6 regs) (nth 7 regs) radicand)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-idle-inputsp (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-the-layer-root-is-the-reference-denominator-for-either-gain-bank
  (let* ((sum (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0))
         (radicand (acl2::s14-m1-op :mac 10737 sum 256))
         (den (acl2::s03-final-normalization-reference-denominator ram rom tape)))
    (equal (acl2::tp-value :isqrt (list (list :immediate radicand))) den))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-final-normalization-reference-denominator
                                        acl2::s14-m1-op acl2::tp-value nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-reference-radicand-is-positive
  (posp (acl2::s14-m1-op :mac 10737
          (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256))
  :hints (("Goal"
           :use ((:instance acl2::s14-rms-squared-sum-always-natural
                            (acl2::xs (acl2::s14-rms-input-sequence 0 64 ram rom tape)) (acl2::ss 0)))
           :in-theory (e/d (acl2::s14-m1-op acl2::tp-value posp natp)
                           (acl2::s14-rms-input-sequence acl2::s14-rms-scan))
           :do-not-induct t))))

(local (defthmd s03-the-layer-reference-denominator-is-positive
  (posp (acl2::s03-final-normalization-reference-denominator ram rom tape))
  :hints (("Goal"
           :use (s03-the-layer-reference-radicand-is-positive
                 (:instance acl2::s14-m1-isqrt-produces-a-positive-integer
                            (acl2::rad (acl2::s14-m1-op :mac 10737
                                         (acl2::s14-rms-scan
                                          (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256))))
           :in-theory (union-theories '(acl2::s03-final-normalization-reference-denominator posp)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-656-released-layer-rms-clocks-produce-the-reference-denominator-and-the-gain-entry-activation-bank
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 4) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved :root prior))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 656)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root regs))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den) (posp den)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 528))
                 (:instance stories260k-fit03-the-528-released-layer-clear-square-and-bias-clocks-prepare-the-reference-radicand
                            (pins (take 528 pins)))
                 (:instance stories260k-fit03-all-528-released-layer-clear-square-and-bias-clocks-retain-either-typed-idle-engine
                            (engine :root) (pins (take 528 pins)))
                 (:instance s03-the-idle-layer-root-can-accept-its-defined-radicand
                            (regs (s03-iterative-engine-saved :root prior))
                            (radicand (acl2::s14-m1-op :mac 10737
                                       (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256)))
                 (:instance stories260k-fit03-the-128-released-layer-root-clocks-retire-the-reference-denominator-and-preserve-the-activations
                            (pc (+ pc 3)) (pins (nthcdr 528 pins))
                            (prior (s03-service-state-after-pins (take 528 pins) prior common))
                            (iter (nth 1 (s03-iterative-engine-saved :root prior)))
                            (shift (nth 2 (s03-iterative-engine-saved :root prior)))
                            (remn (nth 3 (s03-iterative-engine-saved :root prior)))
                            (root (nth 4 (s03-iterative-engine-saved :root prior)))
                            (value (nth 6 (s03-iterative-engine-saved :root prior)))
                            (fault (nth 7 (s03-iterative-engine-saved :root prior)))
                            (probe (let ((lane (s03-final-normalization-activation-bank-matches-p-witness
                                                (s03-service-state-after-pins pins prior common) ram rom tape)))
                                     (if (unsigned-byte-p 6 lane) lane 0)))
                            (radicand (acl2::s14-m1-op :mac 10737
                                       (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256)))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved (s03-service-state-after-pins (take 528 pins) prior common))
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                   (s03-service-state-after-pins pins prior common) ram rom tape)))
                 s03-the-layer-root-is-the-reference-denominator-for-either-gain-bank
                 s03-the-layer-reference-denominator-is-positive)
           :in-theory (union-theories '(s03-final-root-scalar-input-matches-p member-equal
                                        (:e natp) (:e <) (:e equal) (:e unsigned-byte-p)
                                        (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
