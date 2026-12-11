(in-package "SV")
(include-book "source-layer-normalization-ready-gain"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-divider-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-idle-root-registers-are-the-age-zero-state-for-the-layer-radicand
  (implies (and (s03-typed-idle-engine-p :root regs) (unsigned-byte-p 45 radicand))
    (and (s14-root-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs)
                               (nth 4 regs) (nth 6 regs) (nth 7 regs) radicand)
         (equal (s14-root-slot-state 0 radicand
                  (s14-root-cold (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 6 regs) (nth 7 regs)))
                regs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-idle-inputsp s14-root-slot-state
                                        (:e zp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-layer-rms-prefix-reaches-reference-gain-entry-with-the-original-idle-divider
  (let ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
        (next (s03-service-state-after-pins pins prior common))
        (div (s03-iterative-engine-saved :divider prior))
        (den (acl2::s03-final-normalization-reference-denominator ram rom tape)))
    (implies (and (member-equal pc '(2 59)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 656)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider div))
      (and (equal (s03-pre-head-saved-cursor next) (list 1 0 (+ pc 4) 0 0 0 0 ell pos limit))
           (s14-progress-domain (s03-pre-head-saved-cursor next))
           (equal (nth 1 (s03-normalization-scalars t next)) den) (posp den)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (equal (s03-iterative-engine-saved :divider next) div))))
  :hints (("Goal"
           :use (stories260k-fit03-656-released-layer-rms-clocks-produce-the-reference-denominator-and-the-gain-entry-activation-bank
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 528))
                 (:instance stories260k-fit03-all-528-released-layer-clear-square-and-bias-clocks-retain-either-typed-idle-engine
                            (engine :root) (pins (take 528 pins)))
                 (:instance stories260k-fit03-all-528-released-layer-clear-square-and-bias-clocks-retain-either-typed-idle-engine
                            (engine :divider) (pins (take 528 pins)))
                 (:instance stories260k-fit03-the-528-released-layer-clear-square-and-bias-clocks-prepare-the-reference-radicand
                            (pins (take 528 pins)))
                 (:instance s03-the-idle-root-registers-are-the-age-zero-state-for-the-layer-radicand
                            (regs (s03-iterative-engine-saved :root prior))
                            (radicand (acl2::s14-m1-op :mac 10737
                                       (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256)))
                 (:instance stories260k-fit03-released-layer-root-clocks-preserve-a-typed-idle-divider-through-retirement
                            (pc (+ pc 3)) (age 0) (pins (nthcdr 528 pins))
                            (prior (s03-service-state-after-pins (take 528 pins) prior common))
                            (iter (nth 1 (s03-iterative-engine-saved :root prior)))
                            (shift (nth 2 (s03-iterative-engine-saved :root prior)))
                            (remn (nth 3 (s03-iterative-engine-saved :root prior)))
                            (root (nth 4 (s03-iterative-engine-saved :root prior)))
                            (value (nth 6 (s03-iterative-engine-saved :root prior)))
                            (fault (nth 7 (s03-iterative-engine-saved :root prior)))
                            (radicand (acl2::s14-m1-op :mac 10737
                                       (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256))))
           :in-theory (union-theories '(s03-final-root-scalar-input-matches-p member-equal
                                        (:e natp) (:e <) (:e equal) (:e unsigned-byte-p)
                                        (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
