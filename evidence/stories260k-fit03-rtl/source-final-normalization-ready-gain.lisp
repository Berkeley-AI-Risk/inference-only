(in-package "SV")
(include-book "source-final-normalization-root-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-root-divider-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-released-final-clear-square-scan-and-bias-preserve-either-idle-iterative-engine
  (b* ((entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (regs (s03-iterative-engine-saved engine prior))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 528)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 512) (pins (nthcdr 8 pins))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 90) (pins (take 8 pins)))
                 (:instance stories260k-fit03-every-released-square-row-preserves-either-idle-iterative-engine-without-assuming-arithmetic-values
                            (lane 0) (n 64) (pins (take 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 92) (lane 0) (pins (nthcdr 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 512 (nthcdr 8 pins))
                                     (s03-service-state-after-pins (take 8 pins) prior common) common))))
           :in-theory (union-theories '(s03-final-square-scan-cursor s03-final-normalization-cursor-successor
                                        (:e natp) (:e equal) (:e <) (:e member-equal)
                                        (:e binary-+) (:e binary-*) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-typed-idle-root-state-can-receive-the-defined-final-radicand
  (implies (and (s03-typed-idle-engine-p :root regs) (unsigned-byte-p 45 radicand))
    (and (equal regs (s14-root-cold (nth 1 regs) (nth 2 regs) (nth 3 regs)
                                   (nth 4 regs) (nth 6 regs) (nth 7 regs)))
         (s14-root-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs)
                               (nth 4 regs) (nth 6 regs) (nth 7 regs) radicand)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-idle-inputsp (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-the-released-final-normalization-root-prefix-enters-the-gain-scan-with-the-reference-denominator-and-idle-divider
  (b* ((entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (end (list 1 0 94 0 0 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 656)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next))
                  (acl2::s03-final-normalization-reference-denominator ram rom tape))
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (equal (s03-iterative-engine-saved :divider next)
                  (s03-iterative-engine-saved :divider prior)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-clear-scan-bias-and-root-prefix-prepares-the-reference-denominator-for-gain
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 528))
                 (:instance s03-the-released-final-clear-square-scan-and-bias-preserve-either-idle-iterative-engine
                            (pins (take 528 pins)) (engine :root))
                 (:instance s03-the-released-final-clear-square-scan-and-bias-preserve-either-idle-iterative-engine
                            (pins (take 528 pins)) (engine :divider))
                 (:instance stories260k-fit03-the-released-clear-scan-and-bias-prefix-prepares-the-reference-root-radicand
                            (pins (take 528 pins)))
                 (:instance s03-the-typed-idle-root-state-can-receive-the-defined-final-radicand
                            (regs (s03-iterative-engine-saved :root prior))
                            (radicand (acl2::s14-m1-op :mac 10737
                                         (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256)))
                 (:instance stories260k-fit03-all-128-released-final-root-clocks-preserve-the-idle-divider
                            (lane 0) (pins (nthcdr 528 pins))
                            (prior (s03-service-state-after-pins (take 528 pins) prior common))
                            (iter (nth 1 (s03-iterative-engine-saved :root prior)))
                            (shift (nth 2 (s03-iterative-engine-saved :root prior)))
                            (remn (nth 3 (s03-iterative-engine-saved :root prior)))
                            (root (nth 4 (s03-iterative-engine-saved :root prior)))
                            (value (nth 6 (s03-iterative-engine-saved :root prior)))
                            (fault (nth 7 (s03-iterative-engine-saved :root prior)))
                            (radicand (acl2::s14-m1-op :mac 10737
                                         (acl2::s14-rms-scan (acl2::s14-rms-input-sequence 0 64 ram rom tape) 0) 256))))
           :in-theory (union-theories '(s03-final-root-scalar-input-matches-p
                                        (:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
