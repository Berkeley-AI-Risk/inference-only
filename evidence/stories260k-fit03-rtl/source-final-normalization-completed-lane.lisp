(in-package "SV")
(include-book "source-final-normalization-lane-division"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-saturation-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-released-gain-scale-and-division-preserve-the-previously-normalized-prefix
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 144)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-normalization-prefix-matches-p lane prior normalized tape))
      (s03-normalization-prefix-matches-p lane next normalized tape)))
  :hints (("Goal"
           :expand ((s03-normalization-prefix-matches-p lane
                      (s03-service-state-after-pins pins prior (s260-source-configuration))
                      (s03-completed-final-normalization tape) tape))
           :use ((:instance s03-normalization-prefix-matches-p-necc
                            (count lane) (normalized (s03-completed-final-normalization tape))
                            (probe (s03-normalization-prefix-matches-p-witness lane
                                     (s03-service-state-after-pins pins prior (s260-source-configuration))
                                     (s03-completed-final-normalization tape) tape)))
                 (:instance stories260k-fit03-144-released-gain-scale-and-divider-clocks-prepare-the-reference-saturation-argument
                            (probe (s03-normalization-prefix-matches-p-witness lane
                                     (s03-service-state-after-pins pins prior (s260-source-configuration))
                                     (s03-completed-final-normalization tape) tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-152-released-final-normalization-clocks-complete-the-next-reference-lane
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 94 0 lane 0 0 0 pos pos))
       (end (s03-final-normalization-cursor-successor 97 7 lane pos))
       (next (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape))
       (den (acl2::s03-final-normalization-reference-denominator ram rom tape))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (unsigned-byte-p 6 lane) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 152)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-normalization-prefix-matches-p lane prior normalized tape))
      (and (s03-normalization-prefix-matches-p (1+ lane) next normalized tape)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (s03-final-normalization-activation-bank-matches-p next ram rom tape))))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior (s260-source-configuration))
                      (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                      (acl2::stories260k-fixed-rom) tape))
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 144) (common (s260-source-configuration)))
                 (:instance s03-released-gain-scale-and-division-preserve-the-previously-normalized-prefix
                            (pins (take 144 pins)))
                 (:instance stories260k-fit03-144-released-gain-scale-and-divider-clocks-prepare-the-reference-saturation-argument
                            (pins (take 144 pins)) (probe 0))
                 (:instance stories260k-fit03-144-released-gain-scale-and-divider-clocks-prepare-the-reference-saturation-argument
                            (pins (take 144 pins))
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior (s260-source-configuration))
                                     (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                                     (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior) (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape))
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior (s260-source-configuration))
                                    (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                                    (acl2::stories260k-fixed-rom) tape)))
                 s03-the-fresh-final-normalization-reference-denominator-fits-the-physical-word
                 (:instance stories260k-fit03-eight-released-saturation-clocks-write-one-fresh-normalized-lane-and-advance-the-source
                            (pins (nthcdr 144 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration))))
                 (:instance stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
                            (pc 97) (engine :divider) (pins (nthcdr 144 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration))))
                 (:instance stories260k-fit03-complete-released-gain-scale-and-saturation-slots-preserve-the-denominator-and-unwritten-banks
                            (pc 97) (pins (nthcdr 144 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration)))
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior (s260-source-configuration))
                                     (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)
                                     (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-complete-released-gain-scale-and-saturation-slots-preserve-the-denominator-and-unwritten-banks
                            (pc 97) (probe 0) (pins (nthcdr 144 pins)) (common (s260-source-configuration))
                            (prior (s03-service-state-after-pins (take 144 pins) prior (s260-source-configuration)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)
                                        (:e member-equal) (:e natp) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
