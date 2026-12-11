(in-package "SV")
(include-book "source-final-normalization-ready-gain"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-gain-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-final-normalization-phase-computes-the-fresh-reference-input-to-the-physical-head
  (b* ((common (s260-source-configuration))
       (entry (list 1 0 90 0 lane 0 0 0 pos pos))
       (end (list 1 0 98 0 0 0 0 0 pos pos))
       (after (s03-service-state-after-pins pins prior common))
       (rom (acl2::stories260k-fixed-rom))
       (ram (acl2::s03-fresh-model-before-final-normalization rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (acl2::m5dp-token-list-p tape)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 10384)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))
      (and (equal (s03-pre-head-saved-cursor after) end)
           (s14-progress-domain end)
           (s03-physical-normalization-matches-reference-p after (s03-completed-final-normalization tape) tape)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider after)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 656) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-final-normalization-root-prefix-enters-the-gain-scan-with-the-reference-denominator-and-idle-divider
                            (common (s260-source-configuration)) (pins (take 656 pins))
                            (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::s03-fresh-model-before-final-normalization (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-the-fully-released-final-gain-scan-establishes-the-physical-vocabulary-head-input
                            (pins (nthcdr 656 pins))
                            (prior (s03-service-state-after-pins (take 656 pins) prior (s260-source-configuration)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
