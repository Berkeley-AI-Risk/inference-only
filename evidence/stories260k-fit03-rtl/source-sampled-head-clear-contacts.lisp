(in-package "SV")
(include-book "source-head-clear-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-access-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-head-clear-probes-have-the-required-one-bit-control-widths
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
                                                         (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal"
           :in-theory (enable s03-four-state-words-fit-the-declared-widths-p s03-measured-paths
                              s03-bit-contact-components-fit-p s03-head-contact bitp)))))

(local (defthmd s03-the-logit-write-gate-and-row-are-the-middle-two-head-memory-probes
  (implies (equal (s03-measured-paths *s03-head-memory-control-paths* pre) (list 0 0 retire row 0 0 0))
    (and (equal (s03-head-contact "logit_we" pre) retire)
         (equal (s03-head-contact "logit_wa" pre) row)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-released-clear-state-identifies-the-measured-program-counter
  (implies (s03-released-head-state-p pre 98 age row 0)
    (equal (s03-head-contact "pc" pre) 98))
  :hints (("Goal"
           :in-theory (union-theories '(s03-released-head-state-p s03-head-contact s03-measured-paths
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-a-released-clear-clock-exposes-only-its-immediate-issue-and-selected-zero-retirement-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       (retire (if (equal age 7) 1 0)))
    (implies (and (s03-released-head-state-p pre 98 age row 0)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row))
      (and (s03-all-observed-pins-zero-p *s03-head-clear-unrelated-access-paths* pre)
           (equal (s03-head-contact "pc" pre) 98)
           (equal (s03-head-contact "op" pre) 0)
           (equal (s03-head-contact "arg0" pre) 0)
           (equal (s03-head-contact "multiply" pre) 0)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "logit_we" pre) retire)
           (equal (s03-head-contact "logit_wa" pre) row)
           (implies (or (equal age 2) (equal (s03-head-contact "simple_value" pre) 0))
             (equal (s03-head-contact "simple_value" post) 0))
           (implies (equal (s03-head-contact "simple_value" pre) 0)
             (equal (s03-head-contact "result" pre) 0)))))
  :hints (("Goal"
           :use (s03-a-released-logit-clear-issues-only-on-the-third-clock-and-selects-zero-copy
                 stories260k-fit03-the-zero-clear-copy-issues-holds-and-drives-the-measured-result-word
                 stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                 stories260k-fit03-at-the-physical-logit-clear-pc-the-observer-has-no-unrelated-access-enables
                 (:instance s03-the-released-clear-state-identifies-the-measured-program-counter
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-head-clear-probes-have-the-required-one-bit-control-widths
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-physical-head-scratch-ports-follow-the-released-slot-coordinate (pc 98) (column 0))
                 (:instance s03-the-logit-write-gate-and-row-are-the-middle-two-head-memory-probes
                            (pre (mv-nth 1 (s03-work-edge env))) (retire (if (equal age 7) 1 0)))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-head-clear-unrelated-access-paths*) (sample (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-described-head-memory-ports
                                        (:e unsigned-byte-p) (:e equal) (:e len) (:e repeat) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
