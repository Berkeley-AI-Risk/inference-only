(in-package "SV")
(include-book "source-final-normalization-activation-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-layer-activation-read-port-projects-the-saved-word-on-both-sides-of-the-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "x_q" pre) (s03-saved-final-normalization-x-operand prior))
         (equal (s03-head-contact "x_q" post) (s03-saved-final-normalization-x-operand next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "x_q")))))
           :in-theory (union-theories '(s03-saved-final-normalization-x-operand s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-cropping-a-defined-layer-activation-to-sixteen-bits-keeps-the-word
  (implies (unsigned-byte-p 16 word)
    (equal (4vec-zero-ext 16 word) word))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(defthm stories260k-fit03-two-layer-square-or-gain-intake-clocks-deliver-the-selected-activation-to-the-physical-issue
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (word (s03-physical-pre-normalization-x-word lane prior)))
    (implies (and (member-equal pc '(3 6 60 63)) (unsigned-byte-p 6 lane)
                  (unsigned-byte-p 16 word)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* fetch) (list pc 0 lane 0 1 0))
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* waiting) (list pc 1 lane 0 1 0)))
      (equal (s03-head-contact "x_q" issue) word)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-live-pre-head-activation-bank-reads-and-writes-only-the-selected-lanes
                            (pins fetch-pin) (probe lane) (age 0) (column 0) (store 0))
                 (:instance stories260k-fit03-the-live-pre-head-activation-bank-reads-and-writes-only-the-selected-lanes
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin) (probe lane) (age 1) (column 0) (store 0))
                 (:instance s03-the-layer-activation-read-port-projects-the-saved-word-on-both-sides-of-the-clock (pins fetch-pin))
                 (:instance s03-the-layer-activation-read-port-projects-the-saved-word-on-both-sides-of-the-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin))
                 (:instance s03-the-layer-activation-read-port-projects-the-saved-word-on-both-sides-of-the-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common))))
                            (pins issue-pin))
                 (:instance s03-cropping-a-defined-layer-activation-to-sixteen-bits-keeps-the-word
                            (word (s03-physical-pre-normalization-x-word lane prior))))
           :in-theory (union-theories '(member-equal (:e equal) (:e <) (:e unsigned-byte-p) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
