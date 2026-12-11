(in-package "SV")
(include-book "source-embedding-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-weight-interpretation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-embedding-issue-observer-reads-the-saved-weight-loaded-on-the-wait-edge
  (b* (((mv next & wait-post) (s03-work-edge (s03-source-edge-environment prior wait-pin common)))
       ((mv & issue post) (s03-work-edge (s03-source-edge-environment next issue-pin common)))
       ((mv observed-issue &) (s03-core-effect-probe-pair
                               (s03-source-edge-environment next issue-pin common) issue post)))
    (equal (s260-core-pin "weight_q" observed-issue)
           (s03-head-contact "weight_q" wait-post)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "weight_q"))) (pins wait-pin))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "weight_q"))) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior wait-pin common)))))
                 (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior wait-pin common)))
                                  issue-pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-measured-paths s260-port-values s260-core-pin s260-pin s03-head-contact
                                          (:e s03-contact-saved-state-check-p) (:e svar) (:e endp) (:e equal)
                                          car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-binary-embedding-token-and-lane-are-natural
  (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane))
    (and (natp token) (natp lane)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthmd s03-the-observed-embedding-issue-word-is-the-coefficient-from-the-actual-wait-clock
  (b* ((common (s260-source-configuration))
       ((mv next wait &) (s03-work-edge (s03-source-edge-environment prior wait-pin common)))
       (issue-env (s03-source-edge-environment next issue-pin common))
       ((mv & issue post) (s03-work-edge issue-env))
       ((mv observed-issue &) (s03-core-effect-probe-pair issue-env issue post))
       (key (list :rom :emb 0 token lane))
       (word (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) wait)
                         '(1 1 1))
                  (equal (s03-head-contact "ii" wait) lane)
                  (equal (s03-head-contact "token_operand" wait) token))
      (equal (s260-pin-word (s260-core-pin "weight_q" observed-issue) 10 t) word)))
  :hints (("Goal"
           :use (s03-a-binary-embedding-token-and-lane-are-natural
                 (:instance stories260k-fit03-the-actual-embedding-weight-read-latches-the-trained-token-row-and-activation-lane
                            (pins wait-pin))
                 (:instance s03-the-embedding-issue-observer-reads-the-saved-weight-loaded-on-the-wait-edge
                            (common (s260-source-configuration)))
                 s03-the-fitted-embedding-coefficient-sign-extends-to-the-exact-reference-activation
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 10) (word (acl2::tp-read (list :rom :emb 0 token lane)
                                                            ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge (:e posp) (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
