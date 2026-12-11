(in-package "SV")
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-source-observer-successor-is-the-configured-service-clock-successor
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-source-terminal-state-of-an-observed-pin-prefix-is-the-actual-configured-state
  (equal (car (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))
         (s03-service-state-after-pins pins source (s260-source-configuration)))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference)
           :in-theory (e/d (s03-source-and-reference-state-after-clocks s03-service-state-after-pins
                            s03-the-source-observer-successor-is-the-configured-service-clock-successor)
                           (s03-observe-sampled-source-edge s03-configured-source-edge acl2::ts-cycle)))))

(defthmd s03-the-reference-terminal-state-of-an-observed-pin-prefix-is-the-actual-service-state
  (implies (natp edge)
    (equal (nth 3 (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))
           (acl2::s03-sampled-reference-after-pins pins edge rom reference)))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference)
           :in-theory (e/d (s03-source-and-reference-state-after-clocks acl2::s03-sampled-reference-after-pins
                            natp nfix)
                           (s03-observe-sampled-source-edge acl2::ts-cycle)))))
