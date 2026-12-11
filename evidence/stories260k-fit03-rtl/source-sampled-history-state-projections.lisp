(in-package "SV")
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-observer-clock-saves-the-actual-configured-source-successor
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
  (b* (((list source after-edge & after-reference)
        (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)))
    (implies (natp edge)
      (and (equal source (s03-service-state-after-pins pins prior (s260-source-configuration)))
           (equal after-edge (+ edge (len pins)))
           (equal after-reference (acl2::s03-sampled-reference-after-pins pins edge rom reference)))))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
           :in-theory (set-difference-theories
                        (union-theories '(s03-source-and-reference-state-after-clocks s03-service-state-after-pins
                                          acl2::s03-sampled-reference-after-pins
                                          s03-the-observer-clock-saves-the-actual-configured-source-successor
                                          len endp atom natp nfix fix car-cons cdr-cons
                                          (:e len) (:e zp) (:e binary-+) (:e equal)
                                          associativity-of-+ commutativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0)
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :expand ((s03-source-and-reference-state-after-clocks pins prior edge ghost rom reference)
                    (s03-service-state-after-pins pins prior (s260-source-configuration))
                    (acl2::s03-sampled-reference-after-pins pins edge rom reference)))))
