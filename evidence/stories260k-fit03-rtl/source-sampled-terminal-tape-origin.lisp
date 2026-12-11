(in-package "SV")
(include-book "source-sampled-terminal-command-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-preterminal-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-the-source-command-history-threads-the-actual-reference-after-pins
  (equal (caddr (s03-run-active-sampler-command-history pins prior edge rom sampled cursor))
         (acl2::s03-sampled-reference-after-pins pins edge rom sampled))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history pins prior edge rom sampled cursor)
           :in-theory (union-theories '(s03-run-active-sampler-command-history
                                        (:induction s03-run-active-sampler-command-history)
                                        acl2::s03-sampled-reference-after-pins endp atom car-cons cdr-cons
                                        (:e endp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd stories260k-fit03-the-terminal-physical-length-and-generator-are-those-at-the-prepared-sampler-entry
  (b* ((common (s260-source-configuration))
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       (boundary (s03-service-state-after-pins prefix prior common))
       (pre (mv-nth 1 (s03-trained-work-edge boundary pin))))
    (implies (and (acl2::tp-pins-p prefix) (equal (len prefix) 3137) (equal left 3138)
                  (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom sampled))
      (and (equal (svex-env-lookup "length" pre) (len (acl2::tp-get :tape sampled)))
           (equal (svex-env-lookup "cached" pre) (nfix (acl2::tp-get :cached sampled)))
           (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) boundary)
           (equal (s03-saved-seed-and-generator boundary) (s03-saved-seed-and-generator prior)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-3137-pin-sampler-prefix-reaches-the-terminal-coordinate-with-related-tape-and-cache-contacts
                 (:instance s03-the-source-command-history-threads-the-actual-reference-after-pins (pins prefix))
                 (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                            (acl2::pins prefix) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :tape))
                 (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                            (acl2::pins prefix) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :cached))
                 (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                            (acl2::pins prefix) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :seed))
                 (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                            (acl2::pins prefix) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :rng)))
           :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                        s03-service-command-state-matches-reference-p
                                        (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
