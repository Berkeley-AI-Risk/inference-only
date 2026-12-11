(in-package "SV")
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-related-length"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-ready-physical-sampler-with-one-clock-left-is-at-the-terminal-crossing
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (equal (s03-saved-local-sampler-clock-budget saved) 1))
    (and (equal (car saved) 9) (equal (cadr saved) 511)))
  :hints (("Goal"
           :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                              s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-3137-pin-sampler-prefix-reaches-the-terminal-coordinate-with-related-tape-and-cache-contacts
  (b* ((common (s260-source-configuration))
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       ((list next next-edge reference next-tx-cursor)
        (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor))
       (saved (s03-service-sampler-state next))
       (pre (mv-nth 1 (s03-trained-work-edge next pin))))
    (implies (and (acl2::tp-pins-p prefix) (equal (len prefix) 3137) (equal left 3138)
                  (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom sampled))
      (and (s03-released-uncleared-sampling-pin-prefix-p prefix prior common)
           (equal next (s03-service-state-after-pins prefix prior common))
           (s03-active-sampler-command-history-state-p next next-edge reference next-tx-cursor)
           (equal (car saved) 9) (equal (cadr saved) 511)
           (equal (acl2::tp-get :phase reference) :cross)
           (equal (acl2::tp-get :row reference) 511)
           (equal (svex-env-lookup "length" pre) (len (acl2::tp-get :tape reference)))
           (equal (svex-env-lookup "cached" pre) (nfix (acl2::tp-get :cached reference))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
                            (pins prefix))
                 (:instance s03-a-ready-physical-sampler-with-one-clock-left-is-at-the-terminal-crossing
                            (saved (s03-service-sampler-state
                                     (car (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor)))))
                 (:instance acl2::s03-the-reference-sampler-timing-budget-identifies-the-terminal-row
                            (acl2::s (caddr (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor))))
                 (:instance stories260k-fit03-the-actual-tape-and-cache-length-contacts-read-the-related-reference-counts
                            (prior (car (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor)))
                            (reference (caddr (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor)))
                            (pins pin)))
           :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                        (:e binary-+) (:e unary--) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
