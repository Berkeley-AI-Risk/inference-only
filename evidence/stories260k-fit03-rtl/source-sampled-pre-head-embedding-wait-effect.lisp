(in-package "SV")
(include-book "source-sampled-pre-head-embedding-read-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-core-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-embedding-wait-clock-matches-the-complete-reference-core-effect
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (owner (acl2::tp-get :owner sampled-next)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pos)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (equal (mv-nth 1 (s03-observed-core-edge fetched wait-pin owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled-next)))))
  :hints (("Goal"
           :use (s03-the-released-embedding-wait-clock-uses-the-fetched-reference-token
                 s03-the-physical-embedding-wait-rom-read-is-the-corresponding-sampled-reference-effect
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pc 1) (age 0) (pins fetch-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pc 1) (age 0) (i lane) (j 0) (k 0) (ell 0)
                            (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
                            (pc 1) (age 0) (i lane) (j 0) (k 0) (ell 0)
                            (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                            (pin wait-pin) (pc 1) (i lane) (j 0) (k 0) (ell 0)
                            (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-the-released-noniterative-wait-clock-emits-only-the-indexed-rom-read
                            (pin wait-pin) (pc 1) (i lane) (j 0) (k 0) (ell 0)
                            (owner (acl2::tp-get :owner (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(nth car-cons cdr-cons
                                          (:e member-equal) (:e unsigned-byte-p) (:e equal)
                                          (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
