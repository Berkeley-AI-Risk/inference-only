(in-package "SV")
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-quiet-wait-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-embedding-wait-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-wait-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-intake-events"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-embedding-decoder-has-unit-second-and-third-loop-extents
  (implies (unsigned-byte-p 7 pos)
    (and (equal (nth 4 (s14-progress-decode 1 pos)) 1)
         (equal (nth 5 (s14-progress-decode 1 pos)) 1)))
  :rule-classes nil))

(local (defthm s03-the-embedding-first-fetch-cursor-has-no-second-third-or-layer-offset
  (implies (s14-progress-domain (list 1 0 1 0 i j k ell pos limit))
    (and (equal j 0) (equal k 0) (equal ell 0) (natp pos)))
  :hints (("Goal"
           :use (s03-the-embedding-decoder-has-unit-second-and-third-loop-extents)
           :expand ((s14-progress-domain (list 1 0 1 0 i j k ell pos limit)))
           :in-theory (e/d (nth unsigned-byte-p integer-range-p natp) (s14-progress-decode))
           :do-not-induct t))
  :rule-classes nil))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (first-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetched `(mv-nth 0 (s03-work-edge ,first-env)))
       (fetch `(mv-nth 1 (s03-work-edge ,first-env)))
       (wait `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,fetched wait-pin ,common))))
       (core-next `(mv-nth 0 (acl2::ts-core-clock ,rom sampled)))
       (service-next `(mv-nth 0 (acl2::ts-cycle fetch-pin edge ,rom sampled)))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (before '(list 1 0 pc 0 i j k ell pos limit))
       (common-hyp
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,before) (equal (s03-pre-head-saved-cursor prior) ,before)
          (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))))
       (indexed-hyp
        '((acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)))
       (core-owner `(acl2::tp-get :owner ,core-next))
       (core-observed `(mv-nth 1 (s03-observed-core-edge ,fetched wait-pin ,core-owner earlier-reads)))
       (core-effect `(mv-nth 1 (acl2::ts-core-clock ,rom ,core-next))))
    `(progn
       (local (defthmd s03-an-ordinary-wait-after-a-released-first-fetch-matches-the-next-core-effect
         (implies (and ,@common-hyp (not (member-equal pc '(1 48 76))))
           (equal ,core-observed ,core-effect))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
                                   (age 0) (pin fetch-pin) (rom ,rom))
                        (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (age 0) (pin fetch-pin) (common ,common))
                        (:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines
                                   (age 0) (engine :divider) (pin fetch-pin) (common ,common))
                        (:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines
                                   (age 0) (engine :root) (pin fetch-pin) (common ,common))
                        (:instance stories260k-fit03-a-released-nonlookup-wait-clock-matches-the-empty-reference-core-effect
                                   (prior ,fetched) (pin wait-pin) (rom ,rom) (sampled ,core-next)
                                   (greedy ,greedy-next) (shadow (car ,cache)) (dirty (cadr ,cache))))
                  :in-theory (union-theories '(member-equal (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-an-indexed-wait-after-a-released-first-fetch-matches-the-next-core-effect
         (implies (and ,@common-hyp ,@indexed-hyp (member-equal pc '(1 48 76)))
           (equal ,core-observed ,core-effect))
         :hints (("Goal"
                  :cases ((equal pc 1))
                  :use (s03-the-embedding-first-fetch-cursor-has-no-second-third-or-layer-offset
                        (:instance stories260k-fit03-the-released-embedding-wait-clock-matches-the-complete-reference-core-effect
                                   (lane i))
                        (:instance stories260k-fit03-the-released-exponential-wait-clock-matches-the-complete-reference-core-effect
                                   (request-pin wait-pin)))
                  :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-wait-after-a-released-service-fetch-matches-the-actual-reference-wait-effect
         (implies (and ,@common-hyp ,@indexed-hyp
                       (not (acl2::tp-get :tx sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
           (equal (mv-nth 1 (s03-observed-core-edge ,fetched wait-pin (acl2::tp-get :owner ,service-next) earlier-reads))
                  (mv-nth 1 (acl2::ts-core-clock ,rom ,service-next))))
         :hints (("Goal"
                  :cases ((member-equal pc '(1 48 76)))
                  :use (s03-an-ordinary-wait-after-a-released-first-fetch-matches-the-next-core-effect
                        s03-an-indexed-wait-after-a-released-first-fetch-matches-the-next-core-effect
                        (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                                   (age 0) (rom ,rom))
                        (:instance acl2::s03-the-first-service-transport-update-does-not-change-the-following-reference-wait-effects
                                   (acl2::pins fetch-pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled))
                        (:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                                   (acl2::pins fetch-pin) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::field :owner)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
