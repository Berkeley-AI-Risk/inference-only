(in-package "SV")
(include-book "source-sampled-core-service-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-idle-engines"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-intake-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-intake-memory-relation-supplies-the-canonical-cursor-and-transaction
  (implies (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
    (and (s14-progress-domain (s03-pre-head-saved-cursor prior))
         (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
         (acl2::s03-sampled-latched-transaction-matches-p rom sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (service-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom sampled)))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (cursor '(list 1 0 pc age i j k ell pos limit))
       (after '(list 1 0 pc (1+ age) i j k ell pos limit))
       (sampler '(s03-service-sampler-state prior))
       (divider '(s03-iterative-engine-saved :divider prior))
       (root '(s03-iterative-engine-saved :root prior))
       (receiver '(s03-receiver-state prior))
       (layout `((equal (s03-pre-head-saved-cursor prior) ,cursor)
                 (natp pc) (< pc 98) (member-equal age '(0 1))
                 (equal (car pin) 1)))
       (typed `((s03-typed-sampler-registers-p ,sampler) (equal (car ,sampler) 0)
                (s03-typed-idle-engine-p :divider ,divider)
                (s03-typed-idle-engine-p :root ,root)))
       (reference `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                    (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
                    (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (physical-next
        `((equal (s03-pre-head-saved-cursor ,next) ,after)
          (equal (s03-iterative-engine-saved :divider ,next) ,divider)
          (equal (s03-iterative-engine-saved :root ,next) ,root)
          (equal (s03-service-sampler-state ,next) ,sampler)))
       (reference-next
        `((s03-sampled-pre-head-memory-matches-p ,next ,rom ,service-next ,greedy-next tail
                                             (car ,cache) (cadr ,cache) marks)
          (equal (acl2::tp-get :owner ,service-next) (acl2::tp-get :owner sampled))
          (equal (acl2::tp-get :plan ,service-next) (acl2::tp-get :plan sampled))
          (equal (acl2::tp-get :age ,service-next) (1+ age))
          (equal (acl2::tp-get :txn ,service-next) (acl2::s03-sampled-decoded-transaction ,rom sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,service-next)
                 (acl2::s03-sampled-decoded-transaction ,rom sampled)))))
    `(progn
       (local (defthmd s03-the-released-intake-step-keeps-the-physical-engines-and-sampler-and-advances-the-cursor
         (implies (and ,@layout ,@typed (s14-progress-domain ,cursor)
                       (equal (s03-head-contact "cancel" ,pre) 0))
           (and ,@physical-next))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (common ,common))
                        (:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines
                                   (engine :divider) (common ,common))
                        (:instance s03-a-released-pre-head-intake-clock-holds-both-typed-idle-engines
                                   (engine :root) (common ,common))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '((:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-released-intake-step-keeps-the-active-reference-fields-and-sampled-memory
         (implies (and ,@layout ,@reference
                       (equal (s03-head-contact "cancel" ,pre) 0))
           (and ,@reference-next))
         :hints (("Goal"
                  :use ((:instance s03-the-intake-memory-relation-supplies-the-canonical-cursor-and-transaction (rom ,rom))
                        (:instance stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
                                   (rom ,rom))
                        (:instance s03-the-active-reference-service-successor-obeys-the-same-source-memory-invariant-as-the-core-successor
                                   (pins pin) (rom ,rom) (source ,next) (greedy ,greedy-next)
                                   (shadow (car ,cache)) (dirty (cadr ,cache)))
                        (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                                   (rom ,rom))
                        (:instance acl2::s03-before-issue-the-released-reference-service-retains-the-decoded-transaction-and-owner
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(member-equal (:e equal) (:e nfix) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-intake-service-clock-retains-the-current-transaction-and-working-state
         (implies (and ,@layout ,@reference ,@typed
                       (s14-rxp ,receiver) (equal (s14-rx-decode ,receiver) (acl2::tp-get :rx sampled))
                       (s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial sampled)
                         physical-wait (len (acl2::tp-get :tape sampled)) 1 0 0 winner)
                       (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
                         (equal physical-wait (acl2::tp-get :wait sampled))))
           (and ,@(append physical-next reference-next)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance s03-the-intake-memory-relation-supplies-the-canonical-cursor-and-transaction (rom ,rom))
                        s03-the-released-intake-step-keeps-the-physical-engines-and-sampler-and-advances-the-cursor
                        s03-the-released-intake-step-keeps-the-active-reference-fields-and-sampled-memory)
                  :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
