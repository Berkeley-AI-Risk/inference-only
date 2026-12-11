(in-package "SV")
(include-book "source-sampled-pre-head-observed-retirement-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-service-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-owner"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-retirement-record-with-an-identical-event-list-satisfies-the-effect-comparison
  (implies (not (acl2::tp-v2-read-batch-p effects))
    (acl2::tp-v2-effects-okp effects effects))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(local (defthmd s03-a-single-reference-retirement-write-is-not-a-read-batch
  (not (acl2::tp-v2-read-batch-p (list (list :write owner dst value))))
  :hints (("Goal" :in-theory (enable acl2::tp-v2-read-batch-p)))))

(local (defthmd s03-the-numbered-retirement-value-is-the-fourth-transaction-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (cursor '(list 1 0 pc age i j k ell pos limit))
       (reference `(acl2::ts-cycle pin edge ,rom sampled))
       (ref-next `(mv-nth 0 ,reference))
       (record '(mv-nth 1 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (ghost-next '(mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom sampled marks))
       (tx-after `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                       (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (transaction `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (dst `(nth 2 ,transaction))
       (value `(nth 3 ,transaction))
       (owner '(acl2::tp-get :owner sampled))
       (reference-effects `(mv-nth 1 (acl2::ts-core-clock ,rom sampled)))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
          (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (equal (car pin) 1) (bitp (cadr pin))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (retirement
        `((equal (s03-head-contact "result" ,pre) (loghead 64 ,value))
          (equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,next))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,next))))
       (uart
        `((equal (car ghost) ,owner)
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
          (s03-physical-packet-header-state-p (mv-nth 1 (s03-configured-source-edge prior pin ,common))
            (acl2::tp-get :partial sampled) physical-wait (len (acl2::tp-get :tape sampled)) 1 0 0 winner)
          (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
            (equal physical-wait (acl2::tp-get :wait sampled)))
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)))
       (released `(equal (s03-head-contact "cancel" ,pre) 0))
       (matched-effects
        `(acl2::tp-v2-effects-okp ,reference-effects
            (mv-nth 1 (s03-observed-core-edge prior pin (car ghost) (cadr ghost)))))
       (updated-memory
        `((s03-sampled-pre-head-memory-matches-p ,next ,rom ,ref-next ,greedy-next tail
                                                (car ,cache) (cadr ,cache) ,marks-next)
          (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,ref-next) ,marks-next)
          (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))))
       (updated-transport
        `((s03-sampled-clock-record-agrees-p ,rom ,record ,ref-next (mv-nth 1 ,reference) (mv-nth 2 ,reference))
          (s14-rxp (s03-receiver-state ,next))
          (equal (s14-rx-decode (s03-receiver-state ,next)) (acl2::tp-get :rx ,ref-next))
          (s03-saved-transmit-state-matches-reference-p ,next ,tx-after nil)
          (not (acl2::tp-get :tx ,ref-next))
          (equal (car ,ghost-next) (acl2::tp-get :owner ,ref-next)))))
    `(progn
       (local (defthmd s03-the-released-retirement-record-has-the-exact-matched-core-write
         (implies (and ,@boundary ,@retirement ,released (equal (car ghost) ,owner))
           ,matched-effects)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-pre-head-retirement-clock-matches-the-sampled-write-effect
                                   (earlier-reads (cadr ghost)))
                        (:instance s03-the-aligned-sampled-pre-head-retirement-reports-the-exact-reference-write (rom ,rom))
                        (:instance s03-a-single-reference-retirement-write-is-not-a-read-batch
                                   (owner ,owner) (dst ,dst) (value ,value))
                        (:instance s03-a-retirement-record-with-an-identical-event-list-satisfies-the-effect-comparison
                                   (effects ,reference-effects)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-matching-retirement-clock-keeps-the-related-service-memory-and-sampler
         (implies (and ,@boundary ,@retirement ,released)
           (and ,@updated-memory))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-service-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                                   (pins pin))
                        (:instance stories260k-fit03-a-released-matching-sampled-core-clock-preserves-all-marked-physical-scalars
                                   (rom ,rom))
                        (:instance s03-the-numbered-retirement-value-is-the-fourth-transaction-field
                                   (transaction ,transaction))
                        (:instance acl2::s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                                   (acl2::pins pin) (acl2::s sampled) (acl2::rom ,rom) (acl2::edge edge) (acl2::field :ram))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-matching-retirement-clock-keeps-the-related-service-uart-and-owner
         (implies (and ,@boundary ,@uart ,matched-effects)
           (and ,@updated-transport))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                                   (pins pin) (rom ,rom))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins pin) (acl2::rom ,rom) (acl2::s sampled) (acl2::edge edge))
                        (:instance stories260k-fit03-an-uncancelled-working-service-clock-keeps-the-reference-owner
                                   (rom ,rom)))
                  :in-theory (union-theories '((:e equal) (:e <)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-correct-pre-head-retirement-matches-its-service-write-and-preserves-the-working-state
         (implies (and ,@boundary ,@retirement ,@uart)
           (and ,@updated-memory ,@updated-transport))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        s03-the-released-retirement-record-has-the-exact-matched-core-write
                        s03-the-matching-retirement-clock-keeps-the-related-service-memory-and-sampler
                        s03-the-matching-retirement-clock-keeps-the-related-service-uart-and-owner)
                  :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
