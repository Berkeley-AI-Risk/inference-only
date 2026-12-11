(in-package "SV")
(include-book "source-sampled-pre-head-hold-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-service-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-nonissue-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-any-matched-fast-hold-read-sequence-passes-the-reference-check
  (implies (acl2::tp-v2-read-batch-p effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-read-batch-p acl2::tp-v2-match-reads)))))

(local (defthmd s03-identical-fast-hold-effects-pass-the-reference-check
  (acl2::tp-v2-effects-okp effects effects)
  :hints (("Goal"
           :use ((:instance s03-any-matched-fast-hold-read-sequence-passes-the-reference-check (seen nil)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (cursor '(list 1 0 pc age i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (reference `(acl2::ts-cycle pin edge ,rom sampled))
       (ref-next `(mv-nth 0 ,reference))
       (record '(mv-nth 1 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom sampled marks))
       (tx-after `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                       (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (boundary
        `((s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (natp pc) (< pc 98) (not (member-equal ,code '(9 11))) (member-equal age '(3 4 5 6))
          (equal (car pin) 1)))
       (typed
        '((s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)))
       (memory
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (consp (acl2::tp-get :plan sampled))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (released `(equal (s03-head-contact "cancel" ,pre) 0))
       (core-effects `(mv-nth 1 (acl2::ts-core-clock ,rom sampled))))
    `(progn
       (local (defthmd s03-a-released-noniterative-hold-clock-has-no-fault-and-keeps-the-unselected-engines
         (implies (and ,@boundary ,released ,@typed)
           (and (equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0))
                (equal (s03-iterative-engine-saved :divider ,next) (s03-iterative-engine-saved :divider prior))
                (equal (s03-iterative-engine-saved :root ,next) (s03-iterative-engine-saved :root prior))
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))))
         :hints (("Goal"
                  :cases ((equal ,code 2))
                  :use ((:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                                   (common ,common))
                        (:instance s03-the-measured-exponential-operation-cannot-raise-a-core-fault-without-an-issue (env ,env))
                        (:instance stories260k-fit03-a-fast-opcode-other-than-the-exponential-lut-cannot-raise-an-engine-fault
                                   (env ,env))
                        (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                                   (engine :root) (common ,common))
                        (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                                   (engine :divider) (common ,common))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(member-equal s03-iterative-opcode (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-noniterative-hold-service-clock-matches-and-preserves-the-working-state
         (implies (and ,@boundary ,@typed ,@memory (bitp (cadr pin))
                       (equal (car ghost) (acl2::tp-get :owner sampled))
                       (s14-rxp (s03-receiver-state prior))
                       (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
                       (s03-physical-packet-header-state-p
                         (mv-nth 1 (s03-configured-source-edge prior pin ,common))
                         (acl2::tp-get :partial sampled) physical-wait (len (acl2::tp-get :tape sampled)) 1 0 0 winner)
                       (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
                         (equal physical-wait (acl2::tp-get :wait sampled)))
                       (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil))
           (and (s03-sampled-clock-record-agrees-p ,rom ,record ,ref-next (mv-nth 1 ,reference) (mv-nth 2 ,reference))
                (s03-sampled-pre-head-memory-matches-p ,next ,rom ,ref-next ,greedy-next tail
                                                      (car ,cache) (cadr ,cache) ,marks-next)
                (equal (s03-pre-head-saved-cursor ,next) (cadr (s14-progress-row ,cursor 91)))
                (equal (s03-iterative-engine-saved :divider ,next) (s03-iterative-engine-saved :divider prior))
                (equal (s03-iterative-engine-saved :root ,next) (s03-iterative-engine-saved :root prior))
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))
                (s14-rxp (s03-receiver-state ,next))
                (equal (s14-rx-decode (s03-receiver-state ,next)) (acl2::tp-get :rx ,ref-next))
                (s03-saved-transmit-state-matches-reference-p ,next ,tx-after (acl2::tp-get :tx ,ref-next))))
         :hints (("Goal"
                  :use (s03-a-released-noniterative-hold-clock-has-no-fault-and-keeps-the-unselected-engines
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-the-released-fast-hold-clock-matches-the-empty-reference-core-effect
                                   (earlier-reads (cadr ghost)))
                        (:instance s03-identical-fast-hold-effects-pass-the-reference-check (effects ,core-effects))
                        (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree (rom ,rom))
                        (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                                   (pins pin) (rom ,rom))
                        (:instance stories260k-fit03-a-released-service-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                                   (pins pin)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                               member-equal car-cons cdr-cons (:e nth) (:e bitp) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
