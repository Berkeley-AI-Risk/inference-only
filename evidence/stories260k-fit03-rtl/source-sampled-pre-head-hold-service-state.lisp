(in-package "SV")
(include-book "source-sampled-pre-head-fast-hold-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-hold-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-nonretiring-fast-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-nonretiring-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-natural-noniterative-hold-age-is-one-of-the-four-hold-clocks
  (implies (and (natp age) (<= 3 age) (< age 7))
    (member-equal age '(3 4 5 6)))
  :hints (("Goal" :in-theory (enable natp member-equal) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (cursor '(list 1 0 pc age i j k ell pos limit))
       (after '(list 1 0 pc (1+ age) i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (engine `(if (equal ,code 11) :root :divider))
       (other `(if (equal ,engine :root) :divider :root))
       (ref-clock `(acl2::ts-cycle pin edge ,rom sampled))
       (ref-next `(mv-nth 0 ,ref-clock))
       (next-state '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (tx-next `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                      (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (controls
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
          (natp age) (<= 3 age) (< age (if ,iterative 127 7))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)
          (equal (car pin) 1) (bitp (cadr pin))
          (equal (car ghost) (acl2::tp-get :owner sampled))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
          (s03-physical-packet-header-state-p (mv-nth 1 (s03-configured-source-edge prior pin ,common))
            (acl2::tp-get :partial sampled) physical-wait (len (acl2::tp-get :tape sampled)) 1 0 0 winner)
          (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
            (equal physical-wait (acl2::tp-get :wait sampled)))
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)))
       (engine-before
        `(if ,iterative
             (and (s03-typed-idle-engine-p ,engine idle)
                  (s03-typed-idle-engine-p ,other (s03-iterative-engine-saved ,other prior))
                  (s03-iterative-slot-operand-domain-p ,engine x d)
                  (equal (s03-iterative-engine-saved ,engine prior)
                         (s03-iterative-slot-registers ,engine age x d idle)))
           (and (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))))
       (engine-after
        `(if ,iterative
             (and (equal (s03-iterative-engine-saved ,engine ,next)
                         (s03-iterative-slot-registers ,engine (1+ age) x d idle))
                  (equal (s03-iterative-engine-saved ,other ,next)
                         (s03-iterative-engine-saved ,other prior)))
           (and (equal (s03-iterative-engine-saved :divider ,next) (s03-iterative-engine-saved :divider prior))
                (equal (s03-iterative-engine-saved :root ,next) (s03-iterative-engine-saved :root prior)))))
       (record
        `((s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,next-state) ,ref-next
                                             (mv-nth 1 ,ref-clock) (mv-nth 2 ,ref-clock))
          (s03-sampled-pre-head-memory-matches-p ,next ,rom ,ref-next ,greedy-next tail (car ,cache) (cadr ,cache) marks)
          (equal (s03-pre-head-saved-cursor ,next) ,after)
          (s14-progress-domain ,after)
          ,engine-after
          (s14-rxp (s03-receiver-state ,next))
          (equal (s14-rx-decode (s03-receiver-state ,next)) (acl2::tp-get :rx ,ref-next))
          (s03-saved-transmit-state-matches-reference-p ,next ,tx-next nil)))
       (reference-state
        `((equal (acl2::tp-get :age ,ref-next) (1+ age))
          (equal (acl2::tp-get :plan ,ref-next) (acl2::tp-get :plan sampled))
          (equal (acl2::tp-get :ram ,ref-next) (acl2::tp-get :ram sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-next) (acl2::s03-sampled-decoded-transaction ,rom sampled))
          (equal (acl2::s03-reference-clock-scratch-marks ,rom sampled marks) marks)
          (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,ref-next) marks)
          (not (acl2::tp-get :tx ,ref-next))
          (equal (car (mv-nth 2 ,next-state)) (acl2::tp-get :owner ,ref-next))
          (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior)))))
    `(progn
       (local (defthmd s03-the-working-hold-service-keeps-the-reference-transaction-sampler-and-owner
         (implies (and ,@controls)
           (and ,@reference-state))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
                                   (rom ,rom))
                        (:instance stories260k-fit03-an-uncancelled-working-service-clock-keeps-the-reference-owner (rom ,rom))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-noniterative-hold-frame-matches-the-service-record-and-advances-to-the-next-age
         (implies (and ,@controls ,engine-before ,@reference-state (not ,iterative))
           (and ,@record))
         :hints (("Goal"
                  :use (s03-a-natural-noniterative-hold-age-is-one-of-the-four-hold-clocks
                        stories260k-fit03-a-noniterative-hold-service-clock-matches-and-preserves-the-working-state
                        s03-the-noniterative-controller-row-before-retirement-increments-only-the-cursor-age)
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-iterative-hold-frame-matches-the-service-record-and-advances-to-the-next-age
         (implies (and ,@controls ,engine-before ,@reference-state ,iterative)
           (and ,@record))
         :hints (("Goal"
                  :cases ((equal ,code 11))
                  :use ((:instance stories260k-fit03-an-iterative-hold-service-clock-matches-the-reference-and-keeps-the-working-state-related
                                   (pins pin) (engine ,engine)))
                  :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-released-pre-head-hold-matches-and-advances-the-complete-active-service-state
         (implies (and ,@controls ,engine-before)
           (and ,@record ,@reference-state))
         :hints (("Goal"
                  :use (s03-the-working-hold-service-keeps-the-reference-transaction-sampler-and-owner
                        s03-the-noniterative-hold-frame-matches-the-service-record-and-advances-to-the-next-age
                        s03-the-iterative-hold-frame-matches-the-service-record-and-advances-to-the-next-age)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
