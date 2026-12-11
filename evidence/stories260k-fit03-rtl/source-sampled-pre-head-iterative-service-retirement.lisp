(in-package "SV")
(include-book "source-sampled-pre-head-iterative-retirement-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-the-iterative-transaction-result-is-its-fourth-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (cursor '(list 1 0 pc 127 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (engine `(if (equal ,code 11) :root :divider))
       (other `(if (equal ,engine :root) :divider :root))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (words `(s03-sampled-iterative-operand-words ,tx))
       (x `(car ,words))
       (d `(cadr ,words))
       (reference `(acl2::ts-cycle pin edge ,rom sampled))
       (ref-next `(mv-nth 0 ,reference))
       (observation '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom sampled marks))
       (tx-next `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                       (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (working
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (member-equal ,code '(9 11))
          (implies (equal ,code 9) (signed-byte-p 64 (cadar (cadr ,tx))))
          (s03-typed-idle-engine-p ,engine idle)
          (s03-typed-idle-engine-p ,other (s03-iterative-engine-saved ,other prior))
          (s03-iterative-slot-operand-domain-p ,engine ,x ,d)
          (equal (s03-iterative-engine-saved ,engine prior) (s03-iterative-slot-registers ,engine 127 ,x ,d idle))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)))
       (uart
        `((equal (car pin) 1) (bitp (cadr pin))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (equal (car ghost) (acl2::tp-get :owner sampled))
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
          (s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial sampled)
            physical-wait (len (acl2::tp-get :tape sampled)) 1 0 0 winner)
          (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
            (equal physical-wait (acl2::tp-get :wait sampled)))
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)))
       (physical-retirement
        `((equal (s03-head-contact "result" ,pre) (loghead 64 (cadddr ,tx)))
          (equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,next))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,next)))))
    `(progn
       (local (defthmd s03-the-running-divider-or-root-state-supplies-the-released-retirement-word
         (implies (and ,@working ,@uart)
           (and ,@physical-retirement))
         :hints (("Goal"
                  :cases ((equal ,code 11))
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (pins pin) (common ,common) (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                                   (rom ,rom) (age 127) (common ,common))
                        (:instance s03-the-sampled-iterative-transaction-value-uses-the-physical-slot-operands
                                   (rom ,rom))
                        (:instance s03-the-released-iterative-retirement-emits-the-reference-word-and-restores-typed-idle
                                   (pins pin) (common ,common) (engine ,engine) (x ,x) (d ,d)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-iterative-opcode
                                               member-equal (:e equal) (:e nth) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-iterative-retirement-matches-the-sampled-service-write-and-restores-both-idle-engines
         (implies (and ,@working ,@uart)
           (and ,@physical-retirement
                (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,observation) ,ref-next
                                                     (mv-nth 1 ,reference) (mv-nth 2 ,reference))
                (s03-sampled-pre-head-memory-matches-p ,next ,rom ,ref-next ,greedy-next tail
                                                      (car ,cache) (cadr ,cache) ,marks-next)
                (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,ref-next) ,marks-next)
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))
                (s14-rxp (s03-receiver-state ,next))
                (equal (s14-rx-decode (s03-receiver-state ,next)) (acl2::tp-get :rx ,ref-next))
                (s03-saved-transmit-state-matches-reference-p ,next ,tx-next nil)
                (not (acl2::tp-get :tx ,ref-next))
                (equal (car (mv-nth 2 ,observation)) (acl2::tp-get :owner ,ref-next))))
         :hints (("Goal"
                  :use (s03-the-running-divider-or-root-state-supplies-the-released-retirement-word
                        (:instance stories260k-fit03-a-correct-pre-head-retirement-matches-its-service-write-and-preserves-the-working-state
                                   (age 127)))
                  :in-theory (union-theories '(s03-the-iterative-transaction-result-is-its-fourth-field (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
