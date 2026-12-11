(in-package "SV")
(include-book "source-sampled-pre-head-hold-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-engine-issue-contract"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-fault-checks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-valid-issue-cursor-also-admits-its-first-hold-age
  (implies (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))
    (s14-progress-domain (list 1 0 pc 3 i j k ell pos limit)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain car-cons cdr-cons (:e unsigned-byte-p) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-noniterative-opcode-excludes-both-engine-selects
  (implies (not (member-equal code '(9 11)))
    (and (not (equal code (s03-iterative-opcode :root)))
         (not (equal code (s03-iterative-opcode :divider)))
         (implies (not (equal code 2)) (not (member-equal code '(2 9 11))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (cursor '(list 1 0 pc 2 i j k ell pos limit))
       (after '(list 1 0 pc 3 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (engine `(if (equal ,code 11) :root :divider))
       (other `(if (equal ,engine :root) :divider :root))
       (idle `(s03-iterative-engine-saved ,engine prior))
       (words `(s03-sampled-iterative-operand-words (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (x `(car ,words))
       (d `(cadr ,words))
       (next-reference `(mv-nth 0 (acl2::ts-cycle pin edge ,rom sampled)))
       (cache `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (greedy-next `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (released
        `((s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0)
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (implies ,iterative
            (and (s03-iterative-slot-operand-domain-p ,engine ,x ,d)
                 (s03-iterative-clock-issue-operands-match-p ,engine 2 ,pre ,x ,d)))
          (implies (equal ,code 2)
            (and (equal (s03-head-contact "exp_valid" ,pre) 1)
                 (equal (s03-head-contact "exp_fault" ,pre) 0)
                 (equal (s03-head-contact "exp_range" ,pre) 0)))))
       (memory
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (equal (car (s03-service-sampler-state prior)) 0)))
       (faults `(equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0)))
       (engines
        `(if ,iterative
             (and (equal (s03-iterative-engine-saved ,engine ,next)
                         (s03-iterative-slot-registers ,engine 3 ,x ,d ,idle))
                  (equal (s03-iterative-engine-saved ,other ,next)
                         (s03-iterative-engine-saved ,other prior)))
           (and (equal (s03-iterative-engine-saved :divider ,next) (s03-iterative-engine-saved :divider prior))
                (equal (s03-iterative-engine-saved :root ,next) (s03-iterative-engine-saved :root prior)))))
       (cursor-next `((equal (s03-pre-head-saved-cursor ,next) ,after) (s14-progress-domain ,after))))
    `(progn
       (local (defthmd s03-a-released-iterative-issue-enters-the-correct-hold-state
         (implies (and ,@released ,iterative)
           (and ,faults ,engines ,@cursor-next))
         :hints (("Goal"
                  :cases ((equal ,code 11))
                  :use ((:instance s03-the-iterative-engine-uses-its-idle-layout-before-the-issue-edge
                                   (engine ,engine) (x ,x) (d ,d) (idle ,idle))
                        (:instance s03-a-released-iterative-clock-advances-the-selected-engine-and-holds-the-other-idle-engine
                                   (pins pin) (common ,common) (engine ,engine) (age 2)
                                   (x ,x) (d ,d) (idle ,idle)))
                  :in-theory (union-theories '(s03-iterative-opcode member-equal (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-released-noniterative-issue-has-quiet-faults-and-preserves-idle-engines
         (implies (and ,@released (not ,iterative))
           (and ,faults ,engines))
         :hints (("Goal"
                  :cases ((equal ,code 2))
                  :use ((:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                                   (common ,common) (age 2))
                        (:instance s03-the-measured-exponential-issue-with-a-good-response-cannot-raise-a-core-fault
                                   (env ,env))
                        (:instance stories260k-fit03-a-fast-opcode-other-than-the-exponential-lut-cannot-raise-an-engine-fault
                                   (env ,env))
                        (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                                   (common ,common) (age 2) (engine :root))
                        (:instance s03-an-idle-iterative-engine-unselected-by-the-decoder-holds-on-a-released-pre-head-clock
                                   (common ,common) (age 2) (engine :divider))
                        (:instance s03-a-noniterative-opcode-excludes-both-engine-selects (code ,code)))
                  :in-theory (union-theories '((:e s03-iterative-opcode) (:e member-equal) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-fault-free-noniterative-issue-advances-to-the-first-hold-cursor
         (implies (and ,@released (not ,iterative) ,faults)
           (and ,@cursor-next))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                                   (pins pin) (common ,common))
                        (:instance s03-the-noniterative-controller-row-before-retirement-increments-only-the-cursor-age (age 2))
                        s03-a-valid-issue-cursor-also-admits-its-first-hold-age
                        (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(car-cons cdr-cons (:e bitp) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-matched-issue-is-never-a-reference-retirement
         (implies (and (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                       (equal (s03-pre-head-saved-cursor prior) ,cursor)
                       (consp (acl2::tp-get :plan sampled)) (< pc 98))
           (not (acl2::s03-reference-clock-retires-instruction-p ,rom sampled)))
         :hints (("Goal"
                  :use ((:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree (rom ,rom) (age 2)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-fault-free-physical-issue-preserves-the-reference-transaction-and-memory
         (implies (and ,@released ,@memory ,faults)
           (and (s03-sampled-pre-head-memory-matches-p ,next ,rom ,next-reference ,greedy-next tail
                                                      (car ,cache) (cadr ,cache) marks)
                (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,next-reference) marks)
                (equal (acl2::tp-get :age ,next-reference) 3)
                (equal (acl2::tp-get :plan ,next-reference) (acl2::tp-get :plan sampled))
                (equal (acl2::s03-sampled-decoded-transaction ,rom ,next-reference)
                       (acl2::s03-sampled-decoded-transaction ,rom sampled))
                (not (acl2::tp-get :tx ,next-reference))
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-service-clock-with-correct-retirement-preserves-the-sampled-memory-invariant
                                   (pins pin) (age 2))
                        s03-a-matched-issue-is-never-a-reference-retirement
                        (:instance stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
                                   (rom ,rom) (age 2))
                        (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                                   (pins pin) (common ,common) (age 2))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-issue-leaves-the-exact-hold-cursor-engines-and-service-memory
         (implies (and ,@released ,@memory)
           (and ,@cursor-next ,engines
                (s03-sampled-pre-head-memory-matches-p ,next ,rom ,next-reference ,greedy-next tail
                                                      (car ,cache) (cadr ,cache) marks)
                (s03-all-marked-scalars-agree-p ,next (acl2::tp-get :ram ,next-reference) marks)
                (equal (acl2::tp-get :age ,next-reference) 3)
                (equal (acl2::tp-get :plan ,next-reference) (acl2::tp-get :plan sampled))
                (equal (acl2::s03-sampled-decoded-transaction ,rom ,next-reference)
                       (acl2::s03-sampled-decoded-transaction ,rom sampled))
                (not (acl2::tp-get :tx ,next-reference))
                (equal (s03-service-sampler-state ,next) (s03-service-sampler-state prior))))
         :hints (("Goal"
                  :use (s03-a-released-iterative-issue-enters-the-correct-hold-state
                        s03-a-released-noniterative-issue-has-quiet-faults-and-preserves-idle-engines
                        s03-a-fault-free-noniterative-issue-advances-to-the-first-hold-cursor
                        s03-the-fault-free-physical-issue-preserves-the-reference-transaction-and-memory)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
