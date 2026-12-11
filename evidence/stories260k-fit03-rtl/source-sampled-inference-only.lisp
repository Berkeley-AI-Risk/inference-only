(in-package "SV")
(include-book "source-sampled-finite-history-induction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-ready-idle-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-request-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-next-sampled-history-edge-remains-natural
  (implies (natp edge) (natp (1+ edge)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (pin '(car pins)) (rest '(cdr pins))
       (clock '(list (car pins)))
       (after-step '(s03-finish-accepted-sampled-step pins prior edge ghost reference uart))
       (next-uart `(s03-sampled-interruption-cursor (list prior edge ghost reference nil nil nil uart) ,pin))
       (ready `((consp pins) (acl2::tp-pins-p pins) (natp edge)
                (s03-sampled-continuation-ready-p prior ghost reference uart ,rom)))
       (advance `(s03-ready-history-has-a-progressing-service-prefix-p pins prior edge ghost reference uart ,rom))
       (witness `(s03-every-ready-history-has-a-progressing-service-prefix-p-witness ,rom))
       (instance (loop$ for pair in '((pins . 0) (prior . 1) (edge . 2) (ghost . 3) (reference . 4) (uart . 5))
                    collect (list (car pair) `(mv-nth ,(cdr pair) ,witness)))))
    `(progn
       (local (defthmd s03-a-nonstep-ready-clock-supplies-a-progressing-prefix-of-one-clock
         (implies (and ,@ready (or (equal (car ,pin) 0) (acl2::tp-get :tx reference)
                                   (not (s03-sampled-context-step-p reference))))
           ,advance)
         :hints (("Goal"
                  :use (s03-the-next-sampled-history-edge-remains-natural
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins pins))
                        (:instance stories260k-fit03-any-ready-clock-other-than-a-released-idle-accepted-step-matches-and-leaves-a-ready-service
                                   (pin ,pin) (cursor uart))
                        (:instance s03-a-single-observed-clock-delivers-the-source-reference-owner-and-edge-at-its-exact-successor
                                   (pin ,pin) (source prior) (owner ghost) (rom ,rom))
                        (:instance s03-ready-history-has-a-progressing-service-prefix-p-suff
                                   (used ,clock) (rest ,rest) (next-uart ,next-uart) (rom ,rom)))
                  :in-theory (union-theories '(s03-sampled-service-prefix-p natp binary-append endp car-cons cdr-cons
                                               (:e true-listp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-released-ready-step-supplies-a-progressing-prefix-through-request-execution
         (implies (and ,@ready (equal (caar pins) 1) (not (acl2::tp-get :tx reference)) (s03-sampled-context-step-p reference))
           ,advance)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-accepted-step-matches-its-real-command-through-exhaustion-or-reusable-service
                                   (cursor uart))
                        (:instance s03-ready-history-has-a-progressing-service-prefix-p-suff
                                   (used (mv-nth 0 ,after-step)) (rest (mv-nth 1 ,after-step))
                                   (next-uart (mv-nth 2 ,after-step)) (rom ,rom)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-every-binary-ready-state-of-the-fixed-design-has-a-progressing-matching-prefix
         (implies (and ,@ready) ,advance)
         :hints (("Goal"
                  :cases ((equal (caar pins) 0) (acl2::tp-get :tx reference) (s03-sampled-context-step-p reference))
                  :use (s03-a-nonstep-ready-clock-supplies-a-progressing-prefix-of-one-clock
                        s03-the-released-ready-step-supplies-a-progressing-prefix-through-request-execution)
                  :expand ((acl2::tp-pins-p pins))
                  :in-theory (union-theories '(bitp endp (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-fixed-design-proves-the-progressing-prefix-condition-for-all-ready-states
         (s03-every-ready-history-has-a-progressing-service-prefix-p ,rom)
         :hints (("Goal"
                  :use ((:instance s03-every-binary-ready-state-of-the-fixed-design-has-a-progressing-matching-prefix
                                   ,@instance))
                  :expand ((s03-every-ready-history-has-a-progressing-service-prefix-p ,rom))
                  :in-theory (theory 'minimal-theory)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-finite-binary-pin-history-from-ready-source-rtl-matches-the-seeded-service
         (implies (and (acl2::tp-pins-p pins) (natp edge)
                       (s03-sampled-continuation-ready-p prior ghost reference uart ,rom))
           (s03-source-and-reference-clocks-agree-p pins prior edge ghost ,rom reference))
         :hints (("Goal"
                  :use (s03-the-fixed-design-proves-the-progressing-prefix-condition-for-all-ready-states
                        (:instance s03-a-proved-progressing-service-prefix-at-each-ready-state-yields-all-finite-ready-histories
                                   (limit (len pins)) (rom ,rom))
                        (:instance s03-ready-histories-through-length-agree-p-necc (limit (len pins)) (rom ,rom)))
                  :in-theory (union-theories '(natp (:type-prescription len) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))

(defthm stories260k-fit03-source-rtl-is-inference-only-from-the-first-effective-reset
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (consp pins) (acl2::tp-pins-p pins) (natp edge) (equal (caar pins) 0))
      (acl2::ts-matches pins (s03-observed-sampled-source-trace pins prior edge ghost) edge rom (acl2::ts-reset))))
  :hints (("Goal"
           :use (s03-the-next-sampled-history-edge-remains-natural
                 (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins pins))
                 (:instance s03-a-binary-asserted-reset-restarts-at-an-actual-ready-service-boundary
                            (pin (car pins)) (rom (acl2::stories260k-fixed-rom)) (reference (acl2::ts-reset)))
                 (:instance stories260k-fit03-every-finite-binary-pin-history-from-ready-source-rtl-matches-the-seeded-service
                            (pins (cdr pins)) (edge (1+ edge)) (uart nil)
                            (prior (mv-nth 0 (s03-observe-sampled-source-edge prior (car pins) edge ghost)))
                            (ghost (mv-nth 2 (s03-observe-sampled-source-edge prior (car pins) edge ghost)))
                            (reference (mv-nth 0 (acl2::ts-cycle (car pins) edge (acl2::stories260k-fixed-rom) (acl2::ts-reset)))))
                 (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                            (pin (car pins)) (sampled (acl2::ts-reset)))
                 (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                            (history pins) (rom (acl2::stories260k-fixed-rom)) (reference (acl2::ts-reset))))
           :expand ((s03-source-and-reference-clocks-agree-p pins prior edge ghost (acl2::stories260k-fixed-rom) (acl2::ts-reset)))
           :in-theory (union-theories '(natp nfix endp (:e binary-+) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
