(in-package "SV")
(include-book "source-sampled-pre-head-intake-service-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-issue-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-issue-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-engine-issue-contract"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-observed-issue-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (post `(mv-nth 2 (s03-work-edge ,issue-env)))
       (observed `(mv-nth 0 (s03-core-effect-probe-pair ,issue-env ,issue ,post)))
       (issued `(mv-nth 0 (s03-work-edge ,issue-env)))
       (first '(s03-observe-sampled-source-edge prior fetch-pin edge ghost))
       (fetch-ghost `(mv-nth 2 ,first))
       (second `(s03-observe-sampled-source-edge ,fetched wait-pin (1+ edge) ,fetch-ghost))
       (wait-ghost `(mv-nth 2 ,second))
       (third `(s03-observe-sampled-source-edge ,waited issue-pin (+ 2 edge) ,wait-ghost))
       (ref-first `(acl2::ts-cycle fetch-pin edge ,rom sampled))
       (ref-fetch `(mv-nth 0 ,ref-first))
       (ref-second `(acl2::ts-cycle wait-pin (1+ edge) ,rom ,ref-fetch))
       (ref-wait `(mv-nth 0 ,ref-second))
       (ref-third `(acl2::ts-cycle issue-pin (+ 2 edge) ,rom ,ref-wait))
       (ref-issue `(mv-nth 0 ,ref-third))
       (greedy-fetch `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (greedy-wait `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-fetch)))
       (cache-fetch `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (cache-wait `(acl2::m5d-cache-shadow-step ,rom ,greedy-fetch (car ,cache-fetch) (cadr ,cache-fetch)))
       (fetch-header `(mv-nth 1 (s03-configured-source-edge prior fetch-pin ,common)))
       (wait-header `(mv-nth 1 (s03-configured-source-edge ,fetched wait-pin ,common)))
       (issue-header `(mv-nth 1 (s03-configured-source-edge ,waited issue-pin ,common)))
       (next-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                            (s03-reference-transmit-word (s03-transmit-command ,fetch))))
       (issue-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,fetched) ,next-tx-cursor
                                             (s03-reference-transmit-word (s03-transmit-command ,wait))))
       (after-issue-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,waited) ,issue-tx-cursor
                                                   (s03-reference-transmit-word (s03-transmit-command ,issue))))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (old-op `(car ,tx))
       (old-args `(cadr ,tx))
       (old-words `(take (s260-operation-arity ,old-op) (s260-port-values (s260-operand-outputs) ,observed)))
       (arguments-match `(s03-issued-word-matches-each-reference-argument-p ,old-args ,old-words ,old-op ,observed))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (engine `(if (equal ,code 11) :root :divider))
       (engine-words `(s03-sampled-iterative-operand-words ,tx))
       (x `(car ,engine-words))
       (d `(cadr ,engine-words))
       (idle `(s03-iterative-engine-saved ,engine ,waited))
       (engine-inputs
        `((equal ,code (s03-iterative-opcode ,engine))
          (s03-iterative-slot-operand-domain-p ,engine ,x ,d)
          (s03-iterative-clock-issue-operands-match-p ,engine 2 ,issue ,x ,d)))
       (ref-fetch-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,first) ,ref-fetch
                                                           (mv-nth 1 ,ref-first) (mv-nth 2 ,ref-first)))
       (ref-wait-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,second) ,ref-wait
                                                          (mv-nth 1 ,ref-second) (mv-nth 2 ,ref-second)))
       (ref-issue-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,third) ,ref-issue
                                                           (mv-nth 1 ,ref-third) (mv-nth 2 ,ref-third)))
       (issue-results
        `(,ref-issue-clock (s14-rxp (s03-receiver-state ,issued))
          (equal (s14-rx-decode (s03-receiver-state ,issued)) (acl2::tp-get :rx ,ref-issue))
          (s03-saved-transmit-state-matches-reference-p ,issued ,after-issue-tx-cursor
            (acl2::tp-get :tx ,ref-issue))))
       (prefix
        `((s03-released-direct-fetch-state-p prior fetch-pin sampled greedy tail shadow dirty marks
                                             pc i j k ell pos limit)
          (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (equal (car ghost) (acl2::tp-get :owner sampled))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
          (s03-physical-packet-header-state-p ,fetch-header (acl2::tp-get :partial sampled) fetch-physical-wait
            (len (acl2::tp-get :tape sampled)) 1 0 0 fetch-winner)
          (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
            (equal fetch-physical-wait (acl2::tp-get :wait sampled)))
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,ref-fetch))
          (s03-physical-packet-header-state-p ,wait-header (acl2::tp-get :partial ,ref-fetch) wait-physical-wait
            (len (acl2::tp-get :tape ,ref-fetch)) 1 0 0 wait-winner)
          (implies (equal (cadr (acl2::tp-get :partial ,ref-fetch)) 3)
            (equal wait-physical-wait (acl2::tp-get :wait ,ref-fetch)))))
       (issue-boundary
        `((equal (car issue-pin) 1) (bitp (cadr issue-pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,ref-wait))
          (s03-physical-packet-header-state-p ,issue-header (acl2::tp-get :partial ,ref-wait) issue-physical-wait
            (len (acl2::tp-get :tape ,ref-wait)) 1 0 0 issue-winner)
          (implies (equal (cadr (acl2::tp-get :partial ,ref-wait)) 3)
            (equal issue-physical-wait (acl2::tp-get :wait ,ref-wait)))))
       (active
        `(,ref-fetch-clock ,ref-wait-clock
          (equal (s03-pre-head-saved-cursor ,waited) (list 1 0 pc 2 i j k ell pos limit))
          (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))
          (s03-sampled-pre-head-memory-matches-p ,waited ,rom ,ref-wait ,greedy-wait tail
                                                (car ,cache-wait) (cadr ,cache-wait) marks)
          (equal (s03-service-sampler-state ,waited) (s03-service-sampler-state prior))
          (equal (s03-iterative-engine-saved :divider ,waited) (s03-iterative-engine-saved :divider prior))
          (equal (s03-iterative-engine-saved :root ,waited) (s03-iterative-engine-saved :root prior))
          (equal (acl2::tp-get :plan ,ref-wait) (acl2::tp-get :plan sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-wait) ,tx)
          (equal (car ,wait-ghost) (acl2::tp-get :owner ,ref-wait))
          (s03-operand-roles-read-their-numbered-reference-arguments-p
            (cadr (nth pc *s260-mux-roles*))
            (cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref-wait)) (cadr ,wait-ghost))
          (s14-rxp (s03-receiver-state ,waited))
          (equal (s14-rx-decode (s03-receiver-state ,waited)) (acl2::tp-get :rx ,ref-wait))
          (not (acl2::tp-get :tx ,ref-wait))
          (s03-saved-transmit-state-matches-reference-p ,waited ,issue-tx-cursor nil)
          (equal (s03-head-contact "cancel" ,wait) 0)))
       (preconditions
        `(,@prefix ,@issue-boundary
          (implies (member-equal pc '(48 76)) (s03-exponential-response-safe-p ,fetch)))))
    `(progn
       (local (defthmd s03-the-released-intake-prefix-establishes-the-complete-issue-boundary
         (implies (and ,@prefix) (and ,@active))
         :hints (("Goal"
                  :use (stories260k-fit03-two-released-intake-service-clocks-match-and-reach-the-complete-issue-history)
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-third-released-clock-measures-the-full-reference-operand-list
         (implies (and ,@preconditions ,@active) ,arguments-match)
         :hints (("Goal"
                  :use (stories260k-fit03-every-pre-head-issue-observer-reads-the-complete-sampled-reference-argument-list
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (prior ,waited) (pins issue-pin) (common ,common) (sampled ,ref-wait)
                                   (physical-wait issue-physical-wait) (winner issue-winner)
                                   (core-busy 1) (sampler-busy 0) (done 0)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-third-released-noniterative-clock-matches-the-actual-reference-service-issue
         (implies (and ,@preconditions ,@active ,arguments-match (not ,iterative))
           (and ,@issue-results))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-noniterative-issue-matches-the-sampled-service-record-and-uart
                                   (prior ,waited) (pin issue-pin) (edge (+ 2 edge)) (ghost ,wait-ghost)
                                   (sampled ,ref-wait) (rom ,rom) (greedy ,greedy-wait)
                                   (shadow (car ,cache-wait)) (dirty (cadr ,cache-wait))
                                   (tx-cursor ,issue-tx-cursor)
                                   (physical-wait issue-physical-wait) (winner issue-winner)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-third-released-iterative-clock-measures-both-engine-operands
         (implies (and ,@preconditions ,@active ,iterative)
           (and ,@engine-inputs))
         :hints (("Goal"
                  :use (stories260k-fit03-the-released-iterative-issue-drives-the-exact-sampled-engine-operands
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (prior ,waited) (pins issue-pin) (common ,common) (sampled ,ref-wait)
                                   (physical-wait issue-physical-wait) (winner issue-winner)
                                   (core-busy 1) (sampler-busy 0) (done 0)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-third-released-iterative-clock-matches-the-actual-reference-service-issue
         (implies (and ,@preconditions ,@active ,arguments-match ,iterative ,@engine-inputs)
           (and ,@issue-results))
         :hints (("Goal"
                  :use ((:instance s03-the-iterative-engine-uses-its-idle-layout-before-the-issue-edge
                                   (engine ,engine) (x ,x) (d ,d) (idle ,idle))
                        (:instance stories260k-fit03-an-iterative-issue-matches-the-sampled-service-record-and-uart
                                   (prior ,waited) (pin issue-pin) (edge (+ 2 edge)) (ghost ,wait-ghost)
                                   (sampled ,ref-wait) (rom ,rom) (greedy ,greedy-wait)
                                   (shadow (car ,cache-wait)) (dirty (cadr ,cache-wait))
                                   (tx-cursor ,issue-tx-cursor) (engine ,engine) (x ,x) (d ,d) (idle ,idle)
                                   (physical-wait issue-physical-wait) (winner issue-winner)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p member-eq (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-three-released-service-clocks-match-the-sampled-fetch-wait-and-issue
         (implies (and ,@preconditions)
           (and ,ref-fetch-clock ,ref-wait-clock ,@issue-results))
         :hints (("Goal"
                  :use (s03-the-released-intake-prefix-establishes-the-complete-issue-boundary
                        s03-the-third-released-clock-measures-the-full-reference-operand-list
                        s03-the-third-released-noniterative-clock-matches-the-actual-reference-service-issue
                        s03-the-third-released-iterative-clock-measures-both-engine-operands
                        s03-the-third-released-iterative-clock-matches-the-actual-reference-service-issue)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
