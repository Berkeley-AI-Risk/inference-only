(in-package "SV")
(include-book "source-sampled-pre-head-service-issue-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issue-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-age-two"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-opcode-two-is-only-at-the-two-exponential-sites
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (< pc 98)
                (equal (car (s14-progress-decode pc pos)) 2))
    (member-equal pc '(48 76)))
  :rule-classes nil))

(local (defthmd s03-a-valid-issue-cursor-uses-exponential-only-at-the-two-request-sites
  (implies (and (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
                (< pc 98) (equal (car (s14-progress-decode pc pos)) 2))
    (member-equal pc '(48 76)))
  :hints (("Goal"
           :use (s03-opcode-two-is-only-at-the-two-exponential-sites
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 i j k ell pos limit))))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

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
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (engine `(if (equal ,code 11) :root :divider))
       (engine-words `(s03-sampled-iterative-operand-words ,tx))
       (x `(car ,engine-words))
       (d `(cadr ,engine-words))
       (idle `(s03-iterative-engine-saved ,engine prior))
       (greedy-issue `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-wait)))
       (cache-issue `(acl2::m5d-cache-shadow-step ,rom ,greedy-wait (car ,cache-wait) (cadr ,cache-wait)))
       (issue-after '(list 1 0 pc 3 i j k ell pos limit))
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
       (wait-related
        `((s03-sampled-pre-head-memory-matches-p ,fetched ,rom ,ref-fetch ,greedy-fetch tail
                                                 (car ,cache-fetch) (cadr ,cache-fetch) marks)
          (equal (s03-pre-head-saved-cursor ,fetched) (list 1 0 pc 1 i j k ell pos limit))
          (equal (acl2::tp-get :plan ,ref-fetch) (acl2::tp-get :plan sampled))
          (not (acl2::tp-get :tx ,ref-fetch))
          (s03-all-marked-scalars-agree-p ,fetched (acl2::tp-get :ram ,ref-fetch) marks)))
       (active
        `((equal (s03-pre-head-saved-cursor ,waited) (list 1 0 pc 2 i j k ell pos limit))
          (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))
          (s03-sampled-pre-head-memory-matches-p ,waited ,rom ,ref-wait ,greedy-wait tail
                                                (car ,cache-wait) (cadr ,cache-wait) marks)
          (equal (s03-service-sampler-state ,waited) (s03-service-sampler-state prior))
          (equal (s03-iterative-engine-saved :divider ,waited) (s03-iterative-engine-saved :divider prior))
          (equal (s03-iterative-engine-saved :root ,waited) (s03-iterative-engine-saved :root prior))
          (equal (acl2::tp-get :plan ,ref-wait) (acl2::tp-get :plan sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-wait) ,tx)
          (equal (car ,wait-ghost) (acl2::tp-get :owner ,ref-wait))
          (s14-rxp (s03-receiver-state ,waited))
          (equal (s14-rx-decode (s03-receiver-state ,waited)) (acl2::tp-get :rx ,ref-wait))
          (not (acl2::tp-get :tx ,ref-wait))
          (equal (s03-head-contact "cancel" ,wait) 0)))
       (issue-physical
        `((equal (s03-head-contact "cancel" ,issue) 0)
          (implies ,iterative (and ,@engine-inputs))
          (implies (equal ,code 2)
            (and (equal (s03-head-contact "exp_valid" ,issue) 1)
                 (equal (s03-head-contact "exp_fault" ,issue) 0)
                 (equal (s03-head-contact "exp_range" ,issue) 0)))))
       (working-after
        `((equal (s03-pre-head-saved-cursor ,issued) ,issue-after)
          (s14-progress-domain ,issue-after)
          (s03-sampled-pre-head-memory-matches-p ,issued ,rom ,ref-issue ,greedy-issue tail
                                                 (car ,cache-issue) (cadr ,cache-issue) marks)
          (s03-all-marked-scalars-agree-p ,issued (acl2::tp-get :ram ,ref-issue) marks)
          (equal (acl2::tp-get :age ,ref-issue) 3)
          (equal (acl2::tp-get :plan ,ref-issue) (acl2::tp-get :plan sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-issue) ,tx)
          (not (acl2::tp-get :tx ,ref-issue))
          (equal (s03-service-sampler-state ,issued) (s03-service-sampler-state prior))
          (equal (car (mv-nth 2 ,third)) (acl2::tp-get :owner ,ref-issue))
          (if ,iterative
              (and (s03-typed-idle-engine-p ,engine ,idle)
                   (s03-iterative-slot-operand-domain-p ,engine ,x ,d)
                   (equal (s03-iterative-engine-saved ,engine ,issued) (s03-iterative-slot-registers ,engine 3 ,x ,d ,idle))
                   (s03-typed-idle-engine-p (if (equal ,engine :root) :divider :root)
                     (s03-iterative-engine-saved (if (equal ,engine :root) :divider :root) ,issued)))
            (and (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,issued))
                 (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,issued))))))
       (preconditions
        `(,@prefix ,@issue-boundary
          (implies (member-equal pc '(48 76)) (s03-exponential-response-safe-p ,fetch)))))
    `(progn
       (local (defthmd s03-the-first-intake-clock-advances-the-matched-memory-and-marked-scalars
         (implies (and ,@prefix) (and ,@wait-related))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-intake-service-clock-retains-the-current-transaction-and-working-state
                                   (pin fetch-pin) (age 0) (physical-wait fetch-physical-wait) (winner fetch-winner))
                        (:instance stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
                                   (rom ,rom) (pin fetch-pin) (age 0))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins fetch-pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p
                                               (:e natp) (:e <) (:e equal) (:e member-equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-two-intake-clocks-establish-the-related-issue-core
         (implies (and ,@prefix) (and ,@active))
         :hints (("Goal"
                  :use (stories260k-fit03-two-released-intake-service-clocks-match-and-reach-the-complete-issue-history)
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-actual-released-wait-clock-carries-marked-scalars-to-issue
         (implies (and ,@prefix ,@wait-related (equal (s03-head-contact "cancel" ,wait) 0))
           (s03-all-marked-scalars-agree-p ,waited (acl2::tp-get :ram ,ref-wait) marks))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
                                   (rom ,rom) (prior ,fetched) (pin wait-pin) (edge (+ 1 edge)) (sampled ,ref-fetch)
                                   (greedy ,greedy-fetch) (shadow (car ,cache-fetch)) (dirty (cadr ,cache-fetch)) (age 1)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p
                                               (:e natp) (:e <) (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-released-issue-clock-measures-its-iterative-inputs-and-healthy-exponential-response
         (implies (and ,@preconditions ,@active)
           (and ,@issue-physical))
         :hints (("Goal"
                  :use (stories260k-fit03-the-released-iterative-issue-drives-the-exact-sampled-engine-operands
                        s03-a-valid-issue-cursor-uses-exponential-only-at-the-two-request-sites
                        (:instance s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                                   (request-pin wait-pin))
                        (:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (prior ,waited) (pins issue-pin) (common ,common) (sampled ,ref-wait)
                                   (physical-wait issue-physical-wait) (winner issue-winner)
                                   (core-busy 1) (sampler-busy 0) (done 0)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-physical-issue-closes-the-age-three-state-and-request-owner
         (implies (and ,@preconditions ,@active ,@issue-physical
                       (s03-all-marked-scalars-agree-p ,waited (acl2::tp-get :ram ,ref-wait) marks))
           (and ,@working-after))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-issue-leaves-the-exact-hold-cursor-engines-and-service-memory
                                   (prior ,waited) (pin issue-pin) (edge (+ 2 edge)) (sampled ,ref-wait)
                                   (greedy ,greedy-wait) (shadow (car ,cache-wait)) (dirty (cadr ,cache-wait)))
                        (:instance stories260k-fit03-an-uncancelled-working-service-clock-keeps-the-reference-owner
                                   (rom ,rom) (prior ,waited) (pin issue-pin) (edge (+ 2 edge)) (sampled ,ref-wait)
                                   (ghost ,wait-ghost) (age 2)
                                   (physical-wait issue-physical-wait) (winner issue-winner)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-three-released-intake-and-issue-clocks-match-and-establish-the-hold-state
         (implies (and ,@preconditions)
           (and ,ref-fetch-clock ,ref-wait-clock ,@issue-results ,@working-after))
         :hints (("Goal"
                  :use (stories260k-fit03-three-released-service-clocks-match-the-sampled-fetch-wait-and-issue
                        s03-the-first-intake-clock-advances-the-matched-memory-and-marked-scalars
                        s03-the-two-intake-clocks-establish-the-related-issue-core
                        s03-the-actual-released-wait-clock-carries-marked-scalars-to-issue
                        s03-the-released-issue-clock-measures-its-iterative-inputs-and-healthy-exponential-response
                        s03-the-physical-issue-closes-the-age-three-state-and-request-owner)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
