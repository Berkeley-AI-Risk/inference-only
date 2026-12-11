(in-package "SV")
(include-book "source-sampled-pre-head-first-fetch-service-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wait-after-service-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wait-service-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-exact-intake-reads-satisfy-the-reference-read-comparison
  (implies (acl2::tp-v2-read-batch-p effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal" :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-read-batch-p acl2::tp-v2-match-reads)))))

(local (defthmd s03-exact-intake-effects-satisfy-the-reference-effect-comparison
  (acl2::tp-v2-effects-okp effects effects)
  :hints (("Goal"
           :use ((:instance s03-exact-intake-reads-satisfy-the-reference-read-comparison (seen nil)))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp) (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (first '(s03-observe-sampled-source-edge prior fetch-pin edge ghost))
       (fetch-ghost `(mv-nth 2 ,first))
       (second `(s03-observe-sampled-source-edge ,fetched wait-pin (1+ edge) ,fetch-ghost))
       (wait-ghost `(mv-nth 2 ,second))
       (ref-first `(acl2::ts-cycle fetch-pin edge ,rom sampled))
       (ref-fetch `(mv-nth 0 ,ref-first))
       (ref-second `(acl2::ts-cycle wait-pin (1+ edge) ,rom ,ref-fetch))
       (ref-wait `(mv-nth 0 ,ref-second))
       (greedy-fetch `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (greedy-wait `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-fetch)))
       (cache-fetch `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (cache-wait `(acl2::m5d-cache-shadow-step ,rom ,greedy-fetch (car ,cache-fetch) (cadr ,cache-fetch)))
       (fetch-header `(mv-nth 1 (s03-configured-source-edge prior fetch-pin ,common)))
       (wait-header `(mv-nth 1 (s03-configured-source-edge ,fetched wait-pin ,common)))
       (next-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                            (s03-reference-transmit-word (s03-transmit-command ,fetch))))
       (issue-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,fetched) ,next-tx-cursor
                                             (s03-reference-transmit-word (s03-transmit-command ,wait))))
       (boundary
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
       (ref-fetch-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,first) ,ref-fetch
                                                             (mv-nth 1 ,ref-first) (mv-nth 2 ,ref-first)))
       (ref-wait-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,second) ,ref-wait
                                                            (mv-nth 1 ,ref-second) (mv-nth 2 ,ref-second)))
       (full-roles '(cadr (nth pc *s260-mux-roles*)))
       (direct-roles '(s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
       (ref-fetch-args `(s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction ,rom ,ref-fetch)))
       (ref-wait-args `(cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref-wait)))
       (wait-effects `(equal (mv-nth 1 (s03-observed-core-edge ,fetched wait-pin
                                         (car ,fetch-ghost) (cadr ,fetch-ghost)))
                             (mv-nth 1 (acl2::ts-core-clock ,rom ,ref-fetch))))
       (wait-memory `(s03-sampled-pre-head-memory-matches-p ,fetched ,rom ,ref-fetch ,greedy-fetch tail
                                                            (car ,cache-fetch) (cadr ,cache-fetch) marks))
       (wait-cursor '(list 1 0 pc 1 i j k ell pos limit))
       (tx '(acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))
       (issue-working
        `((equal (s03-pre-head-saved-cursor ,waited) (list 1 0 pc 2 i j k ell pos limit))
          (s03-sampled-pre-head-memory-matches-p ,waited ,rom ,ref-wait ,greedy-wait tail
                                                  (car ,cache-wait) (cadr ,cache-wait) marks)
          (equal (s03-service-sampler-state ,waited) (s03-service-sampler-state prior))
          (equal (s03-iterative-engine-saved :divider ,waited) (s03-iterative-engine-saved :divider prior))
          (equal (s03-iterative-engine-saved :root ,waited) (s03-iterative-engine-saved :root prior))
          (equal (acl2::tp-get :plan ,ref-wait) (acl2::tp-get :plan sampled))
          (equal (acl2::tp-get :age ,ref-wait) 2)
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-wait) ,tx)))
       (issue-history
        `(,ref-wait-clock (equal (car ,wait-ghost) (acl2::tp-get :owner ,ref-wait))
          (s03-operand-roles-read-their-numbered-reference-arguments-p
            ,full-roles ,ref-wait-args (cadr ,wait-ghost))))
       (issue-transport
        `((s14-rxp (s03-receiver-state ,waited))
          (equal (s14-rx-decode (s03-receiver-state ,waited)) (acl2::tp-get :rx ,ref-wait))
          (not (acl2::tp-get :tx ,ref-wait))
          (s03-saved-transmit-state-matches-reference-p ,waited ,issue-tx-cursor nil)))
       (boundary-after-first
        `(,wait-memory
          (s14-progress-domain ,wait-cursor) (equal (s03-pre-head-saved-cursor ,fetched) ,wait-cursor)
          (consp (acl2::tp-get :plan ,ref-fetch))
          (equal (acl2::tp-get :plan ,ref-fetch) (acl2::tp-get :plan sampled))
          (equal (acl2::s03-sampled-decoded-transaction ,rom ,ref-fetch) ,tx)
          (equal (s03-service-sampler-state ,fetched) (s03-service-sampler-state prior))
          (equal (s03-iterative-engine-saved :divider ,fetched) (s03-iterative-engine-saved :divider prior))
          (equal (s03-iterative-engine-saved :root ,fetched) (s03-iterative-engine-saved :root prior))
          (equal (car (s03-service-sampler-state ,fetched)) 0)
          (s03-typed-sampler-registers-p (s03-service-sampler-state ,fetched))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,fetched))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,fetched))
          (equal (car ,fetch-ghost) (acl2::tp-get :owner ,ref-fetch))
          (alistp (cadr ,fetch-ghost))
          (s03-operand-roles-read-their-numbered-reference-arguments-p ,direct-roles ,ref-fetch-args (cadr ,fetch-ghost))
          (implies (member-equal pc '(1 48 76))
            (not (assoc-eq (if (equal pc 1) :weights :exp) (cadr ,fetch-ghost))))
          (s14-rxp (s03-receiver-state ,fetched))
          (equal (s14-rx-decode (s03-receiver-state ,fetched)) (acl2::tp-get :rx ,ref-fetch))
          (not (acl2::tp-get :tx ,ref-fetch))
          (s03-saved-transmit-state-matches-reference-p ,fetched ,next-tx-cursor nil))))
    `(progn
       (local (defthmd s03-the-first-fetch-service-establishes-the-source-and-reference-inputs-for-the-wait-clock
         (implies (and ,@boundary)
           (and ,ref-fetch-clock ,@boundary-after-first))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-first-fetch-service-clock-matches-and-saves-the-successor-transaction-operands
                                   (pins fetch-pin) (physical-wait fetch-physical-wait) (winner fetch-winner))
                        (:instance stories260k-fit03-the-released-first-fetch-service-clock-matches-the-reference-record-and-uarts
                                   (pins fetch-pin) (physical-wait fetch-physical-wait) (winner fetch-winner))
                        (:instance stories260k-fit03-a-released-intake-service-clock-retains-the-current-transaction-and-working-state
                                   (pin fetch-pin) (age 0) (physical-wait fetch-physical-wait) (winner fetch-winner))
                        (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                                   (pin fetch-pin) (age 0) (common ,common))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins fetch-pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e binary-+) (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-wait-after-the-first-service-clock-has-its-exact-reference-core-effects
         (implies (and ,@boundary ,@boundary-after-first)
           (and (equal (s03-head-contact "cancel" ,wait) 0) ,wait-effects))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                                   (prior ,fetched) (pins wait-pin) (common ,common) (sampled ,ref-fetch)
                                   (physical-wait wait-physical-wait) (winner wait-winner)
                                   (core-busy 1) (sampler-busy 0) (done 0))
                        (:instance stories260k-fit03-the-wait-after-a-released-service-fetch-matches-the-actual-reference-wait-effect
                                   (earlier-reads (cadr ,fetch-ghost))))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-second-intake-service-clock-supplies-the-complete-issue-history
         (implies (and ,@boundary ,@boundary-after-first ,wait-effects)
           (and ,@issue-history))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-wait-service-clock-matches-and-saves-the-successor-issue-operands
                                   (prior ,fetched) (pin wait-pin) (edge (1+ edge)) (ghost ,fetch-ghost) (sampled ,ref-fetch)
                                   (greedy ,greedy-fetch) (shadow (car ,cache-fetch)) (dirty (cadr ,cache-fetch))
                                   (physical-wait wait-physical-wait) (winner wait-winner) (tx-cursor ,next-tx-cursor)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-second-intake-service-clock-advances-the-related-working-state-to-issue
         (implies (and ,@boundary ,@boundary-after-first)
           (and ,@issue-working))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-intake-service-clock-retains-the-current-transaction-and-working-state
                                   (prior ,fetched) (pin wait-pin) (edge (1+ edge)) (age 1) (sampled ,ref-fetch)
                                   (greedy ,greedy-fetch) (shadow (car ,cache-fetch)) (dirty (cadr ,cache-fetch))
                                   (physical-wait wait-physical-wait) (winner wait-winner)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e binary-+) (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-second-intake-service-clock-keeps-the-uart-ready-for-issue
         (implies (and ,@boundary ,@boundary-after-first ,wait-effects)
           (and ,@issue-transport))
         :hints (("Goal"
                  :use ((:instance s03-exact-intake-effects-satisfy-the-reference-effect-comparison
                                   (effects (mv-nth 1 (acl2::ts-core-clock ,rom ,ref-fetch))))
                        (:instance stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
                                   (prior ,fetched) (pins wait-pin) (edge (1+ edge)) (age 1) (ghost ,fetch-ghost)
                                   (sampled ,ref-fetch) (rom ,rom) (tx-cursor ,next-tx-cursor)
                                   (physical-wait wait-physical-wait) (winner wait-winner))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins wait-pin) (acl2::edge (1+ edge)) (acl2::rom ,rom) (acl2::s ,ref-fetch)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p (:e equal) (:e <)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-two-released-intake-service-clocks-match-and-reach-the-complete-issue-history
         (implies (and ,@boundary)
           (and ,ref-fetch-clock ,@issue-history ,@issue-working ,@issue-transport
                (equal (s03-head-contact "cancel" ,wait) 0)))
         :hints (("Goal"
                  :use (s03-the-first-fetch-service-establishes-the-source-and-reference-inputs-for-the-wait-clock
                        s03-the-wait-after-the-first-service-clock-has-its-exact-reference-core-effects
                        s03-the-second-intake-service-clock-supplies-the-complete-issue-history
                        s03-the-second-intake-service-clock-advances-the-related-working-state-to-issue
                        s03-the-second-intake-service-clock-keeps-the-uart-ready-for-issue)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
