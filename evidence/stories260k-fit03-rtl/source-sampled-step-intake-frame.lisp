(in-package "SV")
(include-book "source-sampled-step-working-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-engine-words"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-accepted-launch-vector-gives-the-idle-engine-control-ports
  (implies (s03-idle-core-accepts-the-measured-launch-p pre)
    (and (equal (s03-head-contact "rst_n" pre) 1)
         (equal (s03-head-contact "cancel" pre) 0)
         (equal (s03-head-contact "busy" pre) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-idle-core-accepts-the-measured-launch-p s03-head-contact
                                        s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e s260-child-paths) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-working-command-frame-only-uses-the-first-four-fields
  (equal (s03-working-hold-command-frame-p (list source edge ghost sampled greedy shadow dirty tx))
         (s03-working-hold-command-frame-p (list source edge ghost sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-working-hold-command-frame-p car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs)) (owner `(mv-nth 2 ,obs))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tape '(acl2::tp-get :tape reference))
       (cache '(nfix (acl2::tp-get :cached reference)))
       (greedy `(acl2::m5d-start-engine (acl2::tp-plan ,cache (- (len ,tape) ,cache)) edge ,ref))
       (tail `(acl2::s03-reference-greedy-tail ,cache ,tape))
       (shadow `(acl2::m5d-prefix-ram ,rom (take ,cache ,tape)))
       (first `(list 1 0 0 0 0 0 0 0 ,cache (1- (len ,tape))))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
              (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (frame `(list ,next (1+ edge) ,owner ,ref ,greedy ,shadow acl2::*m5d-head-writes* ,tx))
       (base `((s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin)) (natp edge)
               (acl2::s03-sampled-reference-receives-step-p reference)
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
               (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior)))))
    `(progn
       (local (defthmd s03-an-accepted-step-retains-the-typed-idle-engine-words-in-the-observed-successor
         (implies (and ,@base)
           (and (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,next))
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,next))))
         :hints (("Goal"
                  :use (s03-the-related-accepted-step-derives-the-actual-physical-launch-pins
                        (:instance s03-the-accepted-launch-vector-gives-the-idle-engine-control-ports (pre ,pre))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                        (:instance stories260k-fit03-a-released-uncancelled-idle-core-preserves-every-typed-divider-and-root-word
                                   (pins pin) (common ,common) (engine :root))
                        (:instance stories260k-fit03-a-released-uncancelled-idle-core-preserves-every-typed-divider-and-root-word
                                   (pins pin) (common ,common) (engine :divider)))
                  :in-theory (union-theories '(s03-trained-work-edge (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-accepted-step-matches-the-launch-record-and-enters-the-first-related-intake-frame
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost ,rom reference)
                (s03-matched-pre-issue-intake-frame-p ,frame ,first ,tail nil)
                (s03-working-hold-command-frame-p ,frame)))
         :hints (("Goal"
                  :use (s03-an-accepted-step-retains-the-typed-idle-engine-words-in-the-observed-successor
                        stories260k-fit03-a-related-accepted-step-matches-the-launch-clock-and-starts-at-the-first-scheduled-instruction
                        stories260k-fit03-an-accepted-step-establishes-the-complete-saved-working-command-relation
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (sampled reference))
                        (:instance stories260k-fit03-a-new-plan-needs-no-agreement-of-old-named-scalar-words
                                   (saved ,next) (ram (acl2::tp-get :ram ,ref))))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p
                                               s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                               s03-a-working-command-frame-only-uses-the-first-four-fields
                                               nth car-cons cdr-cons (:e natp) (:e <) (:e equal) (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
