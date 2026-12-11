(in-package "SV")
(include-book "source-sampled-pre-head-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-intake-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-exponential-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-working-plan-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tape '(acl2::tp-get :tape reference))
       (cache '(nfix (acl2::tp-get :cached reference)))
       (greedy `(acl2::m5d-start-engine (acl2::tp-plan ,cache (- (len ,tape) ,cache)) edge ,ref))
       (tail `(acl2::s03-reference-greedy-tail ,cache ,tape))
       (shadow `(acl2::m5d-prefix-ram ,rom (take ,cache ,tape)))
       (pre '(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
              (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (frame `(list ,next (1+ edge) (mv-nth 2 ,obs) ,ref ,greedy ,shadow acl2::*m5d-head-writes* ,tx))
       (base `((s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin)) (natp edge)
               (acl2::s03-sampled-reference-receives-step-p reference)
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
               (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
               (acl2::m5dp-token-list-p ,tape)
               (s03-saved-exponential-response-is-safe-p prior))))
    `(progn
       (local (defthmd s03-an-accepted-source-step-keeps-a-typed-tape-and-starts-a-proper-plan
         (implies (and ,@base)
           (and (true-listp (acl2::tp-get :plan ,ref))
                (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))))
         :hints (("Goal"
                  :use ((:instance acl2::s03-an-accepted-reference-step-sets-the-working-owner-and-opens-the-first-instruction
                                   (acl2::pin pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference))
                        (:instance acl2::s03-a-new-sampled-plan-is-a-proper-list
                                   (acl2::start (acl2::tp-get :cached reference)) (acl2::tape ,tape)))
                  :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                               (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-accepted-step-establishes-all-invariants-for-the-first-arithmetic-slot
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost ,rom reference)
                (s03-related-pre-head-slot-entry-p ,frame ,tail nil)))
         :hints (("Goal"
                  :use (stories260k-fit03-an-accepted-step-matches-the-launch-record-and-enters-the-first-related-intake-frame
                        stories260k-fit03-a-related-step-launch-preserves-the-safe-exponential-response-in-the-actual-rtl-successor
                        s03-an-accepted-source-step-keeps-a-typed-tape-and-starts-a-proper-plan
                        (:instance acl2::stories260k-fit03-reference-step-uses-the-greedy-plan-up-to-its-selection-blocks
                                   (acl2::start ,cache) (acl2::tape ,tape))
                        (:instance acl2::s03-an-empty-scratch-mask-marks-no-normalization-lane
                                   (acl2::dirty acl2::*m5d-head-writes*)))
                  :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                               s03-matched-pre-issue-intake-frame-p s03-sampled-pre-head-memory-matches-p
                                               s03-sampled-source-cursor-aligned-p
                                               s03-arithmetic-frame-has-the-related-normalization-cache-p
                                               car-cons cdr-cons (:e subsetp-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
