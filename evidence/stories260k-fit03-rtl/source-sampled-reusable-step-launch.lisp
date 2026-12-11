(in-package "SV")
(include-book "source-sampled-reusable-parked-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (observed '(s03-observe-sampled-source-edge prior pin edge ghost))
       (source `(mv-nth 0 ,observed))
       (after `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tape '(acl2::tp-get :tape reference)) (cache '(nfix (acl2::tp-get :cached reference)))
       (greedy `(acl2::m5d-start-engine (acl2::tp-plan ,cache (- (len ,tape) ,cache)) edge ,after))
       (tail `(acl2::s03-reference-greedy-tail ,cache ,tape))
       (shadow `(acl2::m5d-prefix-ram ,rom (take ,cache ,tape)))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pin)))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
              (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (frame `(list ,source (1+ edge) (mv-nth 2 ,observed) ,after ,greedy ,shadow acl2::*m5d-head-writes* ,tx))
       (base `((s03-reusable-sampled-parked-state-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin)) (natp edge) (not (acl2::tp-get :tx reference))
               (acl2::s03-sampled-reference-receives-step-p reference) (consp ,tape) (<= (len ,tape) 128))))
    `(defthmd stories260k-fit03-the-actual-accepted-step-from-reusable-service-matches-and-starts-the-arithmetic-history
       (implies (and ,@base)
         (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost ,rom reference)
              (s03-related-pre-head-retirement-boundary-p ,frame ,tail nil)
              (equal (caddr (s03-pre-head-saved-cursor ,source)) 0)
              (s03-saved-exponential-response-is-safe-p ,source)
              (acl2::m5dp-token-list-p (acl2::tp-get :tape ,after))))
       :hints (("Goal"
                :use ((:instance s03-a-reactivated-parked-state-supplies-the-physical-step-arguments (source prior) (rom ,rom))
                      stories260k-fit03-an-accepted-step-establishes-all-invariants-for-the-first-arithmetic-slot
                      stories260k-fit03-a-related-step-launch-preserves-the-safe-exponential-response-in-the-actual-rtl-successor
                      stories260k-fit03-a-related-accepted-step-matches-the-launch-clock-and-starts-at-the-first-scheduled-instruction
                      (:instance acl2::s03-an-accepted-reference-step-sets-the-working-owner-and-opens-the-first-instruction
                                 (acl2::pin pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference)))
                :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-trained-work-edge
                                             s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                             car-cons cdr-cons (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
