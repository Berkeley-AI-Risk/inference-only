(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reusable-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-parked-decoder-accepts-clear-exactly-when-the-reference-does
  (equal (nth 1 (s03-sampled-idle-command-actions reference))
         (if (acl2::s03-sampled-reference-receives-clear-p reference) 1 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-idle-command-actions s03-reference-packet-command-effects
                                        acl2::s03-sampled-reference-receives-clear-p acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-pair-of-copies-of-the-initial-generator-is-a-defined-seed-tuple
  (let ((pair (acl2::ts-initial seed)))
    (s03-seed-word-tuple-defined-p (append pair pair)))
  :hints (("Goal"
           :use s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
           :in-theory (union-theories '(s03-seed-word-tuple-defined-p true-listp len binary-append
                                        car-cons cdr-cons (:e endp) (:e binary-+) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (after `(mv-nth 0 ,clock)) (owner `(mv-nth 2 ,clock)) (ref `(mv-nth 0 ,cycle))
       (configured `(s03-configured-source-edge prior pins ,common))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
               (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base '((s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
               (equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (acl2::s03-sampled-reference-receives-clear-p reference)))
       (agree `(s03-sampled-clock-record-agrees-p rom (mv-nth 1 ,clock) ,ref (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))))
    `(progn
       (local (defthmd s03-the-parked-clear-supplies-the-measured-header-and-actual-inactive-completion
         (implies (and ,@base)
           (and (s03-physical-packet-header-state-p (mv-nth 1 ,configured) (acl2::tp-get :partial reference)
                                                   (nth 5 (s03-saved-parser-and-counters prior))
                                                   (len (acl2::tp-get :tape reference)) 0 0 0 0)
                (s03-parser-inputs-defined-at-clock-p (mv-nth 1 ,configured))
                (implies (equal (cadr (acl2::tp-get :partial reference)) 3)
                  (equal (nth 5 (s03-saved-parser-and-counters prior)) (acl2::tp-get :wait reference)))
                (equal (s260-pin "done" ,pre) 0) (equal (s260-pin "clear" ,pre) 1)
                (s03-service-command-state-matches-reference-p prior reference)
                (s03-saved-transmit-state-matches-reference-p prior cursor nil)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        s03-a-parked-decoder-accepts-clear-exactly-when-the-reference-does)
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e endp) (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-measured-parked-clear-establishes-the-raw-command-state-and-the-empty-cache
         (implies (and ,@base)
           (and ,agree
                (s03-sampled-parked-command-state-p ,after ,owner ,ref ,tx)
                (s03-sampled-ready-cache-state-p ,after ,ref rom)
                (s03-sampled-parked-core-safety-p ,after)))
         :hints (("Goal"
                  :use (s03-the-parked-clear-supplies-the-measured-header-and-actual-inactive-completion
                        (:instance stories260k-fit03-clear-reestablishes-the-cold-cache-invariant-from-an-arbitrary-running-core
                                   (sampled reference) (winner 0) (core-busy 0) (sampler-busy 0)
                                   (physical-wait (nth 5 (s03-saved-parser-and-counters prior)))
                                   (length (len (acl2::tp-get :tape reference))))
                        (:instance stories260k-fit03-the-released-clear-clock-reestablishes-the-core-safety-needed-for-the-next-request
                                   (pin pins))
                        (:instance stories260k-fit03-an-accepted-physical-clear-parks-the-three-actual-saved-busy-registers (env ,env))
                        (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                                   (env (mv-nth 0 ,work)))
                        (:instance s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                                   (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                        (:instance acl2::s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
                                   (acl2::pin pins) (acl2::edge edge) (acl2::rom rom) (acl2::s reference))
                        (:instance s03-a-pair-of-copies-of-the-initial-generator-is-a-defined-seed-tuple
                                   (seed (acl2::tp-get :seed reference))))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-sampled-ready-cache-state-p
                                               s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               (:e car) (:e cdr) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-parked-clear-at-any-legal-tape-length-matches-and-starts-a-reusable-reply
         (implies (and ,@base)
           (and ,agree (s03-reusable-sampled-reply-p ,after ,owner ,ref ,tx rom)))
         :hints (("Goal"
                  :use (s03-the-measured-parked-clear-establishes-the-raw-command-state-and-the-empty-cache
                        (:instance s03-an-empty-reference-session-with-a-related-reply-and-safe-core-is-reusable
                                   (source ,after) (ghost ,owner) (reference ,ref) (cursor ,tx))
                        (:instance acl2::s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
                                   (acl2::pin pins) (acl2::edge edge) (acl2::rom rom) (acl2::s reference)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
