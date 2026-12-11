(in-package "SV")
(include-book "source-sampled-parked-idle-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-memory-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-commit-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-accepted-reference-step-has-a-positive-tape-length
  (implies (consp tape) (< 0 (len tape)))
  :hints (("Goal" :in-theory (enable len)))))

(defund s03-related-step-launch-entry-p (source ghost reference cursor rom)
  (and (s03-sampled-parked-command-state-p source ghost reference cursor)
       (s03-sampled-ready-cache-state-p source reference rom)
       (equal (s03-core-saved-fault source) 0)
       (not (acl2::tp-get :tx reference))
       (acl2::s03-reference-settings-deadline-p reference)
       (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference)
       (consp (acl2::tp-get :tape reference))
       (<= (len (acl2::tp-get :tape reference)) 128)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs)) (after-ghost `(mv-nth 2 ,obs))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (after `(mv-nth 0 ,cycle))
       (tape '(acl2::tp-get :tape reference))
       (first '(nfix (acl2::tp-get :cached reference)))
       (last `(1- (len ,tape)))
       (cursor-after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                        (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (greedy `(acl2::m5d-start-engine (acl2::tp-plan ,first (- (len ,tape) ,first)) edge ,after))
       (tail `(acl2::s03-reference-greedy-tail ,first ,tape))
       (shadow `(acl2::m5d-prefix-ram ,rom (take ,first ,tape)))
       (base `((s03-related-step-launch-entry-p prior ghost reference cursor ,rom)
               (equal (car pin) 1) (bitp (cadr pin))
               (acl2::s03-sampled-reference-receives-step-p reference)))
       (outputs `((s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,obs) ,after (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
                  (equal ,after-ghost (list edge nil))
                  (s03-saved-transmit-state-matches-reference-p ,next ,cursor-after nil)
                  (s03-sampled-pre-head-memory-matches-p ,next ,rom ,after ,greedy ,tail ,shadow acl2::*m5d-head-writes* nil))))
    `(progn
       (local (defthmd s03-a-related-step-launch-installs-the-first-physical-cursor-and-matches-the-reference-record
         (implies (and ,@base)
           (and ,@outputs
                (equal (s03-core-saved-fault prior) 0)
                (s03-idle-core-accepts-the-measured-launch-p ,pre)
                (unsigned-byte-p 7 ,first) (unsigned-byte-p 7 ,last)
                (equal (s03-head-contact "first_pos" ,pre) ,first)
                (equal (s03-head-contact "last_pos" ,pre) ,last)))
         :hints (("Goal"
                  :use (stories260k-fit03-a-released-parked-command-clock-derives-the-actual-idle-parser-header
                        (:instance s03-an-accepted-reference-step-has-a-positive-tape-length (tape ,tape))
                        (:instance s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
                                   (pins pin) (common ,common) (sampled reference) (physical-wait ,wait)
                                   (length (len ,tape)) (winner 0))
                        (:instance s03-the-physical-step-launch-positions-are-the-nonempty-uncached-reference-suffix
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-the-decoded-physical-step-matches-the-reference-launch-record-and-ownership
                                   (pins pin) (rom ,rom) (sampled reference) (physical-wait ,wait) (winner 0))
                        (:instance stories260k-fit03-an-accepted-physical-step-enters-the-memory-invariant-with-the-actual-reference-successor
                                   (pins pin) (rom ,rom) (idle reference) (physical-wait ,wait) (winner 0))
                        (:instance acl2::s03-the-actual-reference-step-successor-is-the-started-engine-with-its-original-tape-and-cache
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled reference))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                  :in-theory (union-theories '(s03-related-step-launch-entry-p s03-sampled-parked-command-state-p
                                               s03-sampled-ready-cache-state-p s03-service-command-state-matches-reference-p
                                               s03-trained-work-edge (:type-prescription len)
                                               (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-accepted-step-matches-the-launch-clock-and-starts-at-the-first-scheduled-instruction
         (implies (and ,@base)
           (and ,@outputs
                (equal (s03-pre-head-saved-cursor ,next) (list 1 0 0 0 0 0 0 0 ,first ,last))))
         :hints (("Goal"
                  :use (s03-a-related-step-launch-installs-the-first-physical-cursor-and-matches-the-reference-record
                        (:instance stories260k-fit03-an-accepted-launch-saves-the-full-working-cursor-at-the-requested-tape-prefix
                                   (pins pin) (common ,common) (first ,first) (lastp ,last))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                  :in-theory (union-theories '(s03-trained-work-edge s03-head-contact (:e svar) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
