(in-package "SV")
(include-book "source-sampled-clear-parks-engines"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reentry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reply-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-reply-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-clear-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-related-active-clear-entry-p (source reference cursor)
  (and (s03-service-command-state-matches-reference-p source reference)
       (s03-saved-parser-fields-defined-p source)
       (s03-saved-transmit-state-matches-reference-p source cursor nil)
       (not (acl2::tp-get :tx reference))
       (acl2::s03-reference-settings-deadline-p reference)
       (<= (len (acl2::tp-get :tape reference)) 128)
       (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))
       (bitp (car (s03-pre-head-saved-cursor source)))
       (unsigned-byte-p 4 (car (s03-service-sampler-state source)))))

(local (defthmd s03-normalizing-a-cleared-wait-field-preserves-the-other-reference-fields
  (equal (acl2::tp-get key (acl2::tp-set field value reference))
         (if (equal key field) value (acl2::tp-get key reference)))
  :hints (("Goal" :induct (acl2::put-assoc-equal field value reference)
           :in-theory (enable acl2::tp-get acl2::tp-set acl2::put-assoc-equal acl2::assoc-equal)))))

(local (defthmd s03-normalizing-an-empty-wait-field-preserves-the-source-command-and-ready-cache
  (let ((normalized (acl2::tp-set :wait 0 reference)))
    (implies (equal (nfix (acl2::tp-get :wait reference)) 0)
      (and (equal (s03-service-command-state-matches-reference-p source normalized)
                  (s03-service-command-state-matches-reference-p source reference))
           (equal (s03-sampled-ready-cache-state-p source normalized rom)
                  (s03-sampled-ready-cache-state-p source reference rom)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        s03-sampled-ready-cache-state-p acl2::m5d-idle-numerical-p
                                        s03-normalizing-a-cleared-wait-field-preserves-the-other-reference-fields
                                        (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-two-copies-of-the-reference-initial-generator-form-a-defined-seed-tuple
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
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-trained-work-edge prior pin)))
       (work-after `(mv-nth 0 (s03-work-edge ,env)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (source `(mv-nth 0 ,obs)) (owner `(mv-nth 2 ,obs))
       (cycle '(acl2::ts-cycle pin edge rom reference))
       (ref `(mv-nth 0 ,cycle)) (normalized `(acl2::tp-set :wait 0 ,ref))
       (after-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                        (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base '((s03-related-active-clear-entry-p prior reference cursor)
               (equal (car pin) 1) (bitp (cadr pin))
               (acl2::s03-sampled-reference-receives-clear-p reference)))
       (entry `(s03-related-parked-reply-state-p ,source ,owner ,normalized ,after-cursor rom)))
    `(progn
       (local (defthmd s03-the-cancelled-source-observer-saves-defined-parser-words-and-parks-all-three-engines
         (implies (and ,@base)
           (and (s03-physical-core-engines-are-parked-p ,source)
                (s03-typed-sampler-registers-p (s03-service-sampler-state ,source))
                (s03-saved-parser-fields-defined-p ,source)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                        stories260k-fit03-a-related-clear-edge-leaves-all-saved-parser-fields-defined-for-the-reply
                        (:instance stories260k-fit03-an-accepted-physical-clear-parks-the-three-actual-saved-busy-registers (env ,env))
                        (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env ,work-after))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                  :in-theory (union-theories '(s03-related-active-clear-entry-p s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-clear-edge-matches-the-record-and-preserves-the-cleared-command-and-cache
         (implies (and ,@base)
           (and (s03-sampled-clock-record-agrees-p rom (mv-nth 1 ,obs) ,ref (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
                (not ,owner)
                (equal (car (s03-service-sampler-state ,source)) 0)
                (s03-service-command-state-matches-reference-p ,source ,ref)
                (s03-sampled-ready-cache-state-p ,source ,ref rom)
                (s03-saved-transmit-state-matches-reference-p ,source ,after-cursor (acl2::tp-get :tx ,ref))))
         :hints (("Goal"
                  :use (stories260k-fit03-a-related-clear-clock-derives-the-physical-header-with-completion-suppressed
                        (:instance stories260k-fit03-clear-reestablishes-the-cold-cache-invariant-from-an-arbitrary-running-core
                                   (pins pin) (sampled reference) (winner 0)
                                   (physical-wait (nth 5 (s03-saved-parser-and-counters prior)))
                                   (length (len (acl2::tp-get :tape reference)))
                                   (core-busy (car (s03-pre-head-saved-cursor prior)))
                                   (sampler-busy (if (equal (car (s03-service-sampler-state prior)) 0) 0 1))))
                  :in-theory (union-theories '(s03-related-active-clear-entry-p s03-trained-work-edge
                                               s03-sampled-ready-cache-state-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-actual-reference-clear-reply-fields-establish-the-defined-saved-seed-tuple
         (implies (and ,@base (s03-service-command-state-matches-reference-p ,source ,ref))
           (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,source)))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
                                   (acl2::pin pin) (acl2::edge edge) (acl2::rom rom) (acl2::s reference))
                        (:instance s03-two-copies-of-the-reference-initial-generator-form-a-defined-seed-tuple
                                   (seed (acl2::tp-get :seed reference))))
                  :in-theory (union-theories '(s03-related-active-clear-entry-p s03-service-command-state-matches-reference-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-active-clear-matches-the-record-and-enters-the-parked-reply-relation
         (implies (and ,@base)
           (and (s03-sampled-clock-record-agrees-p rom (mv-nth 1 ,obs) ,ref (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
                ,entry
                (assoc-equal :rx ,ref) (assoc-equal :partial ,ref) (equal (nfix (acl2::tp-get :wait ,ref)) 0)))
         :hints (("Goal"
                  :use (s03-the-cancelled-source-observer-saves-defined-parser-words-and-parks-all-three-engines
                        s03-the-related-clear-edge-matches-the-record-and-preserves-the-cleared-command-and-cache
                        s03-the-actual-reference-clear-reply-fields-establish-the-defined-saved-seed-tuple
                        (:instance acl2::s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
                                   (acl2::pin pin) (acl2::edge edge) (acl2::rom rom) (acl2::s reference))
                        (:instance s03-normalizing-an-empty-wait-field-preserves-the-source-command-and-ready-cache
                                   (source ,source) (reference ,ref)))
                  :in-theory (union-theories '(s03-related-active-clear-entry-p s03-related-parked-reply-state-p
                                               s03-sampled-parked-command-state-p
                                               s03-normalizing-a-cleared-wait-field-preserves-the-other-reference-fields
                                               (:e car) (:e cdr) (:e len) (:e unsigned-byte-p) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
