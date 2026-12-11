(in-package "SV")
(include-book "source-sampled-reusable-idle-records"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-command-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-dispatch-physical-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-parser-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-tape-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reusable-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-fit03-idle-state-with-valid-capacity-has-both-sized-counter-arguments
  (implies (acl2::s03-sampled-tape-capacity-p reference)
    (and (<= (len (acl2::tp-get :tape reference)) 129)
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))))
  :hints (("Goal" :in-theory (e/d (acl2::s03-sampled-tape-capacity-p unsigned-byte-p integer-range-p)
                                   (acl2::tp-get nfix))))))

(local (defthmd s03-the-next-reference-parser-clock-count-is-natural
  (b* ((prefix (acl2::tp-get :partial reference))
       ((mv & & wait) (acl2::ts-parse (nth 6 (acl2::tp-get :rx reference)) prefix (acl2::tp-get :wait reference))))
    (natp wait))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-parse natp) (acl2::tp-get))
           :do-not-induct t))))

(local (defthmd s03-a-natural-parsed-deadline-is-already-normalized
  (implies (natp deadline) (equal (nfix deadline) deadline))
  :hints (("Goal" :in-theory (enable nfix natp)))))

(local (defthmd s03-an-idle-reference-with-unchanged-computation-fields-retains-its-numerical-invariants
  (implies (and (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
                (equal (acl2::tp-get :tape after) (acl2::tp-get :tape reference))
                (equal (acl2::tp-get :cached after) (acl2::tp-get :cached reference))
                (equal (acl2::tp-get :ram after) (acl2::tp-get :ram reference))
                (not (acl2::tp-get :plan after)) (not (acl2::tp-get :phase after)))
    (and (acl2::m5d-idle-numerical-p after rom)
         (true-listp (acl2::tp-get :tape after)) (acl2::m5dp-token-list-p (acl2::tp-get :tape after))
         (acl2::s03-sampled-tape-capacity-p after) (acl2::s03-sampled-tape-has-an-uncached-suffix-p after)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-ready-cache-state-p
                                        acl2::m5d-idle-numerical-p acl2::s03-sampled-tape-capacity-p
                                        acl2::s03-sampled-tape-has-an-uncached-suffix-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-established-parked-command-fields-form-the-saved-source-state
  (implies (and (not (car ghost)) (not (cadr ghost))
                (not (acl2::tp-get :plan after)) (not (acl2::tp-get :phase after))
                (s03-physical-core-engines-are-parked-p source)
                (s03-typed-sampler-registers-p (s03-service-sampler-state source))
                (equal (car (s03-service-sampler-state source)) 0)
                (s03-service-command-state-matches-reference-p source after) (s03-saved-parser-fields-defined-p source)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator source))
                (s03-saved-transmit-state-matches-reference-p source cursor (acl2::tp-get :tx after)))
    (s03-sampled-parked-command-state-p source ghost after cursor))
  :hints (("Goal" :in-theory (union-theories '(s03-sampled-parked-command-state-p) (theory 'minimal-theory))))))

(local (defthmd s03-a-parked-command-state-has-no-live-reference-plan-or-sampler-phase
  (implies (s03-sampled-parked-command-state-p source ghost reference cursor)
    (and (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))))
  :hints (("Goal" :in-theory (union-theories '(s03-sampled-parked-command-state-p) (theory 'minimal-theory))))))

(make-event
  (b* ((common '(s260-source-configuration))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (source `(mv-nth 0 ,clock)) (after `(mv-nth 0 ,cycle)) (owner `(mv-nth 2 ,clock))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
               (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (actions '(s03-sampled-idle-command-actions reference))
       (base '((equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)))
       (zero-controls (loop$ for path in '("clear" "append_ok" "start") collect `(equal (s260-pin ,path ,pre) 0)))
       (ref-fields `(,@(loop$ for field in '(:tape :cached :ram) collect
                          `(equal (acl2::tp-get ,field ,after) (acl2::tp-get ,field reference)))
                     (not (acl2::tp-get :plan ,after)) (not (acl2::tp-get :phase ,after))))
       (installed `((equal (s03-saved-seed-and-generator ,source)
                           (append (acl2::ts-initial (acl2::tp-get :seed ,after)) (acl2::tp-get :rng ,after)))
                    (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,source))))
       (save-sampler `((s03-typed-sampler-registers-p (s03-service-sampler-state ,source))
                       (equal (car (s03-service-sampler-state ,source)) 0)))
       (uart `(s03-saved-transmit-state-matches-reference-p ,source ,tx (acl2::tp-get :tx ,after)))
       (parked `(s03-reusable-sampled-parked-state-p ,source ,owner ,after ,tx rom))
       (reply `(s03-reusable-sampled-reply-p ,source ,owner ,after ,tx rom)))
    `(progn
       (local (defthmd s03-an-idle-no-write-receiver-clock-matches-the-saved-reference-command-fields
         (implies (and ,@base ,@zero-controls (equal (nth 1 ,actions) 0) ,@ref-fields ,(car installed))
           (and (s03-service-command-state-matches-reference-p ,source ,after)
                (s03-saved-parser-fields-defined-p ,source)))
         :hints (("Goal"
                  :use (s03-a-fit03-idle-state-with-valid-capacity-has-both-sized-counter-arguments
                        s03-the-next-reference-parser-clock-count-is-natural
                        s03-a-released-idle-reference-clock-without-clear-saves-the-exact-receiver-prefix-and-deadline
                        s03-a-related-released-idle-clock-without-an-append-or-clear-keeps-both-tape-counters-and-the-entire-physical-tape
                        (:instance stories260k-fit03-a-released-parked-command-clock-matches-the-parsed-byte-and-keeps-the-saved-parser-defined
                                   (pin pins))
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (common ,common) (sampled reference))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-service-command-state-matches-reference-p s03-trained-work-edge
                                               s03-a-natural-parsed-deadline-is-already-normalized (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd s03-a-matching-idle-receiver-with-unchanged-tape-and-related-sampler-restores-the-reusable-boundary
         (implies (and ,@base ,@zero-controls (equal (nth 1 ,actions) 0) ,@ref-fields ,@installed
                       ,@save-sampler ,uart (s03-settings-byte-list-p (acl2::tp-get :partial reference)))
           (and ,parked (implies (acl2::tp-get :tx ,after) ,reply)))
         :hints (("Goal"
                  :use (s03-an-idle-no-write-receiver-clock-matches-the-saved-reference-command-fields
                        (:instance s03-a-parked-command-state-has-no-live-reference-plan-or-sampler-phase (source prior))
                        s03-a-released-idle-reference-clock-without-clear-saves-the-exact-receiver-prefix-and-deadline
                        s03-a-released-idle-dispatch-without-clear-or-start-keeps-the-core-parked-and-unowned
                        s03-a-released-related-parking-clock-keeps-the-captured-settings-payload-related
                        (:instance s03-an-idle-reference-with-unchanged-computation-fields-retains-its-numerical-invariants (after ,after))
                        (:instance s03-the-established-parked-command-fields-form-the-saved-source-state
                                   (source ,source) (ghost ,owner) (after ,after) (cursor ,tx))
                        (:instance s03-an-idle-dispatch-with-a-preserved-reference-cache-keeps-the-actual-cache-correct (after ,after))
                        (:instance acl2::s03-every-sampled-reference-clock-keeps-the-settings-deadline-in-range
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s reference)))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-reusable-sampled-reply-p
                                               s03-trained-work-edge car-cons cdr-cons (:e nfix) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
