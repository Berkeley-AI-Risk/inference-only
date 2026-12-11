(in-package "SV")
(include-book "source-sampled-reusable-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-empty-wait"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-updating-one-reply-field-preserves-the-other-field-pairs
  (equal (assoc-equal field (acl2::tp-set key value reference))
         (if (equal field key) (cons key value) (assoc-equal field reference)))
  :hints (("Goal" :induct (acl2::put-assoc-equal key value reference)
           :in-theory (enable acl2::tp-set acl2::put-assoc-equal acl2::assoc-equal)))))

(local (defthmd s03-updating-one-reply-field-preserves-the-other-field-values
  (equal (acl2::tp-get field (acl2::tp-set key value reference))
         (if (equal field key) value (acl2::tp-get field reference)))
  :hints (("Goal" :in-theory (enable acl2::tp-get s03-updating-one-reply-field-preserves-the-other-field-pairs)))))

(local (defthmd s03-normalizing-an-empty-physical-replys-wait-keeps-its-reusable-state
  (implies (and (not (acl2::tp-get :partial reference)) (equal (nfix (acl2::tp-get :wait reference)) 0))
    (equal (s03-reusable-sampled-parked-state-p source ghost (acl2::tp-set :wait 0 reference) cursor rom)
           (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                        s03-service-command-state-matches-reference-p s03-sampled-ready-cache-state-p
                                        acl2::m5d-idle-numerical-p s03-saved-settings-payload-matches-reference-p
                                        acl2::s03-reference-settings-deadline-p acl2::s03-sampled-tape-capacity-p
                                        acl2::s03-sampled-tape-has-an-uncached-suffix-p
                                        s03-updating-one-reply-field-preserves-the-other-field-values
                                        (:e nfix) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-released-transmitting-clock-keeps-the-actual-reference-parser-pairs-and-wait-value
  (b* (((mv next & &) (acl2::ts-cycle pins edge rom reference)))
    (implies (and (equal (car pins) 1) (acl2::tp-get :tx reference) (assoc-equal :partial reference))
      (and (assoc-equal :rx next) (assoc-equal :partial next)
           (equal (acl2::tp-get :wait next) (acl2::tp-get :wait reference)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-cycle mv-nth s03-updating-one-reply-field-preserves-the-other-field-pairs
                            s03-updating-one-reply-field-preserves-the-other-field-values)
                           (acl2::tp-set acl2::tp-get acl2::ts-parse acl2::ts-dispatch acl2::tp-tx-advance acl2::tp-rx))
           :do-not-induct t))))

(local (defthmd s03-a-reusable-physical-parked-state-supplies-the-core-parking-fact
  (implies (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)
    (s03-physical-core-engines-are-parked-p source))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-literal-zero-wait-reusable-state-supplies-the-reply-clock-arguments
  (implies (and (s03-reusable-sampled-parked-state-p source ghost reference cursor rom)
                (not (acl2::tp-get :partial reference)) (equal (acl2::tp-get :wait reference) 0))
    (and (s03-sampled-parked-command-state-p source ghost reference cursor)
         (s03-sampled-ready-cache-state-p source reference rom)
         (s03-physical-core-engines-are-parked-p source)
         (s03-sampled-parked-core-safety-p source)
         (<= (len (acl2::tp-get :tape reference)) 129)
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))))
  :hints (("Goal"
           :use (s03-a-reusable-parked-state-with-an-empty-parser-and-wait-is-ready-to-transmit
                 s03-a-reusable-physical-parked-state-supplies-the-core-parking-fact)
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-related-parked-reply-state-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (source `(mv-nth 0 ,clock)) (owner `(mv-nth 2 ,clock)) (record `(mv-nth 1 ,clock))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (ref `(mv-nth 0 ,cycle))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base '((equal (car pins) 1) (bitp (cadr pins)) (acl2::tp-get :tx reference)))
       (match `(s03-sampled-clock-record-agrees-p rom ,record ,ref (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))))
    `(progn
       (local (defthmd s03-the-released-reply-with-literal-zero-wait-matches-and-preserves-the-reusable-state
         (implies (and ,@base (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
                       (not (acl2::tp-get :partial reference)) (equal (acl2::tp-get :wait reference) 0))
           (and ,match (s03-reusable-sampled-parked-state-p ,source ,owner ,ref ,after rom)))
         :hints (("Goal"
                  :use ((:instance s03-a-literal-zero-wait-reusable-state-supplies-the-reply-clock-arguments
                                   (source prior))
                        stories260k-fit03-a-related-released-reply-clock-matches-the-record-and-preserves-the-parked-command-state
                        stories260k-fit03-a-released-related-reply-clock-preserves-the-ready-cache-for-the-next-request
                        stories260k-fit03-the-related-parked-reply-clock-observes-idle-engines-and-disables-all-command-and-write-strobes
                        (:instance stories260k-fit03-a-released-uncancelled-parked-clock-keeps-the-fault-iterative-and-exponential-invariants
                                   (pin pins))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                        (:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                                   (saved ,source) (reference ,ref))
                        ,@(loop$ for field in '(:plan :phase :tape :cached) collect
                           `(:instance s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work (field ,field))))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-trained-work-edge
                                               acl2::s03-reference-settings-deadline-p acl2::s03-sampled-tape-capacity-p
                                               acl2::s03-sampled-tape-has-an-uncached-suffix-p
                                               (:e member-equal) (:e car) (:e cdr) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-binary-released-reply-clock-matches-and-keeps-the-next-command-state-reusable
         (implies (and ,@base (s03-reusable-sampled-reply-p prior ghost reference cursor rom))
           (and ,match (s03-reusable-sampled-reply-p ,source ,owner ,ref ,after rom)))
         :hints (("Goal"
                  :use ((:instance s03-the-released-reply-with-literal-zero-wait-matches-and-preserves-the-reusable-state
                                   (reference (acl2::tp-set :wait 0 reference)))
                        (:instance s03-normalizing-an-empty-physical-replys-wait-keeps-its-reusable-state
                                   (source prior))
                        (:instance s03-normalizing-an-empty-physical-replys-wait-keeps-its-reusable-state
                                   (source ,source) (ghost ,owner) (reference ,ref) (cursor ,after))
                        (:instance acl2::s03-normalizing-the-reference-wait-word-preserves-the-cycle-and-only-normalizes-a-reply-successor
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s reference))
                        s03-a-released-transmitting-clock-keeps-the-actual-reference-parser-pairs-and-wait-value
                        (:instance s03-a-transmitting-reference-clock-advances-only-the-uarts-and-emits-no-work (field :partial)))
                  :in-theory (union-theories '(s03-reusable-sampled-reply-p s03-sampled-clock-record-agrees-p
                                               s03-updating-one-reply-field-preserves-the-other-field-values
                                               mv-nth car-cons cdr-cons (:e member-equal) (:e nfix) (:e zp)
                                               (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
