(in-package "SV")
(include-book "source-sampled-reusable-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-phase-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-replacing-the-wait-word-keeps-every-unrelated-reference-value
  (equal (acl2::tp-get field (acl2::tp-set key value reference))
         (if (equal field key) value (acl2::tp-get field reference)))
  :hints (("Goal" :induct (acl2::put-assoc-equal key value reference)
           :in-theory (enable acl2::tp-set acl2::put-assoc-equal acl2::tp-get acl2::assoc-equal)))))

(local (defthmd s03-the-cleared-reference-with-a-normalized-wait-has-the-same-physical-command-and-cache-invariants
  (implies (and (s03-related-parked-reply-state-p source ghost (acl2::tp-set :wait 0 reference) cursor rom)
                (equal (nfix (acl2::tp-get :wait reference)) 0))
    (and (s03-sampled-parked-command-state-p source ghost reference cursor)
         (s03-sampled-ready-cache-state-p source reference rom)
         (not (acl2::tp-get :partial reference))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-parked-reply-state-p s03-sampled-parked-command-state-p
                                        s03-service-command-state-matches-reference-p s03-sampled-ready-cache-state-p
                                        acl2::m5d-idle-numerical-p
                                        s03-replacing-the-wait-word-keeps-every-unrelated-reference-value
                                        (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-an-empty-reference-session-with-a-related-reply-and-safe-core-is-reusable
  (implies (and (s03-sampled-parked-command-state-p source ghost reference cursor)
                (s03-sampled-ready-cache-state-p source reference rom)
                (s03-sampled-parked-core-safety-p source)
                (not (acl2::tp-get :partial reference))
                (equal (nfix (acl2::tp-get :wait reference)) 0)
                (not (acl2::tp-get :tape reference)) (equal (nfix (acl2::tp-get :cached reference)) 0)
                (assoc-equal :rx reference) (assoc-equal :partial reference))
    (s03-reusable-sampled-reply-p source ghost reference cursor rom))
  :hints (("Goal"
           :use ((:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                            (saved source)))
           :in-theory (union-theories '(s03-reusable-sampled-reply-p s03-reusable-sampled-parked-state-p
                                        acl2::s03-reference-settings-deadline-p acl2::s03-sampled-tape-capacity-p
                                        acl2::s03-sampled-tape-has-an-uncached-suffix-p
                                        (:e acl2::m5dp-token-list-p)
                                        (:e len) (:e car) (:e cdr) (:e true-listp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (work `(s03-work-edge (s03-source-edge-environment prior pin ,common)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (pre `(mv-nth 1 ,work)) (after `(mv-nth 0 ,obs)) (owner `(mv-nth 2 ,obs))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                              (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (frame '(list prior edge ghost reference nil nil nil cursor)))
    `(defthmd stories260k-fit03-a-matching-physical-clear-reestablishes-the-reusable-reply-from-the-actual-clock
       (implies (and (equal (car pin) 1)
                     (equal (s260-pin "clear" ,pre) 1)
                     (not (acl2::tp-get :tx reference))
                     (acl2::s03-sampled-reference-receives-clear-p reference)
                     (s03-matched-pre-head-interruption-successor-p ,frame pin))
         (s03-reusable-sampled-reply-p ,after ,owner ,ref ,tx ,rom))
       :hints (("Goal"
                :use ((:instance s03-the-cleared-reference-with-a-normalized-wait-has-the-same-physical-command-and-cache-invariants
                                 (source ,after) (ghost ,owner) (reference ,ref) (cursor ,tx) (rom ,rom))
                      (:instance s03-an-empty-reference-session-with-a-related-reply-and-safe-core-is-reusable
                                 (source ,after) (ghost ,owner) (reference ,ref) (cursor ,tx) (rom ,rom))
                      (:instance acl2::s03-the-reference-clear-reply-has-an-empty-session-and-a-normalizable-wait-word
                                 (acl2::pin pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference))
                      stories260k-fit03-the-released-clear-clock-reestablishes-the-core-safety-needed-for-the-next-request
                      (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                :in-theory (union-theories '(s03-trained-work-edge s03-matched-pre-head-interruption-successor-p
                                             car-cons cdr-cons (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
