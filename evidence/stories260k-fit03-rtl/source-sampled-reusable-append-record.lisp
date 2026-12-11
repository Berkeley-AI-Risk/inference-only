(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-setting-an-append-reply-field-introduces-its-exact-reference-pair
  (equal (assoc-equal key (acl2::tp-set field value s))
         (if (equal key field) (cons field value) (assoc-equal key s)))
  :hints (("Goal" :induct (acl2::put-assoc-equal field value s)
           :in-theory (enable acl2::tp-set acl2::put-assoc-equal assoc-equal)))))

(defthmd s03-a-legal-reference-append-reply-has-the-current-receiver-and-an-explicit-empty-parser
  (let ((after (mv-nth 0 (acl2::ts-cycle pins edge rom reference))))
    (implies (and (equal (car pins) 1) (acl2::s03-sampled-reference-append-token reference)
                  (< (len (acl2::tp-get :tape reference)) 128)
                  (not (acl2::tp-get :tx reference)) (not (acl2::tp-get :plan reference))
                  (not (acl2::tp-get :phase reference)))
      (and (assoc-equal :rx after) (assoc-equal :partial after)
           (not (acl2::tp-get :partial after)) (equal (acl2::tp-get :wait after) 0))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-released-idle-reference-append-writes-exactly-one-token-and-starts-the-acknowledgment
                            (acl2::sampled reference) (acl2::edge edge) (acl2::pins pins) (acl2::rom rom)))
           :in-theory (union-theories '(acl2::tp-reply acl2::ts-update acl2::tp-get
                                        s03-setting-an-append-reply-field-introduces-its-exact-reference-pair
                                        mv-nth car-cons cdr-cons (:e equal) (:e endp) (:e zp) (:e assoc-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (src `(mv-nth 0 ,clock)) (ref `(mv-nth 0 ,cycle))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (physical-wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre)))))
    `(defthmd stories260k-fit03-the-actual-legal-append-from-a-reusable-state-matches-and-keeps-the-command-fields-related
       (implies (and (equal (car pins) 1) (bitp (cadr pins))
                     (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
                     (not (acl2::tp-get :tx reference)) (acl2::s03-sampled-reference-append-token reference)
                     (< (len (acl2::tp-get :tape reference)) 128))
         (and (s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost rom reference)
              (s03-service-command-state-matches-reference-p ,src ,ref)
              (s03-saved-parser-fields-defined-p ,src)
              (s03-saved-transmit-state-matches-reference-p ,src ,after (acl2::tp-get :tx ,ref))))
       :hints (("Goal"
                :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                      (:instance s03-an-accepted-reference-append-establishes-the-next-saved-service-command-relation
                                 (sampled reference) (winner 0) (physical-wait ,physical-wait))
                      (:instance stories260k-fit03-the-decoded-physical-append-matches-the-reference-tape-write-and-uart-reply
                                 (sampled reference) (winner 0) (physical-wait ,physical-wait))
                      s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                :expand ((s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost rom reference)
                         (:free (source at owner after-reference)
                            (s03-source-and-reference-clocks-agree-p nil source at owner rom after-reference)))
                :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                             s03-trained-work-edge car-cons cdr-cons (:e endp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
