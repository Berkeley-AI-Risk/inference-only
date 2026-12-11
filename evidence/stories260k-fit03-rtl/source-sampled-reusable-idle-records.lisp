(in-package "SV")
(include-book "source-sampled-idle-dispatch-selectors"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-reusable-parked-state-keeps-the-typed-receiver-and-the-reference-parser-prefix
  (let ((receiver (s03-receiver-state prior)) (partial (acl2::tp-get :partial reference)))
    (implies (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
      (and (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference))
           (s03-parser-prefix-p partial))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                        s03-service-command-state-matches-reference-p s03-saved-parser-matches-reference-p
                                        s03-parser-prefix-matches-registers-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle '(acl2::ts-cycle pins edge rom reference))
       (source `(mv-nth 0 ,clock)) (after `(mv-nth 0 ,cycle))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (tx `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
              (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (partial '(acl2::tp-get :partial reference))
       (actions '(s03-sampled-idle-command-actions reference))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (base `((equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
               (s03-settings-byte-list-p ,partial)))
       (quiet (loop$ for field in '(1 2 3 4) collect `(equal (nth ,field ,actions) 0)))
       (dispatcher 'stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes)
       (receiver-facts 's03-a-reusable-parked-state-keeps-the-typed-receiver-and-the-reference-parser-prefix)
       (observer 's03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
       (match `(s03-source-and-reference-clocks-agree-p (list pins) prior edge ghost rom reference))
       (expand `(,match (:free (next at owner next-reference)
                       (s03-source-and-reference-clocks-agree-p nil next at owner rom next-reference)))))
    `(progn
       (defthmd stories260k-fit03-the-actual-quiet-idle-dispatch-from-a-reusable-state-matches-its-uart-and-no-work
         (implies (and ,@base ,@quiet)
           (and ,match
                (s03-saved-transmit-state-matches-reference-p ,source ,tx (acl2::tp-get :tx ,after))
                (implies (not (member-equal key '(:rx :tx :partial :wait)))
                  (equal (acl2::tp-get key ,after) (acl2::tp-get key reference)))))
         :hints (("Goal"
                  :use (,dispatcher ,receiver-facts
                        (:instance s03-a-decoded-defined-uart-receiver-exposes-either-no-byte-or-one-eight-bit-byte
                                   (receiver (s03-receiver-state prior)))
                        (:instance stories260k-fit03-the-matched-parked-decoder-matches-rejected-packets-and-keeps-the-reference-computation-parked
                                   (sampled reference) (physical-wait ,wait)))
                  :expand ,expand
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-sampled-idle-command-actions s03-trained-work-edge
                                               car-cons cdr-cons (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-actual-accepted-settings-from-a-reusable-state-matches-the-seed-install-and-uart
         (implies (and ,@base (s03-reference-accepts-settings-p reference))
           (and ,match
                (s03-saved-transmit-state-matches-reference-p ,source ,tx (acl2::tp-get :tx ,after))
                (equal (s03-saved-seed-and-generator ,source)
                       (append (acl2::ts-initial (acl2::tp-get :seed ,after)) (acl2::tp-get :rng ,after)))))
         :hints (("Goal"
                  :use (,dispatcher ,receiver-facts ,observer
                        (:instance s03-the-accepted-settings-frame-matches-the-observed-seed-update-and-reply
                                   (sampled reference) (winner 0)))
                  :expand ,expand
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-reference-accepts-settings-p s03-saved-settings-payload-matches-reference-p
                                               s03-trained-work-edge car-cons cdr-cons (:e len) (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd s03-a-released-related-parking-clock-keeps-the-captured-settings-payload-related
         (implies (and ,@base)
           (s03-saved-settings-payload-matches-reference-p ,source ,after))
         :hints (("Goal"
                  :use (,dispatcher ,receiver-facts ,observer
                        (:instance s03-a-released-receiving-clock-preserves-the-settings-payload-invariant
                                   (common ,common) (physical-wait ,wait) (length (len (acl2::tp-get :tape reference)))
                                   (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common)))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
