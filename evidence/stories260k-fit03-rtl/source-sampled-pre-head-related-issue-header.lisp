(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-threaded-issue-edge-has-a-natural-successor-number
  (natp (1+ (nfix edge)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (source '(car frame)) (edge '(cadr frame)) (reference '(cadddr frame))
       (tx '(cadddr (cddddr frame)))
       (pre `(mv-nth 1 (s03-configured-source-edge ,source pin ,common)))
       (work-pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,source pin ,common))))
       (partial `(acl2::tp-get :partial ,reference))
       (wait `(s260-pin "wait_clocks" ,pre))
       (next '(s03-sampled-hold-frame-step pin frame)))
    `(defthmd stories260k-fit03-a-related-released-issue-clock-derives-the-parser-header-and-preserves-the-command-frame
       (implies (and (s03-matched-pre-issue-intake-frame-p frame (list 1 0 pc 2 i j k ell pos limit) tail marks)
                     (s03-working-hold-command-frame-p frame)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (not (acl2::s03-sampled-reference-receives-clear-p ,reference)))
         (and (s03-physical-packet-header-state-p ,pre ,partial ,wait (len (acl2::tp-get :tape ,reference)) 1 0 0 0)
              (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait ,reference)))
              (equal (s03-head-contact "cancel" ,work-pre) 0)
              (s03-working-hold-command-frame-p ,next)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                 (prior ,source) (edge ,edge) (sampled ,reference) (tx-cursor ,tx) (age 2))
                      s03-the-first-four-hold-frame-fields-are-the-paired-observer-step
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                 (prior ,source) (pins pin) (common ,common))
                      (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                                 (prior ,source) (pins pin) (edge ,edge) (ghost (caddr frame)))
                      (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::state ,reference))
                      (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,reference) (acl2::field :tape)))
                :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                             s03-trained-work-edge s03-a-threaded-issue-edge-has-a-natural-successor-number
                                             car-cons cdr-cons (:e equal) (:e <) (:e member-equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
