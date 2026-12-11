(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-service-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-frame-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (greedy '(car (cddddr frame))) (shadow '(cadr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (tx-cursor '(cadddr (cddddr frame)))
       (after-fetch '(s03-sampled-hold-frame-step fetch-pin frame))
       (after-wait `(s03-sampled-hold-frame-step wait-pin ,after-fetch))
       (fetch-work `(s03-work-edge (s03-source-edge-environment ,prior fetch-pin ,common)))
       (source-after-fetch `(mv-nth 0 ,fetch-work))
       (ref-after-fetch `(mv-nth 0 (acl2::ts-cycle fetch-pin ,edge ,rom ,sampled)))
       (fetch-observation `(s03-observe-sampled-source-edge ,prior fetch-pin ,edge ,ghost))
       (ref-after-wait `(mv-nth 0 (acl2::ts-cycle wait-pin (1+ ,edge) ,rom ,ref-after-fetch)))
       (source-after-wait `(mv-nth 0 (s03-work-edge (s03-source-edge-environment ,source-after-fetch wait-pin ,common))))
       (fetch-wait `(s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge ,prior fetch-pin ,common))))
       (wait-wait `(s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge ,source-after-fetch wait-pin ,common))))
       (fetch-start '(list 1 0 pc 0 i j k ell pos limit))
       (issue-start '(list 1 0 pc 2 i j k ell pos limit))
       (pins '(list fetch-pin wait-pin))
       (base `((s03-matched-pre-issue-intake-frame-p frame ,fetch-start tail marks)
               (s03-working-hold-command-frame-p frame)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,sampled))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins ,edge ,rom ,sampled)))
       (advance `((s03-matched-pre-issue-intake-frame-p ,after-wait ,issue-start tail marks)
                  (s03-working-hold-command-frame-p ,after-wait)))
       (match `(s03-source-and-reference-clocks-agree-p ,pins ,prior ,edge ,ghost ,rom ,sampled))
       (reads `(s03-operand-roles-read-their-numbered-reference-arguments-p
                 (cadr (nth pc *s260-mux-roles*))
                 (cadr (acl2::s03-sampled-decoded-transaction ,rom (cadddr ,after-wait)))
                 (cadr (caddr ,after-wait)))))
    `(progn
       (local (defthmd s03-the-released-binary-intake-pair-qualifies-its-two-actual-edges
         (implies (and ,@base)
           (and (equal (car fetch-pin) 1) (bitp (cadr fetch-pin))
                (equal (car wait-pin) 1) (bitp (cadr wait-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p ,sampled))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref-after-fetch))))
         :hints (("Goal"
                  :in-theory (union-theories '(acl2::tp-pins-p acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                               car-cons cdr-cons endp (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-first-intake-pin-supplies-the-direct-fetch-premises
         (implies (and ,@base)
           (s03-released-direct-fetch-state-p ,prior fetch-pin ,sampled ,greedy tail ,shadow ,dirty marks
                                              pc i j k ell pos limit))
         :hints (("Goal"
                  :use (s03-the-released-binary-intake-pair-qualifies-its-two-actual-edges
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (pin fetch-pin) (age 0)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p s03-sampled-pre-head-memory-matches-p
                                               s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               s03-service-command-state-matches-reference-p car-cons cdr-cons
                                               (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-first-two-actual-intake-edges-reach-the-related-issue-frame
         (implies (and ,@base)
           (and ,@advance))
         :hints (("Goal"
                  :use (s03-the-released-binary-intake-pair-qualifies-its-two-actual-edges
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (pin fetch-pin) (age 0))
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (frame ,after-fetch) (pin wait-pin) (age 1))
                        (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step (pin fetch-pin)))
                  :in-theory (union-theories '((:e equal) (:e binary-+) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-intake-frame-provides-the-initial-paired-service-context
         (implies (and ,@base)
           (and (natp ,edge)
                (s03-sampled-pre-head-memory-matches-p ,prior ,rom ,sampled ,greedy tail ,shadow ,dirty marks)
                (s03-typed-sampler-registers-p (s03-service-sampler-state ,prior))
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,prior))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,prior))
                (equal (car ,ghost) (acl2::tp-get :owner ,sampled))
                (not (acl2::tp-get :tx ,sampled))
                (s14-rxp (s03-receiver-state ,prior))
                (equal (s14-rx-decode (s03-receiver-state ,prior)) (acl2::tp-get :rx ,sampled))
                (s03-saved-transmit-state-matches-reference-p ,prior ,tx-cursor nil)))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               s03-service-command-state-matches-reference-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-threaded-intake-pair-has-the-concrete-source-reference-and-owner-projections
         (implies (natp ,edge)
           (and (equal (car ,after-fetch) ,source-after-fetch)
                (equal (cadr ,after-fetch) (1+ ,edge))
                (equal (caddr ,after-fetch) (mv-nth 2 ,fetch-observation))
                (equal (cadddr ,after-fetch) ,ref-after-fetch)
                (equal (car ,after-wait) ,source-after-wait)
                (equal (cadddr ,after-wait) ,ref-after-wait)))
         :hints (("Goal"
                  :use ((:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (pin fetch-pin))
                        (:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (frame ,after-fetch) (pin wait-pin)))
                  :in-theory (union-theories '(s03-trained-work-edge natp nfix car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-intake-pair-derives-both-packet-headers-at-the-actual-observer-states
         (implies (and ,@base)
           (and (s03-physical-packet-header-state-p
                  (mv-nth 1 (s03-configured-source-edge ,prior fetch-pin ,common))
                  (acl2::tp-get :partial ,sampled) ,fetch-wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0)
                (s03-physical-packet-header-state-p
                  (mv-nth 1 (s03-configured-source-edge ,source-after-fetch wait-pin ,common))
                  (acl2::tp-get :partial ,ref-after-fetch) ,wait-wait (len (acl2::tp-get :tape ,ref-after-fetch)) 1 0 0 0)
                (implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                  (equal ,fetch-wait (acl2::tp-get :wait ,sampled)))
                (implies (equal (cadr (acl2::tp-get :partial ,ref-after-fetch)) 3)
                  (equal ,wait-wait (acl2::tp-get :wait ,ref-after-fetch)))))
         :hints (("Goal"
                  :use (s03-the-released-binary-intake-pair-qualifies-its-two-actual-edges
                        s03-the-related-intake-frame-provides-the-initial-paired-service-context
                        s03-the-threaded-intake-pair-has-the-concrete-source-reference-and-owner-projections
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (pin fetch-pin) (age 0))
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (frame ,after-fetch) (pin wait-pin) (age 1)))
                  :in-theory (union-theories '((:e equal) (:e binary-+) (:e member-equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-two-qualified-intake-records-match-and-establish-the-threaded-read-group
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list fetch-pin) ,prior ,edge ,ghost ,rom ,sampled)
                (s03-source-and-reference-clocks-agree-p (list wait-pin) (car ,after-fetch) (cadr ,after-fetch)
                                                         (caddr ,after-fetch) ,rom (cadddr ,after-fetch))
                ,reads))
         :hints (("Goal"
                  :use (s03-the-released-binary-intake-pair-qualifies-its-two-actual-edges
                        s03-the-related-first-intake-pin-supplies-the-direct-fetch-premises
                        s03-the-related-intake-frame-provides-the-initial-paired-service-context
                        s03-the-threaded-intake-pair-has-the-concrete-source-reference-and-owner-projections
                        s03-the-intake-pair-derives-both-packet-headers-at-the-actual-observer-states
                        (:instance s03-the-first-four-hold-frame-fields-are-the-paired-observer-step
                                   (frame ,after-fetch) (pin wait-pin))
                        (:instance stories260k-fit03-two-released-intake-service-clocks-match-and-reach-the-complete-issue-history
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled) (greedy ,greedy)
                                   (shadow ,shadow) (dirty ,dirty) (tx-cursor ,tx-cursor)
                                   (fetch-physical-wait ,fetch-wait) (wait-physical-wait ,wait-wait)
                                   (fetch-winner 0) (wait-winner 0))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (prior ,prior) (pin fetch-pin) (edge ,edge) (ghost ,ghost) (sampled ,sampled))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (prior (car ,after-fetch)) (pin wait-pin) (edge (cadr ,after-fetch))
                                   (ghost (caddr ,after-fetch)) (sampled (cadddr ,after-fetch))))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd s03-a-related-released-intake-pair-derives-both-parser-headers-and-the-measured-fetch-release
         (implies (and ,@base)
           (and (s03-released-direct-fetch-state-p ,prior fetch-pin ,sampled ,greedy tail ,shadow ,dirty marks
                                                  pc i j k ell pos limit)
                (s03-physical-packet-header-state-p
                  (mv-nth 1 (s03-configured-source-edge ,prior fetch-pin ,common))
                  (acl2::tp-get :partial ,sampled) ,fetch-wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0)
                (s03-physical-packet-header-state-p
                  (mv-nth 1 (s03-configured-source-edge ,source-after-fetch wait-pin ,common))
                  (acl2::tp-get :partial ,ref-after-fetch) ,wait-wait (len (acl2::tp-get :tape ,ref-after-fetch)) 1 0 0 0)
                (implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                  (equal ,fetch-wait (acl2::tp-get :wait ,sampled)))
                (implies (equal (cadr (acl2::tp-get :partial ,ref-after-fetch)) 3)
                  (equal ,wait-wait (acl2::tp-get :wait ,ref-after-fetch)))))
         :hints (("Goal"
                  :use (s03-the-related-first-intake-pin-supplies-the-direct-fetch-premises
                        s03-the-intake-pair-derives-both-packet-headers-at-the-actual-observer-states)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-two-binary-released-intake-pins-match-the-records-and-establish-the-complete-issue-frame
         (implies (and ,@base)
           (and ,match ,@advance ,reads
                (equal (car ,after-wait) ,source-after-wait)
                (equal (cadddr ,after-wait) ,ref-after-wait)))
         :hints (("Goal"
                  :use (s03-the-first-two-actual-intake-edges-reach-the-related-issue-frame
                        s03-the-related-intake-frame-provides-the-initial-paired-service-context
                        s03-the-threaded-intake-pair-has-the-concrete-source-reference-and-owner-projections
                        s03-the-two-qualified-intake-records-match-and-establish-the-threaded-read-group
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (prefix (list fetch-pin)) (suffix (list wait-pin))))
                  :expand ((s03-sampled-hold-frame-after-pins (list fetch-pin) frame)
                           (:free (state) (s03-sampled-hold-frame-after-pins nil state)))
                  :in-theory (union-theories '(binary-append car-cons cdr-cons endp)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
