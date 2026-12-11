(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-first-fetch-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame))
       (sampled '(cadddr frame)) (greedy '(car (cddddr frame)))
       (shadow '(cadr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (tx-cursor '(cadddr (cddddr frame)))
       (next '(s03-sampled-hold-frame-step pin frame))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (wait-state '(list 1 0 pc 1 i j k ell pos limit))
       (header `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (physical-wait `(s260-pin "wait_clocks" ,header))
       (advance 'stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame)
       (base `((s03-matched-pre-issue-intake-frame-p frame ,start tail marks)
               (s03-working-hold-command-frame-p frame)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,sampled))
               (equal (car pin) 1) (bitp (cadr pin))
               (not (acl2::s03-sampled-reference-receives-clear-p ,sampled)))))
    `(progn
       (local (defthmd s03-one-related-fetch-pin-establishes-the-direct-fetch-premises
         (implies (and ,@base)
           (s03-released-direct-fetch-state-p ,prior pin ,sampled ,greedy tail ,shadow ,dirty marks
                                              pc i j k ell pos limit))
         :hints (("Goal"
                  :use ((:instance ,advance (age 0)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p
                                               s03-sampled-pre-head-memory-matches-p
                                               s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               s03-service-command-state-matches-reference-p car-cons cdr-cons
                                               (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-one-related-fetch-pin-provides-the-first-record-comparison-context
         (implies (and ,@base)
           (and (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,prior))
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
       (defthmd stories260k-fit03-one-binary-released-fetch-pin-matches-its-record-and-reaches-the-wait-frame
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list pin) ,prior ,edge ,ghost ,rom ,sampled)
                (s03-matched-pre-issue-intake-frame-p ,next ,wait-state tail marks)
                (s03-working-hold-command-frame-p ,next)))
         :hints (("Goal"
                  :use ((:instance ,advance (age 0))
                        s03-one-related-fetch-pin-establishes-the-direct-fetch-premises
                        s03-one-related-fetch-pin-provides-the-first-record-comparison-context
                        (:instance stories260k-fit03-the-released-first-fetch-service-clock-matches-the-reference-record-and-uarts
                                   (pins pin) (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (greedy ,greedy) (shadow ,shadow) (dirty ,dirty) (tx-cursor ,tx-cursor)
                                   (physical-wait ,physical-wait) (winner 0))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)))
                  :in-theory (union-theories '((:e binary-+) (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
