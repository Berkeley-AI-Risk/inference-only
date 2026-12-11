(in-package "SV")
(include-book "source-sampled-pre-head-retirement-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-service-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-slot-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (greedy '(car (cddddr frame))) (shadow '(cadr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (cursor '(cadddr (cddddr frame)))
       (coord '(list 1 0 pc 127 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (configured `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (wait `(s260-pin "wait_clocks" ,configured))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,prior pin ,common))))
       (cancel `(equal (s03-head-contact "cancel" ,pre) 0))
       (quiet `(equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom ,sampled))
       (base `((s03-matched-sampled-hold-frame-p frame ,coord tail marks idle)
               (s03-working-hold-command-frame-p frame)
               (member-equal ,code '(9 11))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,sampled))
               (implies (equal ,code 9) (signed-byte-p 64 (cadar (cadr ,tx))))
               (equal (car pin) 1) (bitp (cadr pin))
               (not (acl2::s03-sampled-reference-receives-clear-p ,sampled))))
       (header `(s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial ,sampled)
                   ,wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0))
       (wait-matches `(implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                        (equal ,wait (acl2::tp-get :wait ,sampled)))))
    `(progn
       (local (defthmd s03-the-terminal-iterative-frame-derives-a-quiet-physical-parser-header
         (implies (and ,@base)
           (and ,header ,wait-matches ,cancel))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (tx-cursor ,cursor) (age 127)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-working-hold-command-frame-p
                                               car-cons cdr-cons (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-terminal-iterative-frame-with-the-measured-header-has-no-physical-fault
         (implies (and ,@base ,header ,wait-matches)
           ,quiet)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-iterative-retirement-matches-the-sampled-service-write-and-restores-both-idle-engines
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (greedy ,greedy) (shadow ,shadow) (dirty ,dirty) (tx-cursor ,cursor)
                                   (physical-wait ,wait) (winner 0)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-divider-or-root-retirement-reaches-the-actual-intake-or-head-coordinate
         (implies (and ,@base)
           (s03-pre-head-retirement-cursor-p
             (s03-pre-head-saved-cursor (car (s03-sampled-hold-frame-step pin frame))) limit))
         :hints (("Goal"
                  :use (s03-the-terminal-iterative-frame-derives-a-quiet-physical-parser-header
                        s03-the-terminal-iterative-frame-with-the-measured-header-has-no-physical-fault
                        (:instance stories260k-fit03-the-actual-quiet-retirement-clock-advances-the-saved-source-cursor-to-intake-or-head
                                   (age 127)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
