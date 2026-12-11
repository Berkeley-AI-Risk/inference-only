(in-package "SV")
(include-book "source-sampled-pre-head-hold-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-retirement-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (greedy '(car (cddddr frame))) (shadow '(cadr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (cursor '(cadddr (cddddr frame)))
       (coord '(list 1 0 pc 7 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (work `(s03-work-edge (s03-source-edge-environment ,prior pin ,common)))
       (pre `(mv-nth 1 ,work))
       (work-next `(mv-nth 0 ,work))
       (configured `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (wait `(s260-pin "wait_clocks" ,configured))
       (step `(s03-sampled-hold-frame-step pin frame))
       (reference `(acl2::ts-cycle pin ,edge ,rom ,sampled))
       (observation `(s03-observe-sampled-source-edge ,prior pin ,edge ,ghost))
       (new-marks `(acl2::s03-reference-clock-scratch-marks ,rom ,sampled marks))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom ,sampled))
       (matched '((equal (car pin) 1) (bitp (cadr pin))
                  (not (acl2::s03-sampled-reference-receives-clear-p (cadddr frame)))))
       (base `((s03-matched-sampled-hold-frame-p frame ,coord tail marks idle)
               (s03-working-hold-command-frame-p frame)
               (not (member-equal ,code '(9 11)))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,sampled))
               ,@matched))
       (header `(s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial ,sampled)
                   ,wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0))
       (wait-matches `(implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                        (equal ,wait (acl2::tp-get :wait ,sampled))))
       (cancel-zero `(equal (s03-head-contact "cancel" ,pre) 0))
       (quiet `(equal (s03-measured-paths *s03-head-fault-output-paths* ,pre) '(0 0)))
       (result `(equal (s03-head-contact "result" ,pre) (loghead 64 (nth 3 ,tx))))
       (typed-root `(s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,work-next)))
       (typed-divider `(s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,work-next))))
    `(progn
       (local (defthmd s03-the-abstract-fast-terminal-frame-has-the-measured-header-and-cancel
         (implies (and ,@base) (and ,header ,wait-matches ,cancel-zero))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (tx-cursor ,cursor) (age 7)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-working-hold-command-frame-p
                                               car-cons cdr-cons (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-abstract-fast-terminal-frame-has-quiet-engines-after-the-actual-work-clock
         (implies (and ,@base ,cancel-zero)
           (and ,quiet ,typed-root ,typed-divider))
         :hints (("Goal"
                  :use ((:instance s03-noniterative-retirement-has-quiet-fault-checks-and-leaves-both-engines-idle
                                   (prior ,prior)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-measured-fast-terminal-frame-matches-the-service-record-and-restores-both-idle-engines
         (implies (and ,@base ,result)
           (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,observation)
                   (mv-nth 0 ,reference) (mv-nth 1 ,reference) (mv-nth 2 ,reference))
                (s03-sampled-pre-head-memory-matches-p (car ,step) ,rom (cadddr ,step)
                   (car (cddddr ,step)) tail (cadr (cddddr ,step)) (caddr (cddddr ,step)) ,new-marks)
                (s03-all-marked-scalars-agree-p (car ,step) (acl2::tp-get :ram (cadddr ,step)) ,new-marks)
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,step)))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,step)))
                (equal (s03-service-sampler-state (car ,step)) (s03-service-sampler-state ,prior))
                (equal (car (caddr ,step)) (acl2::tp-get :owner (cadddr ,step)))
                (not (acl2::tp-get :tx (cadddr ,step)))
                (s03-saved-transmit-state-matches-reference-p (car ,step) (cadddr (cddddr ,step)) nil)
                ,cancel-zero ,quiet))
         :hints (("Goal"
                  :use (s03-the-abstract-fast-terminal-frame-has-the-measured-header-and-cancel
                        s03-the-abstract-fast-terminal-frame-has-quiet-engines-after-the-actual-work-clock
                        (:instance stories260k-fit03-a-correct-pre-head-retirement-matches-its-service-write-and-preserves-the-working-state
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (greedy ,greedy) (shadow ,shadow) (dirty ,dirty) (tx-cursor ,cursor)
                                   (physical-wait ,wait) (winner 0) (age 7))
                        s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors)
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-trained-work-edge
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
