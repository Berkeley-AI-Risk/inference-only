(in-package "SV")
(include-book "source-sampled-pre-head-related-fast-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-opening-source-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-nonopening-fast-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-fast-slot-issue-and-hold-prefix-rejoins-at-the-work-clock-successor
  (let* ((common (s260-source-configuration))
         (env (s03-source-edge-environment before-issue issue-pin common)))
    (implies (and (equal (car issue-pin) 1)
                  (equal (s03-head-contact "cancel" (mv-nth 1 (s03-work-edge env))) 0)
                  (s03-released-uncancelled-core-pin-prefix-p
                    hold-pins (mv-nth 0 (s03-work-edge env)) common))
      (and (s03-released-uncancelled-core-pin-prefix-p (cons issue-pin hold-pins) before-issue common)
           (equal (s03-service-state-after-pins (cons issue-pin hold-pins) before-issue common)
                  (s03-service-state-after-pins hold-pins (mv-nth 0 (s03-work-edge env)) common)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior before-issue) (pins issue-pin) (common (s260-source-configuration))))
           :expand ((s03-released-uncancelled-core-pin-prefix-p (cons issue-pin hold-pins) before-issue (s260-source-configuration))
                    (s03-service-state-after-pins (cons issue-pin hold-pins) before-issue (s260-source-configuration)))
           :in-theory (union-theories '(car-cons cdr-cons endp (:e consp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-fast-slot-starting-frame-exposes-its-physical-tape-and-arithmetic-fields
  (b* (((list prior & & sampled greedy shadow dirty &) frame)
       (rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
                  (s03-working-hold-command-frame-p frame))
      (and (natp pc) (< pc 98)
           (implies (<= pc 1) (unsigned-byte-p 1 pc))
           (s14-progress-domain cursor)
           (equal (s03-pre-head-saved-cursor prior) cursor)
           (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
           (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
           (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
           (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
           (equal (car (s03-service-sampler-state prior)) 0)
           (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape sampled) prior))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                        s03-service-command-state-matches-reference-p unsigned-byte-p integer-range-p
                                        natp car-cons cdr-cons (:e expt) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-fast-slot-pins-are-the-three-intake-pins-followed-by-the-holds
  (equal (append (list fetch-pin wait-pin issue-pin) hold-pins)
         (list* fetch-pin wait-pin issue-pin hold-pins))
  :hints (("Goal"
           :in-theory (union-theories '(binary-append (:e endp) cdr-cons car-cons) (theory 'minimal-theory))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (code '(car (s14-progress-decode pc pos)))
       (intake '(list fetch-pin wait-pin issue-pin))
       (before `(append ,intake hold-pins))
       (retire `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (saved `(car ,retire))
       (ref `(cadddr ,retire))
       (fetch-work `(s03-work-edge (s03-source-edge-environment prior fetch-pin ,common)))
       (wait-work `(s03-work-edge (s03-source-edge-environment (mv-nth 0 ,fetch-work) wait-pin ,common)))
       (issue-work `(s03-work-edge (s03-source-edge-environment (mv-nth 0 ,wait-work) issue-pin ,common)))
       (held `(s03-service-state-after-pins hold-pins (mv-nth 0 ,issue-work) ,common))
       (retirement `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,saved retire-pin ,common))))
       (prefix-retirement `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,held retire-pin ,common))))
       (retiring-word `(cadddr (acl2::s03-sampled-decoded-transaction ,rom ,ref)))
       (entry-word `(cadddr (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (not (member-equal ,code '(9 11)))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (implies (<= pc 1) (and (natp pos) (equal j 0) (equal k 0) (equal ell 0)
                                        (implies (equal pc 0) (equal i 0))))
               (true-listp hold-pins) (equal (len hold-pins) 4) (acl2::tp-pins-p ,before)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,before edge ,rom sampled)
               (equal (car retire-pin) 1) (bitp (cadr retire-pin))
               (not (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(progn
       (local (defthmd s03-the-related-fast-prefix-supplies-the-work-clock-release-and-boundary-projections
         (implies (and ,@base)
           (and (equal (car fetch-pin) 1) (bitp (cadr fetch-pin))
                (equal (car wait-pin) 1) (bitp (cadr wait-pin))
                (equal (car issue-pin) 1) (bitp (cadr issue-pin))
                (equal (s03-head-contact "cancel" (mv-nth 1 ,fetch-work)) 0)
                (equal (s03-head-contact "cancel" (mv-nth 1 ,wait-work)) 0)
                (equal (s03-head-contact "cancel" (mv-nth 1 ,issue-work)) 0)
                (s03-released-uncancelled-core-pin-prefix-p hold-pins (mv-nth 0 ,issue-work) ,common)
                (equal ,saved ,held)
                (equal ,ref (acl2::s03-sampled-reference-after-pins ,before edge ,rom sampled))))
         :hints (("Goal"
                  :use (s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
                        stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        s03-seven-released-related-fast-clocks-reach-the-actual-terminal-arithmetic-state
                        (:instance s03-the-first-three-threaded-clock-states-are-the-exact-work-clock-successors (frame ,frame)))
                  :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-fast-slot-measures-the-retiring-reference-result-word
         (implies (and ,@base)
           (and (equal (s03-head-contact "store" ,prefix-retirement) 1)
                (equal (s03-head-contact "result" ,prefix-retirement) (loghead 64 ,entry-word))))
         :hints (("Goal"
                  :cases ((< 1 pc))
                  :use (s03-the-related-fast-prefix-supplies-the-work-clock-release-and-boundary-projections
                        s03-the-related-fast-retirement-pin-derives-its-physical-header-and-command-successor
                        (:instance s03-the-fast-slot-starting-frame-exposes-its-physical-tape-and-arithmetic-fields
                                   (frame ,frame))
                        (:instance s03-a-fast-slot-issue-and-hold-prefix-rejoins-at-the-work-clock-successor
                                   (before-issue (mv-nth 0 ,wait-work)))
                        (:instance stories260k-fit03-the-released-opening-source-slot-retires-its-exact-sampled-reference-result
                                   (work (cons issue-pin hold-pins)) (lane i))
                        stories260k-fit03-every-released-noniterative-slot-after-the-opening-pair-retires-its-sampled-value
                        (:instance s03-saved-exponential-response-is-safe-p-necc (source prior) (pins fetch-pin)))
                  :in-theory (union-theories '(s03-fast-slot-pins-are-the-three-intake-pins-followed-by-the-holds
                                               s03-trained-work-edge len endp car-cons cdr-cons (:e binary-+) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-fast-retirement-pin-stores-the-exact-retiring-reference-word
         (implies (and ,@base)
           (and (equal (s03-head-contact "store" ,retirement) 1)
                (equal (s03-head-contact "result" ,retirement) (loghead 64 ,retiring-word))))
         :hints (("Goal"
                  :use (s03-the-related-fast-slot-measures-the-retiring-reference-result-word
                        s03-the-related-fast-prefix-supplies-the-work-clock-release-and-boundary-projections
                        (:instance stories260k-fit03-the-related-pre-head-prefix-keeps-the-exact-tape-and-transaction-before-retirement
                                   (frame ,frame) (pins ,before)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p len binary-append endp
                                               car-cons cdr-cons (:e binary-+) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
