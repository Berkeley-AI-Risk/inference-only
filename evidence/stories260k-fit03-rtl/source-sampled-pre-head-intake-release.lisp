(in-package "SV")
(include-book "source-sampled-pre-head-related-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-issue-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (pins '(list fetch-pin wait-pin issue-pin))
       (after-fetch `(s03-sampled-hold-frame-step fetch-pin ,frame))
       (after-wait `(s03-sampled-hold-frame-step wait-pin ,after-fetch))
       (fetch `(s03-work-edge (s03-source-edge-environment prior fetch-pin ,common)))
       (fetched `(mv-nth 0 ,fetch))
       (wait `(s03-work-edge (s03-source-edge-environment ,fetched wait-pin ,common)))
       (waited `(mv-nth 0 ,wait))
       (issue `(s03-work-edge (s03-source-edge-environment ,waited issue-pin ,common)))
       (ref-fetch `(mv-nth 0 (acl2::ts-cycle fetch-pin edge ,rom sampled)))
       (ref-wait `(mv-nth 0 (acl2::ts-cycle wait-pin (1+ edge) ,rom ,ref-fetch)))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-released-intake-history-makes-three-binary-and-uncancelled-reference-decisions
         (implies (and ,@base)
           (and (natp edge) (equal (car fetch-pin) 1) (bitp (cadr fetch-pin))
                (equal (car wait-pin) 1) (bitp (cadr wait-pin))
                (equal (car issue-pin) 1) (bitp (cadr issue-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref-fetch))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref-wait))))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-working-hold-command-frame-p acl2::tp-pins-p car-cons cdr-cons endp
                                               acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                               acl2::fold-consts-in-+ (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-intake-frame-fetch-and-wait-use-the-actual-work-and-reference-successors
         (implies (natp edge)
           (and (equal (car ,after-fetch) ,fetched) (equal (cadddr ,after-fetch) ,ref-fetch)
                (equal (car ,after-wait) ,waited) (equal (cadddr ,after-wait) ,ref-wait)))
         :hints (("Goal"
                  :use ((:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (pin fetch-pin) (frame ,frame))
                        (:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (pin wait-pin) (frame ,after-fetch)))
                  :in-theory (union-theories '(s03-trained-work-edge natp nfix car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-released-intake-frames-have-zero-physical-cancel-at-fetch-and-wait
         (implies (and ,@base)
           (and (equal (s03-head-contact "cancel" (mv-nth 1 ,fetch)) 0)
                (equal (s03-head-contact "cancel" (mv-nth 1 ,wait)) 0)
                (s03-working-hold-command-frame-p ,after-wait)
                (s03-matched-pre-issue-intake-frame-p ,after-wait (list 1 0 pc 2 i j k ell pos limit) tail marks)))
         :hints (("Goal"
                  :use (s03-the-released-intake-history-makes-three-binary-and-uncancelled-reference-decisions
                        s03-the-intake-frame-fetch-and-wait-use-the-actual-work-and-reference-successors
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (frame ,frame) (pin fetch-pin) (age 0))
                        (:instance stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
                                   (frame ,after-fetch) (pin wait-pin) (age 1)))
                  :in-theory (union-theories '(car-cons cdr-cons (:e equal) (:e binary-+) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
         (implies (and ,@base)
           (and (equal (car fetch-pin) 1) (bitp (cadr fetch-pin))
                (equal (car wait-pin) 1) (bitp (cadr wait-pin))
                (equal (car issue-pin) 1) (bitp (cadr issue-pin))
                (equal (s03-head-contact "cancel" (mv-nth 1 ,fetch)) 0)
                (equal (s03-head-contact "cancel" (mv-nth 1 ,wait)) 0)
                (equal (s03-head-contact "cancel" (mv-nth 1 ,issue)) 0)))
         :hints (("Goal"
                  :use (s03-the-released-intake-history-makes-three-binary-and-uncancelled-reference-decisions
                        s03-the-intake-frame-fetch-and-wait-use-the-actual-work-and-reference-successors
                        s03-released-intake-frames-have-zero-physical-cancel-at-fetch-and-wait
                        (:instance stories260k-fit03-a-related-released-issue-clock-derives-the-parser-header-and-preserves-the-command-frame
                                   (frame ,after-wait) (pin issue-pin)))
                  :in-theory (union-theories '(s03-trained-work-edge car-cons cdr-cons) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
