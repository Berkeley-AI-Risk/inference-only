(in-package "SV")
(include-book "source-sampled-pre-head-related-issue-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-hold-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-frame-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-released-reference-prefix-composes-with-the-actual-paired-clock-state
  (b* (((list & next-edge & next-reference)
        (s03-source-and-reference-state-after-clocks prefix source edge ghost rom reference)))
    (implies (natp edge)
      (equal (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (append prefix suffix) edge rom reference)
             (and (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom reference)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p suffix next-edge rom next-reference)))))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks prefix source edge ghost rom reference)
           :in-theory (e/d (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                            s03-source-and-reference-state-after-clocks binary-append natp nfix)
                           (acl2::ts-cycle s03-observe-sampled-source-edge))))))

(defthmd s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
  (b* (((list & edge & reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((list & next-edge & next-reference) (s03-sampled-hold-frame-after-pins prefix frame)))
    (implies (natp edge)
      (equal (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (append prefix suffix) edge rom reference)
             (and (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom reference)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p suffix next-edge rom next-reference)))))
  :hints (("Goal"
           :use ((:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix
                            (pins prefix))
                 (:instance s03-a-released-reference-prefix-composes-with-the-actual-paired-clock-state
                            (source (car frame)) (edge (cadr frame)) (ghost (caddr frame))
                            (reference (cadddr frame)) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-binary-pin-histories-split-at-any-exact-list-boundary
  (implies (true-listp prefix)
    (equal (acl2::tp-pins-p (append prefix suffix))
           (and (acl2::tp-pins-p prefix) (acl2::tp-pins-p suffix))))
  :hints (("Goal" :induct (len prefix)
           :in-theory (enable acl2::tp-pins-p len true-listp)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (intake '(list fetch-pin wait-pin issue-pin))
       (pins `(append ,intake hold-pins))
       (age '(+ 3 (len hold-pins)))
       (end '(if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
       (after-intake `(s03-sampled-hold-frame-after-pins ,intake ,frame))
       (after-all `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (idle '(s03-iterative-engine-saved (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider) prior))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (last `(list 1 0 pc ,age i j k ell pos limit))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)
               (<= ,age ,end))))
    `(progn
       (defthmd s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
         (implies (and ,@base)
           (and (acl2::tp-pins-p ,intake) (acl2::tp-pins-p hold-pins)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,intake edge ,rom sampled)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p hold-pins
                  (cadr ,after-intake) ,rom (cadddr ,after-intake))))
         :hints (("Goal"
                  :use ((:instance s03-binary-pin-histories-split-at-any-exact-list-boundary
                                   (prefix ,intake) (suffix hold-pins))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,intake) (suffix hold-pins)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p car-cons cdr-cons (:e true-listp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-released-uncancelled-core-pin-prefix-p hold-pins (car ,after-intake) (s260-source-configuration))
                (s03-working-hold-command-frame-p ,after-all)
                (s03-matched-sampled-hold-frame-p ,after-all ,last tail marks ,idle)))
         :hints (("Goal"
                  :use (s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
                        stories260k-fit03-a-related-released-intake-and-issue-prefix-matches-the-records-and-enters-the-hold-frame
                        (:instance stories260k-fit03-the-related-command-and-arithmetic-state-refines-every-released-hold-prefix
                                   (frame ,after-intake) (pins hold-pins) (age 3) (idle ,idle))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (frame ,frame) (prefix ,intake) (suffix hold-pins))
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (frame ,frame) (prefix ,intake) (suffix hold-pins)))
                  :in-theory (union-theories '(car-cons cdr-cons (:e natp) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
