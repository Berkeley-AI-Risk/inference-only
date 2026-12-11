(in-package "SV")
(include-book "source-sampled-pre-head-related-short-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-pin-count-of-a-partial-slot-does-not-need-numeric-fixing
  (equal (fix (len pins)) (len pins))
  :hints (("Goal" :in-theory (enable fix)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (code '(car (s14-progress-decode pc pos)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (age '(len pins))
       (finish `(list 1 0 pc ,age i j k ell pos limit))
       (next `(s03-sampled-hold-frame-after-pins pins ,frame))
       (match `(s03-source-and-reference-clocks-agree-p pins prior edge ghost ,rom sampled))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (true-listp pins) (<= ,age (if (member-equal ,code '(9 11)) 127 7))
               (acl2::tp-pins-p pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom sampled))))
    `(progn
       (local (defthmd s03-a-released-partial-hold-slot-matches-and-reaches-its-exact-age
         (implies (and ,@base (<= 3 ,age))
           (and ,match (s03-working-hold-command-frame-p ,next)
                (s03-matched-sampled-hold-frame-p ,next ,finish tail marks ,idle)))
         :hints (("Goal"
                  :use ((:instance acl2::s03-a-pin-prefix-of-at-least-three-clocks-splits-at-fetch-wait-and-issue
                                   (acl2::pins pins))
                        (:instance stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                                   (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (caddr pins))
                                   (hold-pins (cdddr pins))))
                  :in-theory (union-theories '(acl2::associativity-of-+ acl2::commutativity-of-+
                                               acl2::fold-consts-in-+ acl2::unicity-of-0
                                               s03-the-pin-count-of-a-partial-slot-does-not-need-numeric-fixing
                                               (:type-prescription len) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-released-partial-arithmetic-slot-matches-and-reaches-its-interruptible-frame
         (implies (and ,@base)
           (and ,match (s03-working-hold-command-frame-p ,next)
                (if (< ,age 3)
                    (s03-matched-pre-issue-intake-frame-p ,next ,finish tail marks)
                  (s03-matched-sampled-hold-frame-p ,next ,finish tail marks ,idle))))
         :hints (("Goal"
                  :use (s03-a-released-partial-hold-slot-matches-and-reaches-its-exact-age
                        (:instance stories260k-fit03-a-short-released-intake-prefix-matches-and-retains-the-intake-relation
                                   (frame ,frame)))
                  :in-theory (union-theories '((:type-prescription len) car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
