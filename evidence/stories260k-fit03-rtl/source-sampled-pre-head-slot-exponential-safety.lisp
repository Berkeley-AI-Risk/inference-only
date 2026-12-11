(in-package "SV")
(include-book "source-sampled-pre-head-exponential-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-fast-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-arithmetic-slot-binary-pins-split-at-retirement
  (implies (and (true-listp before) (acl2::tp-pins-p (append before (list pin))))
    (and (acl2::tp-pins-p before) (bitp (cadr pin))))
  :hints (("Goal" :induct (len before)
           :in-theory (enable acl2::tp-pins-p len true-listp)))))

(local (defthmd s03-arithmetic-slot-retirement-pin-is-released-and-uncancelled
  (implies (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom reference)
    (and (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (intake '(list fetch-pin wait-pin issue-pin))
       (before `(append ,intake hold-pins))
       (pins `(append ,before (list retire-pin)))
       (after-intake `(s03-sampled-hold-frame-after-pins ,intake ,frame))
       (terminal `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (age '(+ 3 (len hold-pins)))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (true-listp hold-pins) (equal (len hold-pins) (if ,iterative 124 4))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (split `((acl2::tp-pins-p ,before)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,before edge ,rom sampled)
                (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p (cadddr ,terminal))))))
    `(progn
       (local (defthmd s03-a-binary-released-exponential-slot-qualifies-the-prefix-and-retirement-pin
         (implies (and ,@base) (and ,@split))
         :hints (("Goal"
                  :use ((:instance s03-arithmetic-slot-binary-pins-split-at-retirement
                                   (before ,before) (pin retire-pin))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-arithmetic-slot-retirement-pin-is-released-and-uncancelled
                                   (pin retire-pin) (edge (cadr ,terminal)) (rom ,rom) (reference (cadddr ,terminal))))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p
                                               binary-append true-listp car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-arithmetic-slot-enters-retirement-with-a-safe-exponential-response
         (implies (and ,@base ,@split)
           (s03-saved-exponential-response-is-safe-p (car ,terminal)))
         :hints (("Goal"
                  :use (s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
                        stories260k-fit03-a-related-released-intake-and-issue-prefix-matches-the-records-and-enters-the-hold-frame
                        stories260k-fit03-related-pre-head-intake-and-issue-preserve-the-physical-exponential-response-invariant
                        (:instance s03-the-first-three-threaded-clock-states-are-the-exact-work-clock-successors
                                   (frame ,frame))
                        (:instance stories260k-fit03-every-related-released-pre-head-hold-prefix-keeps-the-exponential-response-safe
                                   (frame ,after-intake) (age 3) (pins hold-pins) (idle ,idle))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix ,intake) (suffix hold-pins) (frame ,frame)))
                  :in-theory (union-theories '(car-cons cdr-cons (:e equal) (:e binary-+) (:e <) (:e natp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-arithmetic-slot-retires-with-a-safe-exponential-response
         (implies (and ,@base)
           (s03-saved-exponential-response-is-safe-p (car ,next)))
         :hints (("Goal"
                  :use (s03-a-binary-released-exponential-slot-qualifies-the-prefix-and-retirement-pin
                        s03-the-related-arithmetic-slot-enters-retirement-with-a-safe-exponential-response
                        stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        (:instance s03-a-related-pre-head-hold-or-retirement-clock-preserves-the-saved-exponential-response
                                   (frame ,terminal) (pin retire-pin) (age ,age) (idle ,idle))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix ,before) (suffix (list retire-pin)) (frame ,frame)))
                  :expand ((s03-sampled-hold-frame-after-pins (list retire-pin) ,terminal)
                           (:free (successor) (s03-sampled-hold-frame-after-pins nil successor)))
                  :in-theory (union-theories '(endp car-cons cdr-cons (:e equal) (:e binary-+) (:e <) (:e natp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
