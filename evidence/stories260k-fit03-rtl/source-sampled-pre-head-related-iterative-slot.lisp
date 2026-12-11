(in-package "SV")
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-frame-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-iterative-slot-binary-pins-split-at-the-last-clock
  (implies (and (true-listp before) (acl2::tp-pins-p (append before (list pin))))
    (and (acl2::tp-pins-p before) (bitp (cadr pin))))
  :hints (("Goal" :induct (len before)
           :in-theory (enable acl2::tp-pins-p len true-listp)))))

(local (defthmd s03-the-single-reference-retirement-pin-qualifies-reset-and-clear
  (implies (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom reference)
    (and (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (retire `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (retiring-source `(car ,retire))
       (ref `(cadddr ,retire))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (finished `(cadddr ,next))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom ,ref marks))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (last '(list 1 0 pc 127 i j k ell pos limit))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (member-equal ,code '(9 11))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
               (true-listp hold-pins) (equal (len hold-pins) 124)
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)
               (implies (equal ,code 9)
                 (signed-byte-p 64 (cadar (cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref))))))))
    `(progn
       (local (defthmd s03-the-exact-iterative-pin-history-reaches-the-related-terminal-age-and-release
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,before prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,retire)
                (s03-matched-sampled-hold-frame-p ,retire ,last tail marks ,idle)
                (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref))))
         :hints (("Goal"
                  :use ((:instance s03-iterative-slot-binary-pins-split-at-the-last-clock (before ,before) (pin retire-pin))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        (:instance s03-the-single-reference-retirement-pin-qualifies-reset-and-clear
                                   (pin retire-pin) (edge (cadr ,retire)) (rom ,rom) (reference ,ref)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p car-cons cdr-cons endp
                                               binary-append true-listp (:e equal) (:e <) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-iterative-slot-matches-all-128-source-clocks-through-retirement
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,next)
                (s03-sampled-pre-head-memory-matches-p (car ,next) ,rom ,finished
                   (car (cddddr ,next)) tail (cadr (cddddr ,next)) (caddr (cddddr ,next)) ,marks-next)
                (s03-all-marked-scalars-agree-p (car ,next) (acl2::tp-get :ram ,finished) ,marks-next)
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,next)))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,next)))
                (equal (s03-service-sampler-state (car ,next)) (s03-service-sampler-state ,retiring-source))
                (equal (car (caddr ,next)) (acl2::tp-get :owner ,finished))
                (not (acl2::tp-get :tx ,finished))
                (s03-saved-transmit-state-matches-reference-p (car ,next) (cadddr (cddddr ,next)) nil)))
         :hints (("Goal"
                  :use (s03-the-exact-iterative-pin-history-reaches-the-related-terminal-age-and-release
                        (:instance stories260k-fit03-a-related-terminal-iterative-frame-matches-the-retirement-pin-and-preserves-the-memory-and-command-relations
                                   (frame ,retire) (pin retire-pin) (idle ,idle))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin))))
                  :expand ((s03-sampled-hold-frame-after-pins (list retire-pin) ,retire)
                           (:free (updated) (s03-sampled-hold-frame-after-pins nil updated)))
                  :in-theory (union-theories '(car-cons cdr-cons endp (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
