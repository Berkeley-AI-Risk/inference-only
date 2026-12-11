(in-package "SV")
(include-book "source-sampled-pre-head-iterative-retirement-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-iterative-slot"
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
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (retire `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (ref `(cadddr ,retire))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (code '(car (s14-progress-decode pc pos)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (member-equal ,code '(9 11))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (true-listp hold-pins) (equal (len hold-pins) 124)
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-iterative-release-prefix-installs-the-complete-actual-terminal-coordinate-and-operands
         (implies (and ,@base)
           (and (s03-matched-sampled-hold-frame-p ,retire (list 1 0 pc 127 i j k ell pos limit) tail marks ,idle)
                (s03-working-hold-command-frame-p ,retire)
                (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref))
                (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
                (implies (equal ,code 9)
                  (signed-byte-p 64 (cadar (cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref)))))))
         :hints (("Goal"
                  :use ((:instance s03-iterative-slot-binary-pins-split-at-the-last-clock (before ,before) (pin retire-pin))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-the-single-reference-retirement-pin-qualifies-reset-and-clear
                                   (pin retire-pin) (edge (cadr ,retire)) (rom ,rom) (reference ,ref))
                        stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        stories260k-fit03-a-related-iterative-prefix-establishes-the-retiring-tape-and-signed-divider-argument)
                  :in-theory (union-theories '(s03-working-hold-command-frame-p
                                               binary-append true-listp car-cons cdr-cons endp
                                               (:e equal) (:e <) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-root-or-divider-slot-reaches-the-actual-next-intake-or-head
         (implies (and ,@base)
           (s03-pre-head-retirement-cursor-p (s03-pre-head-saved-cursor (car ,next)) limit))
         :hints (("Goal"
                  :use (s03-the-iterative-release-prefix-installs-the-complete-actual-terminal-coordinate-and-operands
                        (:instance stories260k-fit03-the-related-divider-or-root-retirement-reaches-the-actual-intake-or-head-coordinate
                                   (frame ,retire) (pin retire-pin) (idle ,idle))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin))))
                  :expand ((s03-sampled-hold-frame-after-pins (list retire-pin) ,retire)
                           (:free (updated) (s03-sampled-hold-frame-after-pins nil updated)))
                  :in-theory (union-theories '(car-cons cdr-cons endp (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
