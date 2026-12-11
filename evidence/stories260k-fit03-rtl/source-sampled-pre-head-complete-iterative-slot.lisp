(in-package "SV")
(include-book "source-sampled-pre-head-related-iterative-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-slot-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-binary-slot-history-has-a-binary-prefix-before-the-last-pin
  (implies (and (true-listp before) (acl2::tp-pins-p (append before (list pin))))
    (acl2::tp-pins-p before))
  :hints (("Goal" :induct (len before) :in-theory (enable acl2::tp-pins-p len true-listp)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (retire `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (ref `(cadddr ,retire))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (finished `(cadddr ,next))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom ,ref marks))
       (code '(car (s14-progress-decode pc pos)))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (member-equal ,code '(9 11))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (true-listp hold-pins) (equal (len hold-pins) 124)
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-released-iterative-slot-derives-both-retirement-argument-premises-from-entry
         (implies (and ,@base)
           (and (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
                (implies (equal ,code 9)
                  (signed-byte-p 64 (cadar (cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref)))))))
         :hints (("Goal"
                  :use ((:instance s03-a-binary-slot-history-has-a-binary-prefix-before-the-last-pin
                                   (before ,before) (pin retire-pin))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        stories260k-fit03-a-related-iterative-prefix-establishes-the-retiring-tape-and-signed-divider-argument)
                  :in-theory (union-theories '(s03-working-hold-command-frame-p binary-append true-listp endp
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-root-or-divider-slot-matches-all-clocks-without-retirement-argument-assumptions
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,next)
                (s03-sampled-pre-head-memory-matches-p (car ,next) ,rom ,finished
                   (car (cddddr ,next)) tail (cadr (cddddr ,next)) (caddr (cddddr ,next)) ,marks-next)
                (s03-all-marked-scalars-agree-p (car ,next) (acl2::tp-get :ram ,finished) ,marks-next)
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,next)))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,next)))
                (equal (s03-service-sampler-state (car ,next)) (s03-service-sampler-state (car ,retire)))
                (equal (car (caddr ,next)) (acl2::tp-get :owner ,finished))
                (not (acl2::tp-get :tx ,finished))
                (s03-saved-transmit-state-matches-reference-p (car ,next) (cadddr (cddddr ,next)) nil)))
         :hints (("Goal"
                  :use (s03-the-released-iterative-slot-derives-both-retirement-argument-premises-from-entry
                        stories260k-fit03-a-related-released-iterative-slot-matches-all-128-source-clocks-through-retirement)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
