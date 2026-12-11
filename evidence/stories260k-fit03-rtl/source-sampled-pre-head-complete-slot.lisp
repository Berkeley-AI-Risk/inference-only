(in-package "SV")
(include-book "source-sampled-pre-head-complete-fast-slot-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-slot-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (terminal `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (reference `(cadddr ,next))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom (cadddr ,terminal) marks))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11))))
    `(defthmd stories260k-fit03-every-related-released-arithmetic-slot-matches-its-actual-clocks-and-retirement
       (implies (and (s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
                     (s03-working-hold-command-frame-p ,frame)
                     (s03-saved-exponential-response-is-safe-p prior)
                     (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                     (true-listp hold-pins) (equal (len hold-pins) (if ,iterative 124 4))
                     (acl2::tp-pins-p ,pins)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled))
         (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
              (s03-working-hold-command-frame-p ,next)
              (s03-pre-head-retirement-cursor-p (s03-pre-head-saved-cursor (car ,next)) limit)
              (s03-sampled-pre-head-memory-matches-p (car ,next) ,rom ,reference
                 (car (cddddr ,next)) tail (cadr (cddddr ,next)) (caddr (cddddr ,next)) ,marks-next)
              (s03-all-marked-scalars-agree-p (car ,next) (acl2::tp-get :ram ,reference) ,marks-next)
              (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,next)))
              (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,next)))
              (equal (s03-service-sampler-state (car ,next)) (s03-service-sampler-state (car ,terminal)))
              (equal (car (caddr ,next)) (acl2::tp-get :owner ,reference))
              (not (acl2::tp-get :tx ,reference))
              (s03-saved-transmit-state-matches-reference-p (car ,next) (cadddr (cddddr ,next)) nil)))
       :hints (("Goal"
                :cases (,iterative)
                :use (stories260k-fit03-a-related-released-fast-instruction-matches-all-eight-clocks-and-the-retired-state
                      stories260k-fit03-a-related-released-root-or-divider-slot-matches-all-clocks-without-retirement-argument-assumptions
                      stories260k-fit03-a-related-released-root-or-divider-slot-reaches-the-actual-next-intake-or-head)
                :in-theory (theory 'minimal-theory)
                :do-not '(preprocess)
                :do-not-induct t)))))
