(in-package "SV")
(include-book "source-sampled-pre-head-fast-result-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-fast-terminal-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-fast-slot-binary-pins-split-at-the-last-clock
  (implies (and (true-listp before) (acl2::tp-pins-p (append before (list pin))))
    (and (acl2::tp-pins-p before) (bitp (cadr pin))))
  :hints (("Goal" :induct (len before)
           :in-theory (enable acl2::tp-pins-p len true-listp)))))

(local (defthmd s03-the-fast-reference-retirement-pin-qualifies-reset-and-clear
  (implies (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom reference)
    (and (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        car-cons cdr-cons endp) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-fast-slot-required-opening-coordinates-follow-from-the-reached-cursor
  (implies (and (s03-matched-pre-issue-intake-frame-p frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
                (<= pc 1))
    (and (natp pos) (equal j 0) (equal k 0) (equal ell 0)
         (implies (equal pc 0) (equal i 0))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 i j k ell pos limit)))
                 stories260k-fit03-the-two-opening-instructions-have-the-required-intake-coordinates)
           :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p
                                        unsigned-byte-p integer-range-p natp
                                        true-listp len nth car-cons cdr-cons
                                        (:e expt) (:e equal) (:e zp) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-fast-terminal-coordinate-and-measured-quiet-pin-establish-the-actual-successor-shape
  (b* (((list prior) frame)
       (common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc 7 i j k ell pos limit) tail marks idle)
                  (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (equal (car pin) 1) (bitp (cadr pin))
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (s03-pre-head-retirement-cursor-p
        (s03-pre-head-saved-cursor (car (s03-sampled-hold-frame-step pin frame))) limit)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-actual-quiet-retirement-clock-advances-the-saved-source-cursor-to-intake-or-head (age 7)))
           :in-theory (union-theories '(s03-matched-sampled-hold-frame-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-fast-transaction-value-is-the-fourth-field
  (equal (nth 3 transaction) (cadddr transaction))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (retire `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (ref `(cadddr ,retire)) (saved `(car ,retire))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (finished `(cadddr ,next))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom ,ref marks))
       (code '(car (s14-progress-decode pc pos)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,saved retire-pin (s260-source-configuration)))))
       (common-start `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
                       (s03-working-hold-command-frame-p ,frame)
                       (s03-saved-exponential-response-is-safe-p prior)
                       (not (member-equal ,code '(9 11)))
                       (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                       (true-listp hold-pins) (equal (len hold-pins) 4)))
       (base `(,@common-start (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (release `((acl2::tp-pins-p ,before)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,before edge ,rom sampled)
                  (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                  (not (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(progn
       (local (defthmd s03-the-released-fast-slot-splits-into-the-binary-prefix-and-terminal-pin
         (implies (and ,@base) (and ,@release))
         :hints (("Goal"
                  :use ((:instance s03-fast-slot-binary-pins-split-at-the-last-clock (before ,before) (pin retire-pin))
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-the-fast-reference-retirement-pin-qualifies-reset-and-clear
                                   (pin retire-pin) (edge (cadr ,retire)) (rom ,rom) (reference ,ref)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p car-cons cdr-cons endp
                                               binary-append true-listp (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-fast-prefix-retains-the-typed-logical-tape-at-retirement
         (implies (and ,@common-start ,@release)
           (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-pre-head-prefix-keeps-the-exact-tape-and-transaction-before-retirement
                                   (frame ,frame) (pins ,before)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p binary-append len endp
                                               car-cons cdr-cons (:e equal) (:e <) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-fast-prefix-and-terminal-pin-have-the-measured-reference-result
         (implies (and ,@common-start ,@release)
           (equal (s03-head-contact "result" ,pre)
                  (loghead 64 (cadddr (acl2::s03-sampled-decoded-transaction ,rom ,ref)))))
         :hints (("Goal"
                  :use ((:instance s03-the-fast-slot-required-opening-coordinates-follow-from-the-reached-cursor (frame ,frame))
                        stories260k-fit03-the-related-fast-retirement-pin-stores-the-exact-retiring-reference-word)
                  :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-eight-fast-slot-pins-supply-all-conditions-at-the-exact-retirement
         (implies (and ,@base)
           (and (s03-matched-sampled-hold-frame-p ,retire (list 1 0 pc 7 i j k ell pos limit) tail marks ,idle)
                (s03-working-hold-command-frame-p ,retire)
                (s03-source-and-reference-clocks-agree-p ,before prior edge ghost ,rom sampled)
                (equal (car retire-pin) 1) (bitp (cadr retire-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref))
                (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
                (equal (s03-head-contact "result" ,pre)
                       (loghead 64 (cadddr (acl2::s03-sampled-decoded-transaction ,rom ,ref))))
                (s03-working-hold-command-frame-p (s03-sampled-hold-frame-step retire-pin ,retire))))
         :hints (("Goal"
                  :use (s03-the-released-fast-slot-splits-into-the-binary-prefix-and-terminal-pin
                        s03-the-fast-prefix-retains-the-typed-logical-tape-at-retirement
                        s03-the-fast-prefix-and-terminal-pin-have-the-measured-reference-result
                        s03-seven-released-related-fast-clocks-reach-the-actual-terminal-arithmetic-state
                        s03-the-related-fast-retirement-pin-derives-its-physical-header-and-command-successor)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-fast-instruction-matches-all-eight-clocks-and-the-retired-state
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,next)
                (s03-pre-head-retirement-cursor-p (s03-pre-head-saved-cursor (car ,next)) limit)
                (s03-sampled-pre-head-memory-matches-p (car ,next) ,rom ,finished
                   (car (cddddr ,next)) tail (cadr (cddddr ,next)) (caddr (cddddr ,next)) ,marks-next)
                (s03-all-marked-scalars-agree-p (car ,next) (acl2::tp-get :ram ,finished) ,marks-next)
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,next)))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,next)))
                (equal (s03-service-sampler-state (car ,next)) (s03-service-sampler-state ,saved))
                (equal (car (caddr ,next)) (acl2::tp-get :owner ,finished))
                (not (acl2::tp-get :tx ,finished))
                (s03-saved-transmit-state-matches-reference-p (car ,next) (cadddr (cddddr ,next)) nil)))
         :hints (("Goal"
                  :use (s03-the-eight-fast-slot-pins-supply-all-conditions-at-the-exact-retirement
                        (:instance stories260k-fit03-the-measured-fast-terminal-frame-matches-the-service-record-and-restores-both-idle-engines
                                   (frame ,retire) (pin retire-pin) (idle ,idle))
                        (:instance s03-the-fast-terminal-coordinate-and-measured-quiet-pin-establish-the-actual-successor-shape
                                   (frame ,retire) (pin retire-pin) (idle ,idle))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (prior ,saved) (edge (cadr ,retire)) (ghost (caddr ,retire)) (sampled ,ref) (pin retire-pin))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin))))
                  :expand ((s03-sampled-hold-frame-after-pins (list retire-pin) ,retire)
                           (:free (updated) (s03-sampled-hold-frame-after-pins nil updated)))
                  :in-theory (union-theories '(s03-the-fast-transaction-value-is-the-fourth-field
                                               car-cons cdr-cons endp (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
