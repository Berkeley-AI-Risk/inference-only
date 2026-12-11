(in-package "SV")
(include-book "source-sampled-pre-head-released-partial-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-matched-pre-head-interruption-successor-p (frame pin)
  (b* (((list source edge ghost reference & & & tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((mv next & next-ghost) (s03-observe-sampled-source-edge source pin edge ghost))
       ((mv after & commit) (acl2::ts-cycle pin edge rom reference))
       ((mv & pre &) (s03-trained-work-edge source pin))
       (tx-after (s14-uart-ghost-next (s03-saved-transmitter source) tx-cursor
                   (s03-reference-transmit-word (s03-transmit-command pre)))))
    (and (not commit)
         (if (equal (car pin) 0)
             (s03-sampled-parked-service-matches-p next next-ghost after nil rom)
           (and (s03-related-parked-reply-state-p next next-ghost (acl2::tp-set :wait 0 after) tx-after rom)
                (assoc-equal :rx after) (assoc-equal :partial after)
                (equal (nfix (acl2::tp-get :wait after)) 0))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (at-stop `(s03-sampled-hold-frame-after-pins pins ,frame))
       (stop-ref `(cadddr ,at-stop))
       (age '(len pins))
       (code '(car (s14-progress-decode pc pos)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (start '(list 1 0 pc 0 i j k ell pos limit)))
    `(defthmd stories260k-fit03-a-partial-arithmetic-slot-and-its-interrupting-pin-match-to-the-parked-boundary
       (implies (and (s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
                     (s03-working-hold-command-frame-p ,frame)
                     (s03-saved-exponential-response-is-safe-p prior)
                     (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                     (true-listp pins) (<= ,age (if (member-equal ,code '(9 11)) 127 7))
                     (acl2::tp-pins-p pins)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge ,rom sampled)
                     (acl2::tp-pins-p (list pin))
                     (or (equal (car pin) 0) (acl2::s03-sampled-reference-receives-clear-p ,stop-ref)))
         (and (s03-source-and-reference-clocks-agree-p (append pins (list pin)) prior edge ghost ,rom sampled)
              (s03-matched-pre-head-interruption-successor-p ,at-stop pin)))
       :hints (("Goal"
                :use (stories260k-fit03-every-released-partial-arithmetic-slot-matches-and-reaches-its-interruptible-frame
                      (:instance stories260k-fit03-reset-or-clear-interrupting-a-related-pre-head-clock-matches-and-restores-the-command-boundary
                                 (frame ,at-stop) (age ,age) (idle ,idle))
                      (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                 (frame ,frame) (prefix pins) (suffix (list pin))))
                :in-theory (union-theories '(s03-matched-pre-head-interruption-successor-p car-cons cdr-cons (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
