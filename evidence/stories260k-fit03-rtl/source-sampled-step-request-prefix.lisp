(in-package "SV")
(include-book "source-sampled-reusable-step-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-ready-command-selection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-finish-arithmetic-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-command-consumes-one-clock-at-a-natural-edge
  (implies (natp edge) (natp (1+ edge)))))

(defund s03-started-sampled-request-frame (prior pin edge ghost reference cursor)
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv source & owner) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv after & &) (acl2::ts-cycle pin edge rom reference))
       ((mv & pre &) (s03-trained-work-edge prior pin))
       (tape (acl2::tp-get :tape reference)) (cache (nfix (acl2::tp-get :cached reference)))
       (greedy (acl2::m5d-start-engine (acl2::tp-plan cache (- (len tape) cache)) edge after))
       (shadow (acl2::m5d-prefix-ram rom (take cache tape)))
       (tx (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
             (s03-reference-transmit-word (s03-transmit-command pre)))))
    (list source (1+ edge) owner after greedy shadow acl2::*m5d-head-writes* tx)))

(defund s03-finish-accepted-sampled-step (pins prior edge ghost reference cursor)
  (b* ((pin (car pins))
       (frame (s03-started-sampled-request-frame prior pin edge ghost reference cursor))
       ((mv used rest next-uart) (s03-finish-sampled-arithmetic-request (cdr pins) frame nil)))
    (mv (cons pin used) rest next-uart)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (pin '(car pins)) (rest '(cdr pins))
       (frame `(s03-started-sampled-request-frame prior ,pin edge ghost reference cursor))
       (arithmetic `(s03-finish-sampled-arithmetic-request ,rest ,frame nil))
       (tail '(acl2::s03-reference-greedy-tail (nfix (acl2::tp-get :cached reference)) (acl2::tp-get :tape reference))))
    `(defthmd stories260k-fit03-an-accepted-step-matches-its-real-command-through-exhaustion-or-reusable-service
       (implies (and (consp pins) (acl2::tp-pins-p pins) (natp edge) (equal (car ,pin) 1)
                     (not (acl2::tp-get :tx reference)) (s03-sampled-context-step-p reference)
                     (s03-sampled-continuation-ready-p prior ghost reference cursor ,rom))
         (b* (((mv used suffix next-uart) (s03-finish-accepted-sampled-step pins prior edge ghost reference cursor)))
           (and (consp used) (s03-sampled-service-prefix-p pins used suffix prior edge ghost reference next-uart ,rom))))
       :hints (("Goal"
                :use (s03-the-command-consumes-one-clock-at-a-natural-edge
                      (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins pins))
                      (:instance stories260k-fit03-the-actual-accepted-step-from-reusable-service-matches-and-starts-the-arithmetic-history
                                 (pin ,pin))
                      (:instance stories260k-fit03-the-sampled-request-arithmetic-and-head-match-until-a-reusable-boundary-or-exhaustion
                                 (pins ,rest) (frame ,frame) (tail ,tail) (marks nil))
                      (:instance s03-a-single-observed-clock-delivers-the-source-reference-owner-and-edge-at-its-exact-successor
                                 (pin ,pin) (source prior) (owner ghost) (rom ,rom))
                      (:instance s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
                                 (prefix (list ,pin)) (middle ,rest) (used (mv-nth 0 ,arithmetic))
                                 (rest (mv-nth 1 ,arithmetic)) (source prior) (owner ghost) (rom ,rom)
                                 (cursor (mv-nth 2 ,arithmetic))))
                :in-theory (union-theories '(s03-finish-accepted-sampled-step s03-started-sampled-request-frame
                                             s03-sampled-context-step-p s03-sampled-continuation-ready-p
                                             s03-trained-work-edge acl2::tp-pins-p bitp natp binary-append endp
                                             (:e subsetp-equal) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons mv-nth)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
