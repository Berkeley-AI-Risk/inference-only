(in-package "SV")
(include-book "source-sampled-reusable-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; The saved UART history starts empty at the physical reset edge.
(defund s03-sampled-interruption-cursor (frame pin)
  (if (equal (car pin) 0) nil
    (b* (((mv & pre &) (s03-trained-work-edge (car frame) pin)))
      (s14-uart-ghost-next (s03-saved-transmitter (car frame)) (cadddr (cddddr frame))
        (s03-reference-transmit-word (s03-transmit-command pre))))))

(defthmd s03-a-matched-arithmetic-or-sampling-interruption-restores-the-exact-ready-history-boundary
  (b* (((list source edge ghost reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((mv next & owner) (s03-observe-sampled-source-edge source pin edge ghost))
       ((mv after & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (acl2::tp-pins-p (list pin))
                  (or (equal (car pin) 0)
                      (and (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                           (acl2::s03-sampled-reference-receives-clear-p reference)))
                  (s03-source-and-reference-clocks-agree-p (list pin) source edge ghost rom reference)
                  (s03-matched-pre-head-interruption-successor-p frame pin))
      (s03-sampled-continuation-ready-p next owner after (s03-sampled-interruption-cursor frame pin) rom)))
  :hints (("Goal"
           :cases ((equal (car pin) 0))
           :use ((:instance s03-a-binary-asserted-reset-restarts-at-an-actual-ready-service-boundary
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame))
                            (reference (cadddr frame)) (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-any-matched-released-clear-with-a-parked-successor-starts-a-reusable-reply
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame))
                            (reference (cadddr frame)) (cursor (cadddr (cddddr frame))))
                 (:instance s03-a-reusable-sampled-reply-is-ready-to-resume-at-a-binary-history-boundary
                            (source (mv-nth 0 (s03-observe-sampled-source-edge (car frame) pin (cadr frame) (caddr frame))))
                            (owner (mv-nth 2 (s03-observe-sampled-source-edge (car frame) pin (cadr frame) (caddr frame))))
                            (reference (mv-nth 0 (acl2::ts-cycle pin (cadr frame) (acl2::stories260k-fixed-rom) (cadddr frame))))
                            (cursor (s03-sampled-interruption-cursor frame pin)) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-interruption-cursor s03-matched-pre-head-interruption-successor-p
                                        s03-trained-work-edge car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-interrupting-pin-precedes-the-exact-binary-suffix
  (implies (consp suffix)
    (equal (append (list (car suffix)) (cdr suffix)) suffix))
  :hints (("Goal" :in-theory (enable append)))))

(local (defthmd s03-the-prefix-advances-the-reset-clock-to-a-natural-edge
  (implies (natp start)
    (natp (+ start (len prefix))))))

(local (defthmd s03-one-more-clock-preserves-the-natural-edge
  (implies (natp edge)
    (natp (1+ edge)))))

(local (defthmd s03-a-single-matched-interruption-is-an-exact-service-prefix
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pin (car suffix))
       ((list source edge ghost reference) frame))
    (implies (and (consp suffix) (acl2::tp-pins-p suffix) (natp edge)
                  (or (equal (car pin) 0)
                      (and (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                           (acl2::s03-sampled-reference-receives-clear-p reference)))
                  (s03-source-and-reference-clocks-agree-p (list pin) source edge ghost rom reference)
                  (s03-matched-pre-head-interruption-successor-p frame pin))
      (s03-sampled-service-prefix-p suffix (list pin) (cdr suffix) source edge ghost reference
                                   (s03-sampled-interruption-cursor frame pin) rom)))
  :hints (("Goal"
           :use (s03-an-interrupting-pin-precedes-the-exact-binary-suffix
                 (:instance s03-one-more-clock-preserves-the-natural-edge (edge (cadr frame)))
                 (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins suffix))
                 (:instance s03-a-single-observed-clock-delivers-the-source-reference-owner-and-edge-at-its-exact-successor
                            (source (car frame)) (edge (cadr frame)) (owner (caddr frame)) (reference (cadddr frame))
                            (pin (car suffix)) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-matched-arithmetic-or-sampling-interruption-restores-the-exact-ready-history-boundary
                            (pin (car suffix))))
           :in-theory (union-theories '(s03-sampled-service-prefix-p natp car-cons cdr-cons
                                        (:e true-listp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-interrupting-reset-or-clear-returns-control-at-the-next-physical-pin
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list source edge owner reference & & & &) frame)
       (pin (car suffix))
       (at-stop (s03-source-and-reference-state-after-clocks prefix prior start ghost rom sampled)))
    (implies (and (true-listp prefix) (consp suffix) (acl2::tp-pins-p suffix) (natp start)
                  (equal (append prefix suffix) pins)
                  (equal source (car at-stop)) (equal edge (cadr at-stop))
                  (equal owner (caddr at-stop)) (equal reference (cadddr at-stop))
                  (s03-source-and-reference-clocks-agree-p (append prefix (list pin)) prior start ghost rom sampled)
                  (or (equal (car pin) 0)
                      (and (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                           (acl2::s03-sampled-reference-receives-clear-p reference)))
                  (s03-matched-pre-head-interruption-successor-p frame pin))
      (s03-sampled-service-prefix-p pins (append prefix (list pin)) (cdr suffix) prior start ghost sampled
                                   (s03-sampled-interruption-cursor frame pin) rom)))
  :hints (("Goal"
           :use (s03-the-prefix-advances-the-reset-clock-to-a-natural-edge
                 s03-a-single-matched-interruption-is-an-exact-service-prefix
                 (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                            (pins prefix) (edge start) (reference sampled) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                            (source prior) (edge start) (suffix (list (car suffix)))
                            (reference sampled) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
                            (middle suffix) (used (list (car suffix))) (rest (cdr suffix))
                            (source prior) (edge start) (owner ghost) (reference sampled)
                            (cursor (s03-sampled-interruption-cursor frame (car suffix))) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(natp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
