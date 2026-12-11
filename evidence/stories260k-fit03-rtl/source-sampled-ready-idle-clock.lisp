(in-package "SV")
(include-book "source-sampled-ready-command-selection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-interruption-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-command-successors"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reusable-append-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-reusable-reply-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-reusable-ready-command-state-advances-the-typed-reference-packet-prefix
  (b* (((mv after & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (acl2::tp-pins-p (list pin))
                  (s03-sampled-continuation-ready-p source ghost reference cursor rom))
      (s03-settings-byte-list-p (acl2::tp-get :partial after))))
  :hints (("Goal"
           :use ((:instance s03-every-binary-reference-clock-keeps-an-aligned-receiver-and-a-typed-packet-prefix
                            (sampled reference) (receiver (s03-receiver-state source))))
           :in-theory (union-theories '(s03-sampled-continuation-ready-p s03-reusable-sampled-parked-state-p
                                        s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p
                                        s03-saved-parser-matches-reference-p s03-parser-prefix-matches-registers-p
                                        acl2::tp-pins-p bitp car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (source `(mv-nth 0 ,obs)) (owner `(mv-nth 2 ,obs)) (after `(mv-nth 0 ,cycle))
       (frame '(list prior edge ghost reference nil nil nil cursor))
       (next-cursor `(s03-sampled-interruption-cursor ,frame pin))
       (uart '(acl2::tp-get :tx reference))
       (clear '(acl2::s03-sampled-reference-receives-clear-p reference))
       (appendp '(s03-sampled-context-append-p reference))
       (settings '(s03-reference-accepts-settings-p reference))
       (step '(s03-sampled-context-step-p reference))
       (base `((acl2::tp-pins-p (list pin)) (s03-sampled-continuation-ready-p prior ghost reference cursor ,rom)))
       (matched `(s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost ,rom reference))
       (ready `(s03-sampled-continuation-ready-p ,source ,owner ,after ,next-cursor ,rom))
       (reply-proof `(:instance s03-a-reusable-sampled-reply-is-ready-to-resume-at-a-binary-history-boundary
                                (source ,source) (owner ,owner) (reference ,after) (cursor ,next-cursor) (rom ,rom)))
       (common-theory '(s03-sampled-interruption-cursor s03-sampled-continuation-ready-p
                        s03-sampled-context-append-p s03-sampled-context-step-p s03-trained-work-edge
                        acl2::tp-pins-p bitp car-cons cdr-cons (:e endp) (:e equal))))
    `(progn
       (local (defthmd s03-a-released-reply-clock-matches-and-leaves-the-exact-ready-service-boundary
         (implies (and ,@base (equal (car pin) 1) ,uart) (and ,matched ,ready))
         :hints (("Goal"
                  :use (,reply-proof
                        (:instance stories260k-fit03-a-binary-released-reply-clock-matches-and-keeps-the-next-command-state-reusable
                                   (pins pin) (rom ,rom))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin (sampled reference)))
                  :in-theory (union-theories ',common-theory (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-released-idle-nonstep-clock-matches-and-leaves-the-exact-ready-service-boundary
         (implies (and ,@base (equal (car pin) 1) (not ,uart) (not ,step))
           (and ,matched ,ready))
         :hints (("Goal"
                  :cases (,clear ,appendp ,settings)
                  :use (,reply-proof
                        (:instance s03-the-ready-idle-command-selectors-and-the-actual-decoder-have-the-same-acceptance-cases
                                   (source prior) (owner ghost) (rom ,rom))
                        (:instance stories260k-fit03-a-released-parked-clear-at-any-legal-tape-length-matches-and-starts-a-reusable-reply
                                   (pins pin) (rom ,rom))
                        (:instance stories260k-fit03-the-actual-legal-append-matches-and-starts-a-reusable-reply
                                   (pins pin) (rom ,rom))
                        (:instance stories260k-fit03-an-accepted-settings-command-matches-and-starts-a-reusable-reply (pins pin))
                        (:instance stories260k-fit03-an-incomplete-or-rejected-idle-packet-matches-and-keeps-the-service-reusable (pins pin))
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (sampled reference))
                        (:instance s03-a-reusable-ready-command-state-advances-the-typed-reference-packet-prefix
                                   (source prior) (rom ,rom)))
                  :in-theory (union-theories ',common-theory (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-any-ready-clock-other-than-a-released-idle-accepted-step-matches-and-leaves-a-ready-service
         (implies (and ,@base (or (equal (car pin) 0) ,uart (not ,step)))
           (and ,matched ,ready))
         :hints (("Goal"
                  :cases ((equal (car pin) 0) ,uart)
                  :use (s03-a-released-reply-clock-matches-and-leaves-the-exact-ready-service-boundary
                        s03-a-released-idle-nonstep-clock-matches-and-leaves-the-exact-ready-service-boundary
                        (:instance s03-a-binary-asserted-reset-restarts-at-an-actual-ready-service-boundary (rom ,rom)))
                  :in-theory (union-theories '(s03-sampled-interruption-cursor acl2::tp-pins-p bitp car-cons cdr-cons
                                               (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
