(in-package "SV")
(include-book "source-sampled-head-interruption-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reentry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-commit-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (header-wait `(nth 9 (s03-measured-paths *s03-packet-inputs* ,configured)))
       (tape '(acl2::tp-get :tape reference))
       (seed '(acl2::tp-get :seed reference))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pin)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (after `(mv-nth 0 ,obs))
       (reference-after `(mv-nth 0 ,cycle))
       (cursor-after `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                       (s03-reference-transmit-word (s03-transmit-command ,pre)))))
    `(defthmd stories260k-fit03-a-clear-interrupting-the-related-live-head-matches-the-record-and-rewinds-the-session
       (implies (and (s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (acl2::s03-sampled-reference-receives-clear-p reference))
         (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,obs) ,reference-after
                                                (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
              (equal (mv-nth 1 ,cycle)
                     (list (list :invalidate edge) (list :rewind edge (acl2::ts-initial ,seed))))
              (not (mv-nth 2 ,cycle)) (not (mv-nth 2 ,obs))
              (s03-service-command-state-matches-reference-p ,after ,reference-after)
              (s03-saved-transmit-state-matches-reference-p ,after ,cursor-after
                                                             (acl2::tp-get :tx ,reference-after))
              (equal (s03-pre-head-saved-cursor ,after) *s03-sampled-reset-core-cursor*)
              (equal (s03-core-saved-fault ,after) 0)
              (equal (car (s03-service-sampler-state ,after)) 0)
              (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider ,after))
              (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root ,after))
              (not (acl2::tp-get :plan ,reference-after))
              (not (acl2::tp-get :phase ,reference-after))
              (s03-sampled-ready-cache-state-p ,after ,reference-after ,rom)))
       :hints (("Goal"
                :use (stories260k-fit03-related-live-head-clocks-supply-the-physical-parser-header-even-on-clear
                      (:instance stories260k-fit03-clear-reestablishes-the-cold-cache-invariant-from-an-arbitrary-running-core
                                 (pins pin) (rom ,rom) (sampled reference) (cursor tx-cursor)
                                 (physical-wait ,header-wait) (length (len ,tape))
                                 (core-busy 1) (sampler-busy 0) (winner 0))
                      (:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                                 (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled reference)))
                :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-head-command-state-p
                                             s03-sampled-ready-cache-state-p s03-trained-work-edge mv-nth
                                             car-cons cdr-cons (:e s03-typed-idle-engine-p) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
