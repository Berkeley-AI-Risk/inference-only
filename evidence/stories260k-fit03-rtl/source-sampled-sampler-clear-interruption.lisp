(in-package "SV")
(include-book "source-sampled-clear-related-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reentry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-commit-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-active-related-sampler-has-a-defined-nonzero-phase-and-an-idle-core-busy-bit
  (implies (s03-active-sampler-command-history-state-p prior edge sampled cursor)
    (and (equal (car (s03-pre-head-saved-cursor prior)) 0)
         (unsigned-byte-p 4 (car (s03-service-sampler-state prior)))
         (not (equal (car (s03-service-sampler-state prior)) 0))))
  :hints (("Goal"
           :use s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
           :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-sampled-numeric-timing-cut-ready-p
                                        s03-live-sampler-phase-p member-equal
                                        car-cons cdr-cons (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (seed '(acl2::tp-get :seed sampled))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pin)))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cycle `(acl2::ts-cycle pin edge ,rom sampled))
       (after `(mv-nth 0 ,obs))
       (reference-after `(mv-nth 0 ,cycle))
       (cursor-after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                       (s03-reference-transmit-word (s03-transmit-command ,pre)))))
    `(defthmd stories260k-fit03-a-clear-during-active-sampling-preempts-commit-and-restores-the-empty-session
       (implies (and (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (acl2::s03-sampled-reference-receives-clear-p sampled))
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
                :use (s03-an-active-related-sampler-has-a-defined-nonzero-phase-and-an-idle-core-busy-bit
                      (:instance stories260k-fit03-a-related-clear-clock-derives-the-physical-header-with-completion-suppressed
                                 (reference sampled))
                      (:instance stories260k-fit03-clear-reestablishes-the-cold-cache-invariant-from-an-arbitrary-running-core
                                 (pins pin) (rom ,rom)
                                 (physical-wait (nth 5 (s03-saved-parser-and-counters prior))) (length (len ,tape))
                                 (core-busy 0) (sampler-busy 1) (winner 0))
                      (:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                                 (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled)))
                :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-sampled-ready-cache-state-p
                                             s03-trained-work-edge mv-nth car-cons cdr-cons
                                             (:e s03-typed-idle-engine-p) (:e bitp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
