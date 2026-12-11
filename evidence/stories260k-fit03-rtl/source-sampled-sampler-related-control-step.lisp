(in-package "SV")
(include-book "source-sampled-sampler-related-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-normalization-entry-to-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-sampler-before-its-terminal-clock-has-defined-active-coordinates
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (< 1 (s03-saved-local-sampler-clock-budget saved)))
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))
         (unsigned-byte-p 9 (cadr saved))
         (not (and (equal (car saved) 9) (equal (cadr saved) 511)))))
  :hints (("Goal"
           :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                              s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-one-related-active-command-clock-is-the-singleton-prefix-successor
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-configured-source-edge prior pin common))
       (work (s03-trained-work-edge prior pin))
       (reference (mv-nth 0 (acl2::ts-cycle pin edge rom sampled)))
       (cursor-next (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                      (s03-reference-transmit-word (s03-transmit-command (mv-nth 1 work))))))
    (implies (and (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (< 1 (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
                  (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (s03-release-sampling-without-clear-p pre)
           (s03-active-sampler-command-history-state-p next (1+ edge) reference cursor-next)
           (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state next))
                  (1- (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
                            (pins (list pin))))
           :in-theory (union-theories '(s03-run-active-sampler-command-history s03-released-uncleared-sampling-pin-prefix-p
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        car-cons cdr-cons cons-equal len nth
                                        (:e equal) (:e endp) (:e binary-+) (:e unary--) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (physical `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,work))
       (next `(mv-nth 0 ,work))
       (saved '(s03-service-sampler-state prior))
       (after `(s03-service-sampler-state ,next))
       (reference '(mv-nth 0 (acl2::ts-cycle pin edge rom sampled)))
       (tx-next `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                    (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base `((acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (< 1 (s03-saved-local-sampler-clock-budget ,saved))
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (local (defthmd s03-the-preterminal-command-and-parked-engine-relations-yield-the-real-sampler-controls
         (implies (and ,@base)
           (and (s03-release-sampling-without-clear-p (mv-nth 1 ,physical))
                (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                (s03-active-sampler-command-history-state-p ,next (1+ edge) ,reference ,tx-next)
                (s03-physical-core-engines-are-parked-p ,next)
                (equal (s03-saved-local-sampler-clock-budget ,after)
                       (1- (s03-saved-local-sampler-clock-budget ,saved)))))
         :hints (("Goal"
                  :use (s03-one-related-active-command-clock-is-the-singleton-prefix-successor
                        (:instance s03-a-sampler-before-its-terminal-clock-has-defined-active-coordinates (saved ,saved))
                        stories260k-fit03-the-defined-released-preterminal-sampler-has-only-sampler-work-and-keeps-the-core-engines-parked
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-trained-work-edge)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-preterminal-controls-and-command-successor-supply-the-numeric-pin-and-generator
         (implies (and ,@base)
           (and (s03-release-sampling-without-clear-p (mv-nth 1 ,physical))
                (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                (s03-active-sampler-command-history-state-p ,next (1+ edge) ,reference ,tx-next)
                (s03-physical-core-engines-are-parked-p ,next)
                (equal (s03-saved-local-sampler-clock-budget ,after)
                       (1- (s03-saved-local-sampler-clock-budget ,saved)))
                (unsigned-byte-p 64 (nth 13 ,after)) (unsigned-byte-p 64 (nth 14 ,after))
                (equal (acl2::tp-get :rng ,reference) (list (nth 13 ,after) (nth 14 ,after)))))
         :hints (("Goal"
                  :use (s03-the-preterminal-command-and-parked-engine-relations-yield-the-real-sampler-controls
                        (:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                   (saved ,next) (sampled ,reference)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-local-sampler-generator-defined-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
