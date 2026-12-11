(in-package "SV")
(include-book "source-sampled-head-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-service-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-two-sampler-phase-and-row-words-are-the-first-two-saved-fields
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-a-saved-phase-zero-gives-the-actual-idle-observer-phase-on-the-head-clock
  (let ((pre (mv-nth 1 (s03-trained-work-edge prior pin))))
    (implies (equal (car (s03-service-sampler-state prior)) 0)
      (equal (s260-pin '("sampler" . "phase") pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-two-sampler-phase-and-row-words-are-the-first-two-saved-fields
                            (words (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-trained-work-edge s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (post `(mv-nth 2 ,work))
       (base '((equal (car pin) 1) (bitp (cadr pin))
               (s03-head-live-cursor-p (s03-head-saved-cursor prior))
               (equal (car (s03-service-sampler-state prior)) 0)
               (s03-head-command-state-p prior sampled tx-cursor)
               (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
               (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (local (defthmd s03-the-related-head-command-header-provides-busy-and-zero-completion-to-the-observer
         (implies (and ,@base)
           (and (equal (s260-pin "core_busy" ,pre) 1) (equal (s260-pin "done" ,pre) 0)
                (s03-head-reset-released-and-not-cancelled-p ,pre)
                (equal (s260-pin "uart_tx" ,post) 1)))
         :hints (("Goal"
                  :use (stories260k-fit03-a-released-related-head-pin-preserves-command-state-and-idle-uart-through-score-retirement
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("core_busy" "done")) (env ,env)))
                  :in-theory (union-theories '(s03-head-command-state-p s03-physical-packet-header-state-p
                                               s03-configured-source-edge s03-measured-paths s260-pin
                                               car-cons cdr-cons cons-equal (:e endp) (:e svar)
                                               (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
         (implies (and ,@base)
           (and (s03-released-head-has-only-core-and-score-work-p ,pre)
                (equal (s260-pin-word (s260-pin "uart_tx" ,post) 1 nil) 1)))
         :hints (("Goal"
                  :use (s03-the-related-head-command-header-provides-busy-and-zero-completion-to-the-observer
                        s03-a-saved-phase-zero-gives-the-actual-idle-observer-phase-on-the-head-clock
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts (env ,env))
                        (:instance stories260k-fit03-either-physical-busy-contact-disables-append-step-launch-and-seed-write (env ,env))
                        (:instance stories260k-fit03-a-measured-busy-core-without-sampler-completion-blocks-append-and-the-tape-write
                                   (env ,env)))
                  :in-theory (union-theories '(s03-released-head-has-only-core-and-score-work-p s03-trained-work-edge
                                               s03-head-reset-released-and-not-cancelled-p s03-head-contact s03-measured-paths
                                               s260-pin car-cons cdr-cons cons-equal (:e endp) (:e svar) (:e s260-pin-word))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
