(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-idle-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-idle-successors-post-busy-contact-is-its-next-pre-contact
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & after &) (s03-work-edge (s03-source-edge-environment next pins common))))
    (equal (s260-pin "core_busy" post) (s260-pin "core_busy" after)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy")))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy"))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-contact-saved-state-check-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work)) (next `(mv-nth 0 ,work))
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (after `(mv-nth 0 ,clock)) (owner `(mv-nth 2 ,clock))
       (base '((equal (car pins) 1) (bitp (cadr pins)) (not (acl2::tp-get :tx reference))
               (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom))))
    `(progn
       (defthmd s03-a-released-idle-dispatch-without-clear-or-start-keeps-the-core-parked-and-unowned
         (implies (and ,@base (equal (s260-pin "start" ,pre) 0) (equal (s260-pin "clear" ,pre) 0))
           (and (s03-physical-core-engines-are-parked-p ,after)
                (s03-sampled-parked-core-safety-p ,after)
                (equal ,owner '(nil nil))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                                   (common ,common))
                        (:instance stories260k-fit03-a-released-uncancelled-parked-clock-keeps-the-fault-iterative-and-exponential-invariants
                                   (pin pins))
                        (:instance s03-an-idle-successors-post-busy-contact-is-its-next-pre-contact (common ,common))
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (prior ,next) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env (s03-source-edge-environment ,next pins ,common)))
                        (:instance s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
                                   (env ,env) (owner (car ghost)) (earlier-reads (cadr ghost))))
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-observe-sampled-source-edge s03-sampled-observer-next-ownership
                                               s03-measured-paths s260-pin cons-equal mv-nth binary-append car-cons cdr-cons
                                               (:e endp) (:e svar) (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd s03-a-released-idle-dispatch-without-clear-or-seed-write-preserves-the-idle-sampler-and-generator
         (implies (and ,@base (equal (s260-pin "clear" ,pre) 0) (equal (s260-pin "seed_write" ,pre) 0)
                       (bitp (s260-pin "append_ok" ,pre)))
           (and (equal (s03-service-sampler-state ,after) (s03-service-sampler-state prior))
                (equal (s03-saved-seed-and-generator ,after) (s03-saved-seed-and-generator prior))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                        (:instance s03-the-accepted-physical-append-clock-has-no-clear-seed-or-sampler-work (env ,env))
                        (:instance s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write (env ,env))
                        (:instance stories260k-fit03-a-released-physical-idle-sampler-with-both-writes-disabled-preserves-all-its-saved-words
                                   (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths '("rst_n" "clear" "seed_write" "score_write")))
                        (:instance s03-on-a-released-idle-source-clock-the-physical-generator-saved-words-do-not-change
                                   (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-parked-command-state-p
                                               s03-trained-work-edge s03-configured-source-edge s03-measured-paths s260-pin
                                               cons-equal car-cons cdr-cons bitp (:e endp) (:e svar)
                                               (:e s03-known-measured-paths-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
