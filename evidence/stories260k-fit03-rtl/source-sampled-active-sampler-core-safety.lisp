(in-package "SV")
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-numerically-ready-active-sampler-has-a-defined-nonzero-phase
  (implies (s03-sampled-numeric-timing-cut-ready-p saved)
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        member-equal (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (configured `(s03-configured-source-edge prior pin ,common))
       (next `(mv-nth 0 ,configured))
       (after `(mv-nth 1 ,configured)))
    `(progn
       (defthmd s03-a-released-uncancelled-active-sampler-clock-keeps-the-actual-core-safe-and-parked
         (implies (and (equal (car pin) 1)
                       (s03-sampled-numeric-timing-cut-ready-p (s03-service-sampler-state prior))
                       (s03-release-sampling-without-clear-p ,after)
                       (s03-physical-core-engines-are-parked-p prior) (s03-sampled-parked-core-safety-p prior))
           (and (s03-physical-core-engines-are-parked-p ,next) (s03-sampled-parked-core-safety-p ,next)))
         :hints (("Goal"
                  :use ((:instance s03-a-numerically-ready-active-sampler-has-a-defined-nonzero-phase
                                   (saved (s03-service-sampler-state prior)))
                        (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-measured-busy-sampler-disables-append-restart-and-seed-writes
                                   (env ,env))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("sample_busy" "clear" "append_ok" "start" "seed_write")) (env ,env))
                        (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                                   (pins pin) (common ,common))
                        stories260k-fit03-a-released-uncancelled-parked-clock-keeps-the-fault-iterative-and-exponential-invariants
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-release-sampling-without-clear-p
                                               s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                               (:e s03-known-measured-paths-p) (:e svar) (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))

(local (defthmd s03-a-valid-sampler-prefix-with-a-tail-must-be-preterminal-on-its-first-clock
  (implies (and (consp pins) (consp (cdr pins)) (<= (len pins) left))
    (and (< 1 left) (<= (len (cdr pins)) (1- left))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len)))))

(local (defthmd s03-a-binary-sampling-clock-with-measured-release-is-deasserted-on-the-input-pin
  (let* ((common (s260-source-configuration))
         (clock (s03-configured-source-edge prior pin common)))
    (implies (and (bitp (car pin)) (s03-release-sampling-without-clear-p (mv-nth 1 clock)))
      (equal (car pin) 1)))
  :hints (("Goal"
           :use ((:instance s03-the-work-clock-measures-the-binary-reset-input
                            (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n")) (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-release-sampling-without-clear-p
                                        s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-binary-released-sampling-prefix-through-the-last-clock-keeps-the-core-safe-and-parked
  (let* ((common (s260-source-configuration))
         (saved (s03-service-sampler-state prior))
         (after (s03-service-state-after-pins pins prior common)))
    (implies (and (acl2::tp-pins-p pins)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (<= (len pins) (s03-saved-local-sampler-clock-budget saved))
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
                  (s03-physical-core-engines-are-parked-p prior) (s03-sampled-parked-core-safety-p prior))
      (and (s03-physical-core-engines-are-parked-p after) (s03-sampled-parked-core-safety-p after))))
  :hints (("Goal" :induct (s03-service-state-after-pins pins prior (s260-source-configuration))
           :in-theory (union-theories '((:induction s03-service-state-after-pins) s03-service-state-after-pins
                                        s03-released-uncleared-sampling-pin-prefix-p acl2::tp-pins-p
                                        len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp)
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :use ((:instance s03-a-valid-sampler-prefix-with-a-tail-must-be-preterminal-on-its-first-clock
                            (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
                 (:instance s03-a-binary-sampling-clock-with-measured-release-is-deasserted-on-the-input-pin
                            (pin (car pins)))
                 (:instance s03-a-released-uncancelled-active-sampler-clock-keeps-the-actual-core-safe-and-parked
                            (pin (car pins)))
                 (:instance stories260k-fit03-a-released-preterminal-sampler-pin-maintains-the-parked-core-and-saved-generator-and-advances-the-budget
                            (pin (car pins))))
           :do-not-induct t)))
