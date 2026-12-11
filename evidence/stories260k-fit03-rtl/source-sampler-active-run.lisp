(in-package "SV")
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-release-sampling-without-clear-p (pre)
  (and (equal (svex-env-lookup "rst_n" pre) 1) (equal (svex-env-lookup "clear" pre) 0)))

(local (defthmd s03-measured-sampler-contacts-have-the-required-write-disabled-control-shape
  (implies (and (s03-release-sampling-without-clear-p pre)
                (equal (s03-measured-paths '("score_write" "seed_write") pre) '(0 0)))
    (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre)))
  :hints (("Goal"
           :in-theory (enable s03-release-sampling-without-clear-p s03-source-isolated-sampler-controls-p
                              s03-measured-paths nth)))))

(local (defthmd s03-a-parked-saved-core-has-a-parked-pre-edge-busy-contact
  (implies (equal (car (s03-head-saved-cursor prior)) 0)
    (equal (s03-head-contact "busy" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 0))
  :hints (("Goal"
           :use stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-width-correct-active-sampler-phase-is-a-defined-four-bit-nonzero-word
  (implies (s03-sampled-numeric-timing-cut-ready-p saved)
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        member-equal (:e unsigned-byte-p) (:e equal) (:e not))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-active-sampling-edge-keeps-the-core-parked-and-disables-sampler-input-writes
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common)))
    (implies (and (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p (s03-service-sampler-state prior))
                  (s03-release-sampling-without-clear-p pre))
      (and (equal (car (s03-head-saved-cursor next)) 0)
           (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre)))))
  :hints (("Goal"
           :use (s03-a-parked-saved-core-has-a-parked-pre-edge-busy-contact
                 (:instance s03-a-width-correct-active-sampler-phase-is-a-defined-four-bit-nonzero-word
                            (saved (s03-service-sampler-state prior)))
                 stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                 stories260k-fit03-active-sampler-and-idle-core-disable-restart-and-both-sampler-writes
                 (:instance s03-work-projection-preserves-the-source-state (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("score_write" "seed_write"))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-measured-sampler-contacts-have-the-required-write-disabled-control-shape
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p)
                                        (:e equal) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-prepared-score-bank-starts-the-full-source-clock-budget
  (implies (s03-local-sampling-entry-p scores saved)
    (and (s03-sampled-numeric-timing-cut-ready-p saved)
         (equal (s03-saved-local-sampler-clock-budget saved) 3138)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-entry-has-3138-clocks-left (bit-index (nth 17 saved))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget (:e member-equal)
                                        (:e equal) (:e not) (:e nth) (:e zp) nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-single-configured-edge-uses-the-saved-sampler-and-seven-observed-contacts
  (let* ((edge (s03-configured-source-edge prior pins common))
         (inputs (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 edge))))
    (equal (s03-service-sampler-state (mv-nth 0 edge))
           (s03-sampler-local-clock (s03-service-sampler-state prior) inputs acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                            (pins (list pins))))
           :in-theory (union-theories '(s03-sampler-contact-history s03-sampler-saved-state-history
                                        s03-sampler-local-state-history car-cons cdr-cons cons-equal (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-measured-active-controls-refine-the-local-uninterrupted-sampler-edge
  (let* ((edge (s03-configured-source-edge prior pins common)) (saved (s03-service-sampler-state prior))
         (inputs (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 edge))))
    (implies (and (s03-sampled-numeric-timing-cut-ready-p saved) (s03-source-isolated-sampler-controls-p inputs))
      (equal (s03-service-sampler-state (mv-nth 0 edge)) (s03-live-sampler-edge saved))))
  :hints (("Goal"
           :do-not '(preprocess)
           :use (s03-a-single-configured-edge-uses-the-saved-sampler-and-seven-observed-contacts
                 (:instance s03-sampler-clock-with-inactive-write-enables-is-independent-of-the-payloads
                            (saved (s03-service-sampler-state prior)) (rom acl2::*s03-packed-sampling-image*)
                            (seed (nth 3 (s03-measured-paths *s03-sampler-service-paths*
                                                           (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                            (index (nth 5 (s03-measured-paths *s03-sampler-service-paths*
                                                            (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                            (score (nth 6 (s03-measured-paths *s03-sampler-service-paths*
                                                            (mv-nth 1 (s03-configured-source-edge prior pins common)))))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-source-isolated-sampler-controls-p
                                        s03-typed-sampler-registers-p s03-live-sampler-edge)
                                      (theory 'minimal-theory))))))

(defun s03-released-uncleared-sampling-pin-prefix-p (pins prior common)
  (if (endp pins) t
    (b* (((mv next pre &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-release-sampling-without-clear-p pre)
           (s03-released-uncleared-sampling-pin-prefix-p (cdr pins) next common)))))

(local (defthmd s03-a-released-active-source-clock-consumes-one-sampler-clock
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-service-sampler-state prior))
       (left (s03-saved-local-sampler-clock-budget saved))
       (after (s03-service-sampler-state next)))
    (implies (and (equal (car (s03-head-saved-cursor prior)) 0) (<= 1 left)
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-release-sampling-without-clear-p pre))
      (and (s03-live-sampler-phase-p saved)
           (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
           (equal (car (s03-head-saved-cursor next)) 0)
           (equal after (s03-live-sampler-edge saved))
           (equal (s03-saved-local-sampler-clock-budget after) (1- left))
           (implies (< 1 left) (s03-sampled-numeric-timing-cut-ready-p after)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-active-sampling-edge-keeps-the-core-parked-and-disables-sampler-input-writes
                 s03-measured-active-controls-refine-the-local-uninterrupted-sampler-edge
                 (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                            (clocks 1) (saved (s03-service-sampler-state prior))))
           :expand ((s03-run-uninterrupted-sampler 1 (s03-service-sampler-state prior))
                    (s03-run-uninterrupted-sampler 0 (s03-live-sampler-edge (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p (:e zp) (:e natp)
                                        (:e binary-+) (:e equal) (:e not) (:e <))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-released-and-uncleared-source-sampling-prefixes-establish-the-measured-active-history
  (let* ((saved (s03-service-sampler-state prior))
         (left (s03-saved-local-sampler-clock-budget saved))
         (final (s03-service-state-after-pins pins prior common)))
    (implies (and (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p saved) (<= (len pins) left))
      (and (s03-active-isolated-sampler-input-history-p (s03-sampler-contact-history pins prior common) saved)
           (equal (car (s03-head-saved-cursor final)) 0)
           (equal (s03-service-sampler-state final) (s03-run-uninterrupted-sampler (len pins) saved)))))
  :hints (("Goal"
           :induct (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
           :in-theory (e/d (s03-live-sampler-edge)
                           (s03-configured-source-edge s03-saved-local-sampler-clock-budget
                               s03-release-sampling-without-clear-p s03-sampled-numeric-timing-cut-ready-p
                               s03-source-isolated-sampler-controls-p s03-service-sampler-state
                               s03-live-sampler-phase-p s03-head-saved-cursor s03-sampler-local-clock)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-active-source-clock-consumes-one-sampler-clock (pins (car pins))))
           :cases ((consp (cdr pins)))
           :expand ((s03-run-uninterrupted-sampler 1 (s03-service-sampler-state prior))
                    (s03-run-uninterrupted-sampler 0 (s03-service-sampler-state prior))
                    (s03-run-uninterrupted-sampler 0 (s03-live-sampler-edge (s03-service-sampler-state prior))))))
  :rule-classes nil)

(defthm stories260k-fit03-a-prepared-sampler-with-a-parked-core-selects-the-reference-token-on-a-released-uncleared-run
  (let* ((saved (s03-service-sampler-state prior))
         (after (car (last (s03-sampler-saved-state-history pins prior common)))))
    (implies (and (equal (len pins) 3138) (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-local-sampling-entry-p scores saved)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common))
      (equal (nth 2 after)
             (car (acl2::ts-sample (s03-signed-score-words scores)
                                  acl2::*s03-source-sampling-image* (list (nth 13 saved) (nth 14 saved)))))))
  :hints (("Goal"
           :use ((:instance s03-prepared-score-bank-starts-the-full-source-clock-budget
                            (saved (s03-service-sampler-state prior)))
                 stories260k-fit03-released-and-uncleared-source-sampling-prefixes-establish-the-measured-active-history
                 stories260k-fit03-3138-released-active-source-edges-give-the-reference-token-from-a-prepared-score-bank)
           :in-theory (union-theories '((:e equal) (:e <) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
