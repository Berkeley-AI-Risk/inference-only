(in-package "SV")
(include-book "source-sampler-precommit-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-write-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-preterminal-sampler-budget-defines-the-nonidle-phase-and-row
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (< 1 (s03-saved-local-sampler-clock-budget saved)))
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))
         (unsigned-byte-p 9 (cadr saved)) (not (and (equal (car saved) 9) (equal (cadr saved) 511)))))
  :hints (("Goal"
           :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                              s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                              unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-source-and-work-projections-read-identical-sampler-release-contacts
  (equal (s03-measured-paths '("rst_n" "clear") (mv-nth 1 (s03-work-edge env)))
         (s03-measured-paths '("rst_n" "clear") (mv-nth 1 (s03-source-edge env))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("rst_n" "clear")))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths '("rst_n" "clear")))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-low-equations '("rst_n" "clear")))
                            (ys (s03-service-low-equations '("rst_n" "clear")))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s03-work-low-equations) (:e s03-service-low-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-current-configured-sampler-release-also-releases-the-work-observer
  (b* ((common (s260-source-configuration))
       ((mv & release &) (s03-configured-source-edge prior pins common))
       ((mv & pre &) (s03-trained-work-edge prior pins)))
    (implies (s03-release-sampling-without-clear-p release)
      (and (equal (svex-env-lookup "rst_n" pre) 1) (equal (svex-env-lookup "clear" pre) 0))))
  :hints (("Goal"
           :use ((:instance s03-the-source-and-work-projections-read-identical-sampler-release-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-trained-work-edge
                                        s03-release-sampling-without-clear-p s03-measured-paths
                                        car-cons cdr-cons cons-equal (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-one-released-active-sampler-clock-before-the-terminal-phase-frames-the-tape
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-service-sampler-state prior))
       (remaining (s03-saved-local-sampler-clock-budget saved)))
    (implies (and (s03-release-sampling-without-clear-p pre)
                  (s03-sampled-numeric-timing-cut-ready-p saved) (< 1 remaining)
                  (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array next))
             (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))))
  :hints (("Goal"
           :use ((:instance s03-a-preterminal-sampler-budget-defines-the-nonidle-phase-and-row
                            (saved (s03-service-sampler-state prior)))
                 s03-current-configured-sampler-release-also-releases-the-work-observer
                 (:instance stories260k-fit03-the-physical-tape-write-is-disabled-on-a-released-defined-preterminal-sampler-phase
                            (common (s260-source-configuration)))
                 stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls)
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-one-released-sampler-clock-before-completion-keeps-the-core-parked-and-decreases-the-budget
  (b* (((mv next pre &) (s03-configured-source-edge prior pin common))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (remaining (s03-saved-local-sampler-clock-budget saved)))
    (implies (and (s03-release-sampling-without-clear-p pre)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p saved) (< 1 remaining))
      (and (equal (car (s03-head-saved-cursor next)) 0)
           (s03-sampled-numeric-timing-cut-ready-p after)
           (equal (s03-saved-local-sampler-clock-budget after) (1- remaining)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-released-and-uncleared-source-sampling-prefixes-establish-the-measured-active-history
                            (pins (list pin)))
                 (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                            (saved (s03-service-sampler-state prior)) (clocks 1)))
           :in-theory (union-theories '(s03-released-uncleared-sampling-pin-prefix-p s03-service-state-after-pins
                                        len (:e len) car-cons cdr-cons (:e endp) (:e natp) (:e zp) (:e equal)
                                        (:e <) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-precommit-prefix-leaves-at-least-two-clocks-and-a-smaller-tail
  (implies (and (consp pins) (< (len pins) remaining))
    (and (< 1 remaining) (< (len (cdr pins)) (1- remaining))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthm stories260k-fit03-every-released-active-sampling-prefix-ending-before-completion-preserves-the-whole-physical-tape
  (b* ((common (s260-source-configuration))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-state-after-pins pins prior common)))
    (implies (and (acl2::tp-pins-p pins) (unsigned-byte-p 11 probe)
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
                  (< (len pins) (s03-saved-local-sampler-clock-budget saved)))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array after))
             (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))))
  :hints (("Goal"
           :induct (s03-released-uncleared-sampling-pin-prefix-p pins prior (s260-source-configuration))
           :in-theory (set-difference-theories
                       (union-theories '(s03-released-uncleared-sampling-pin-prefix-p s03-service-state-after-pins
                                        (:induction s03-released-uncleared-sampling-pin-prefix-p)
                                        acl2::tp-pins-p len (:type-prescription len) endp atom (:e len) (:e zp) (:e <) (:e equal)
                                        (:e binary-+) (:e unary--) car-cons cdr-cons)
                                      (theory 'minimal-theory)) '(mv-nth)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-nonempty-precommit-prefix-leaves-at-least-two-clocks-and-a-smaller-tail
                            (remaining (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
                 (:instance s03-one-released-sampler-clock-before-completion-keeps-the-core-parked-and-decreases-the-budget
                            (pin (car pins)) (common (s260-source-configuration)))
                 (:instance s03-one-released-active-sampler-clock-before-the-terminal-phase-frames-the-tape
                            (pins (car pins))))
           :do-not-induct t))
  :rule-classes nil)
