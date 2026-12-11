(in-package "SV")
(include-book "source-sampled-head-engine-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-live-pin-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-binary-measured-released-head-clock-has-the-real-reset-pin-released
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (bitp (car pins)) (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (car pins) 1)))
  :hints (("Goal"
           :use (s03-the-work-clock-measures-the-binary-reset-input
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-head-reset-released-and-not-cancelled-p s03-measured-paths s03-head-contact
                                        s260-pin cons-equal car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-valid-head-cursor-has-busy-one
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-a-head-prefix-with-one-clock-left-has-no-nonempty-tail
  (implies (and (consp pins) (<= (len pins) 1)) (not (consp (cdr pins))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len)))))

(local (defthmd s03-an-empty-work-head-prefix-keeps-its-state
  (implies (not (consp pins))
    (equal (mv-nth 0 (s03-run-measured-head-score-clocks pins prior common)) prior))
  :hints (("Goal"
           :expand ((s03-run-measured-head-score-clocks pins prior common))
           :in-theory (union-theories '(endp atom mv-nth car-cons (:e zp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-every-released-measured-head-prefix-holds-each-typed-idle-engine
  (b* (((mv last & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs)
                  (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0) released)
      (equal (s03-iterative-engine-saved engine last) regs)))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-run-measured-head-score-clocks)
                                          s03-a-valid-head-cursor-has-busy-one s03-an-empty-work-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-run-measured-head-score-clocks pins prior common) (acl2::tp-pins-p pins))
           :use ((:instance s03-a-binary-measured-released-head-clock-has-the-real-reset-pin-released (pins (car pins)))
                 (:instance stories260k-fit03-each-released-head-clock-frames-the-typed-idle-divider-and-root-registers
                            (pins (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 s03-a-head-prefix-with-one-clock-left-has-no-nonempty-tail)
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-budget-and-score-count-correct-p s03-a-valid-head-cursor-has-busy-one
                                          s03-an-empty-work-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-released-binary-head-prefix-preserves-the-physical-idle-engine-registers
  (let ((cursor (s03-head-saved-cursor prior)))
    (implies (and (member-eq engine '(:root :divider))
                  (s03-typed-idle-engine-p engine (s03-iterative-engine-saved engine prior))
                  (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (equal (s03-iterative-engine-saved engine (s03-service-state-after-pins pins prior common))
             (s03-iterative-engine-saved engine prior))))
  :hints (("Goal"
           :use (s03-every-released-measured-head-prefix-holds-each-typed-idle-engine
                 stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
