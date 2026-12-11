(in-package "SV")
(include-book "source-sampled-head-engine-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-head-schedule-has-the-required-retirement-contact-widths
  (implies (s03-four-state-words-fit-the-declared-widths-p
             *s03-head-contact-widths* (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s03-bit-contact-components-fit-p
                                      s03-four-state-words-fit-the-declared-widths-p)))))

(local (defthmd s03-an-active-physical-head-clock-has-one-live-and-the-saved-age
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (s03-head-saved-cursor prior))
       (age (nth 2 cursor)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (and (unsigned-byte-p 7 age)
           (equal (s03-measured-paths *s03-exponential-request-input-paths* pre)
                  (list 1 age (if (equal (cadr cursor) 98) 0 6))))))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
                 s03-a-released-live-head-clock-exposes-its-exact-clear-or-tied-mac-opcode
                 (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-head-schedule-has-the-required-retirement-contact-widths
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-released-head-contacts-fix-the-retirement-clock
                            (env (s03-source-edge-environment prior pins common))
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-head-live-cursor-p s03-released-head-state-p
                                        s03-head-reset-released-and-not-cancelled-p s03-head-contact
                                        s03-measured-paths nth len true-listp cons-equal car-cons cdr-cons
                                        unsigned-byte-p integer-range-p (:e expt) (:e svar) (:e zp)
                                        (:e binary-+) (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-a-released-live-head-clock-keeps-the-exponential-response-safe
  (b* ((common (s260-source-configuration))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (and (bitp (car pin)) (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre)
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p (mv-nth 0 (s03-trained-work-edge prior pin)))))
  :hints (("Goal"
           :use ((:instance s03-an-active-physical-head-clock-has-one-live-and-the-saved-age
                            (pins pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-measured-exponential-request-fires-exactly-on-a-live-age-one-lookup
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))
                            (live 1) (age (nth 2 (s03-head-saved-cursor prior)))
                            (op (if (equal (cadr (s03-head-saved-cursor prior)) 98) 0 6)))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (pins pin) (common (s260-source-configuration)))
                 stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant)
           :in-theory (union-theories '(s03-head-reset-released-and-not-cancelled-p
                                        (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-valid-head-prefix-has-no-tail-when-only-one-clock-remains
  (implies (and (consp pins) (<= (len pins) 1)) (not (consp (cdr pins))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len)))))

(local (defthmd s03-a-valid-exponential-head-cursor-has-busy-one
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-the-empty-exponential-head-prefix-keeps-its-state
  (implies (not (consp pins))
    (equal (mv-nth 0 (s03-run-measured-head-score-clocks pins prior common)) prior))
  :hints (("Goal"
           :expand ((s03-run-measured-head-score-clocks pins prior common))
           :in-theory (union-theories '(endp atom mv-nth car-cons (:e zp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-head-prefix-preserves-the-saved-exponential-response
  (b* (((mv last & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (equal common (s260-source-configuration))
                  (s03-saved-exponential-response-is-safe-p prior)
                  (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0) released)
      (s03-saved-exponential-response-is-safe-p last)))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-run-measured-head-score-clocks)
                                          s03-a-valid-exponential-head-cursor-has-busy-one s03-the-empty-exponential-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-run-measured-head-score-clocks pins prior common) (acl2::tp-pins-p pins))
           :use ((:instance stories260k-fit03-a-released-live-head-clock-keeps-the-exponential-response-safe
                            (pin (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 s03-a-valid-head-prefix-has-no-tail-when-only-one-clock-remains)
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-head-budget-and-score-count-correct-p s03-a-valid-exponential-head-cursor-has-busy-one
                                          s03-the-empty-exponential-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-released-binary-head-prefix-preserves-the-saved-exponential-response
  (let ((common (s260-source-configuration)) (cursor (s03-head-saved-cursor prior)))
    (implies (and (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-saved-exponential-response-is-safe-p prior)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (s03-saved-exponential-response-is-safe-p (s03-service-state-after-pins pins prior common))))
  :hints (("Goal"
           :use ((:instance s03-the-head-prefix-preserves-the-saved-exponential-response
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
                            (common (s260-source-configuration))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
