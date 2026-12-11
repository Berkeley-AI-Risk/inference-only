(in-package "SV")
(include-book "source-sampled-head-clear-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-clear-copy-latch-ready-p (saved)
  (let ((cursor (s03-head-saved-cursor saved)))
    (implies (and (equal (cadr cursor) 98) (<= 3 (nth 2 cursor)))
      (equal (nth 8 (s03-physical-head-mac-registers saved)) 0))))

(local (defthmd s03-the-clear-clock-latch-is-the-saved-word-in-each-work-snapshot
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "simple_value" pre) (nth 8 (s03-physical-head-mac-registers prior)))
         (equal (s03-head-contact "simple_value" post) (nth 8 (s03-physical-head-mac-registers next)))))
  :hints (("Goal"
           :use stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
           :in-theory (e/d (s03-head-contact s03-measured-paths nth)
                           (s03-work-edge s03-source-edge-environment s03-physical-head-mac-registers svex-env-lookup))
           :do-not-induct t))))

(defthmd s03-a-released-configured-copy-clock-with-a-canonical-clear-cursor-exposes-the-actual-clear-state
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 98 age row 0 0))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre))
      (s03-released-head-state-p pre 98 age row 0)))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge)
           :in-theory (union-theories '(s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-each-released-clear-clock-establishes-the-zero-copy-latch-before-retirement
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 98 age row 0 0))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                  (s03-clear-copy-latch-ready-p prior))
      (and (s03-clear-copy-latch-ready-p next)
           (implies (equal age 7) (equal (s03-head-contact "simple_value" pre) 0)))))
  :hints (("Goal"
           :use (s03-a-released-configured-copy-clock-with-a-canonical-clear-cursor-exposes-the-actual-clear-state
                 s03-the-clear-clock-latch-is-the-saved-word-in-each-work-snapshot
                 (:instance stories260k-fit03-released-nonfaulting-head-clocks-advance-the-saved-cursor
                            (pc 98) (column 0))
                 (:instance stories260k-fit03-a-released-clear-clock-exposes-only-its-immediate-issue-and-selected-zero-retirement-contacts
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-clear-copy-latch-ready-p s03-scheduled-head-clock
                                        unsigned-byte-p integer-range-p nth len car-cons cdr-cons
                                        (:e unsigned-byte-p) (:e zp) (:e binary-+) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
