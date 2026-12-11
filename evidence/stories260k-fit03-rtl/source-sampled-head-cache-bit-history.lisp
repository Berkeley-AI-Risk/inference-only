(in-package "SV")
(include-book "source-sampled-head-cache-bit-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-live-pin-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-live-head-cursor-projects-a-logit-program-counter-on-the-work-edge
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (s03-head-live-cursor-p (s03-head-saved-cursor prior))
      (or (equal (s03-head-contact "pc" pre) 98) (equal (s03-head-contact "pc" pre) 99))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (pins pin)))
           :in-theory (union-theories '(s03-head-live-cursor-p s03-measured-paths s03-head-contact
                                        cons-equal car-cons cdr-cons (:e endp) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-cache-preserving-head-prefix-has-busy-one
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-a-cache-preserving-head-prefix-with-one-clock-left-has-no-tail
  (implies (and (consp pins) (<= (len pins) 1)) (not (consp (cdr pins))))
  :hints (("Goal" :expand ((len pins) (len (cdr pins))) :in-theory (enable len)))))

(local (defthmd s03-an-empty-cache-preserving-head-prefix-keeps-its-state
  (implies (not (consp pins))
    (equal (mv-nth 0 (s03-run-measured-head-score-clocks pins prior common)) prior))
  :hints (("Goal"
           :expand ((s03-run-measured-head-score-clocks pins prior common))
           :in-theory (union-theories '(endp atom mv-nth car-cons (:e zp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-every-released-measured-head-prefix-frames-the-physical-cache-data
  (b* ((common (s260-source-configuration))
       ((mv last & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (member-eq bank '(:kc :vc)) (unsigned-byte-p 15 address) (unsigned-byte-p 4 bit)
                  (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0) released)
      (equal (s03-cache-flat-saved-bit bank address bit last)
             (s03-cache-flat-saved-bit bank address bit prior))))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-run-measured-head-score-clocks)
                                          s03-a-cache-preserving-head-prefix-has-busy-one
                                          s03-an-empty-cache-preserving-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-run-measured-head-score-clocks pins prior (s260-source-configuration)))
           :use ((:instance s03-a-live-head-cursor-projects-a-logit-program-counter-on-the-work-edge
                            (pin (car pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-physical-cache-data-bit-holds-on-each-logit-head-clock
                            (pin (car pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car pins)) (common (s260-source-configuration)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock
                            (pins (car pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 s03-a-cache-preserving-head-prefix-with-one-clock-left-has-no-tail)
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-budget-and-score-count-correct-p
                                          s03-a-cache-preserving-head-prefix-has-busy-one
                                          s03-an-empty-cache-preserving-head-prefix-keeps-its-state
                                          len endp atom car-cons cdr-cons (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthmd stories260k-fit03-every-released-configured-head-prefix-preserves-every-physical-cache-data-bit
  (let* ((common (s260-source-configuration)) (cursor (s03-head-saved-cursor prior)))
    (implies (and (member-eq bank '(:kc :vc)) (unsigned-byte-p 15 address) (unsigned-byte-p 4 bit)
                  (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (equal (s03-cache-flat-saved-bit bank address bit (s03-service-state-after-pins pins prior common))
             (s03-cache-flat-saved-bit bank address bit prior))))
  :hints (("Goal"
           :use (s03-every-released-measured-head-prefix-frames-the-physical-cache-data
                 (:instance stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
                            (common (s260-source-configuration))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
