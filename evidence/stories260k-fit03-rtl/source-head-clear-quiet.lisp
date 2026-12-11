(in-package "SV")
(include-book "source-head-sampler-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-clock-offsets"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-extracted-clear-phase-does-not-emit-a-logit
  (equal (len (mv-nth 1 (s03-run-head-score-clocks 4096 '(1 98 0 0 0 0)))) 0)
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-extracted-head-prefix-uses-consecutive-score-indices
                            (clocks 4096) (cursor '(1 98 0 0 0 0)))
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor (mv-nth 0 (s03-run-head-score-clocks 4096 '(1 98 0 0 0 0))))
                            (row 0) (age 0) (lane 0)))
           :in-theory (union-theories '(s03-head-scores-already-written (:e s03-head-live-cursor-p)
                                        (:e s03-head-clocks-left) (:e equal) (:e car) (:e cdr)
                                        (:e integerp) (:e nfix) (:e unsigned-byte-p)
                                        (:e binary-+) (:e binary-*) (:e <) (:e nth) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-4096-released-logit-clear-clocks-are-quiet-at-the-sampler-score-port
  (implies (and (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                (equal (s03-core-saved-fault prior) 0)
                (equal (len pins) 4096)
                (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
    (equal (len (s03-sampler-observed-write-indices (s03-sampler-contact-history pins prior common))) 0))
  :hints (("Goal"
           :use (s03-the-extracted-clear-phase-does-not-emit-a-logit
                 stories260k-fit03-released-head-prefix-uses-the-extracted-cursor-and-score-indices
                 stories260k-fit03-the-source-head-and-sampler-agree-on-the-score-index-history)
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left) (:e <) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
