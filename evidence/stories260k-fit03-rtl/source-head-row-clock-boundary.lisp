(in-package "SV")
(include-book "source-head-configured-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-sampler-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (defthm s03-a-full-logit-row-start-has-at-least-512-clocks-left
  (implies (unsigned-byte-p 9 row)
    (let ((cursor (list 1 99 0 row 0 0)))
      (and (s03-head-live-cursor-p cursor)
           (<= 512 (s03-head-clocks-left cursor))
           (equal (s03-head-clocks-left cursor) (- 262144 (* 512 row))))))
  :hints (("Goal"
           :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left
                              unsigned-byte-p integer-range-p len nth)))
  :rule-classes nil))

(local (defthm s03-the-extracted-row-prefix-has-not-yet-written-a-score
  (let* ((entry (list 1 99 0 row 0 0))
         (end (mv-nth 0 (s03-run-head-score-clocks 511 entry)))
         (indices (mv-nth 1 (s03-run-head-score-clocks 511 entry))))
    (implies (unsigned-byte-p 9 row)
      (and (equal end (list 1 99 7 row 63 0))
           (equal (len indices) 0))))
  :hints (("Goal"
           :use (s03-a-full-logit-row-start-has-at-least-512-clocks-left
                 (:instance stories260k-fit03-each-extracted-head-prefix-uses-consecutive-score-indices
                            (clocks 511) (cursor (list 1 99 0 row 0 0)))
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor (mv-nth 0 (s03-run-head-score-clocks 511 (list 1 99 0 row 0 0))))
                            (age 7) (lane 63)))
           :in-theory (e/d (s03-head-scores-already-written unsigned-byte-p integer-range-p)
                           (s03-head-live-cursor-p s03-head-clocks-left s03-run-head-score-clocks
                            s03-score-indices-in-order-p))))
  :rule-classes nil))

(defthm stories260k-fit03-the-first-511-clocks-of-a-released-logit-row-reach-the-retirement-edge-before-any-score-write
  (b* ((entry (s03-head-saved-cursor prior))
       (out (s03-service-state-after-pins pins prior common))
       (controls (s03-sampler-contact-history pins prior common)))
    (implies (and (equal entry (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row)
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (len pins) 511)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (equal (s03-head-saved-cursor out) (list 1 99 7 row 63 0))
           (equal (s03-core-saved-fault out) 0)
           (equal (len (s03-sampler-observed-write-indices controls)) 0))))
  :hints (("Goal"
           :use (s03-a-full-logit-row-start-has-at-least-512-clocks-left
                 s03-the-extracted-row-prefix-has-not-yet-written-a-score
                 stories260k-fit03-the-actual-released-head-prefix-advances-the-cursor-by-its-exact-clock-length
                 stories260k-fit03-the-source-head-and-sampler-agree-on-the-score-index-history
                 stories260k-fit03-released-head-prefix-uses-the-extracted-cursor-and-score-indices
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor (s03-head-saved-cursor (s03-service-state-after-pins pins prior common)))
                            (age 7) (lane 63)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-head-live-cursor-p s03-head-clocks-left s03-run-head-score-clocks
                            s03-run-measured-head-score-clocks s03-head-saved-cursor s03-core-saved-fault
                            s03-work-edge s03-source-edge-environment s03-service-state-after-pins
                            s03-sampler-contact-history s03-sampler-observed-write-indices))))
  :rule-classes nil)
