(in-package "SV")
(include-book "source-head-clock-offsets"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-split-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s03-the-first-clock-of-a-mac-row-has-the-budget-for-every-remaining-row
  (implies (unsigned-byte-p 9 row)
    (let ((entry (list 1 99 0 row 0 0)))
      (and (s03-head-live-cursor-p entry)
           (<= 512 (s03-head-clocks-left entry))
           (equal (s03-head-clocks-left entry) (* 512 (- 512 row))))))
  :hints (("Goal"
           :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left
                              unsigned-byte-p integer-range-p len nth))))

(defthmd s03-configured-row-prefix-and-suffix-states-compose
  (equal (s03-service-state-after-pins (append prefix suffix) prior common)
         (s03-service-state-after-pins suffix (s03-service-state-after-pins prefix prior common) common))
  :hints (("Goal"
           :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (e/d (s03-service-state-after-pins) (s03-configured-source-edge)))))

(defthm stories260k-fit03-a-released-mac-phase-splits-after-one-512-clock-physical-row
  (b* ((prefix (take 512 pins))
       (rest (nthcdr 512 pins))
       (mid (s03-service-state-after-pins prefix prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (true-listp pins) (equal (len pins) (* 512 (- 512 row)))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (true-listp prefix) (equal (len prefix) 512)
           (true-listp rest) (equal (len rest) (* 512 (- 511 row)))
           (mv-nth 2 (s03-run-measured-head-score-clocks prefix prior common))
           (mv-nth 2 (s03-run-measured-head-score-clocks rest mid common))
           (equal (s03-core-saved-fault mid) 0)
           (equal (s03-head-saved-cursor mid)
                  (if (equal row 511) '(0 99 0 0 0 0) (list 1 99 0 (1+ row) 0 0)))
           (equal (s03-service-state-after-pins rest mid common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use (s03-the-first-clock-of-a-mac-row-has-the-budget-for-every-remaining-row
                 (:instance acl2::append-of-take-and-nthcdr (n 512) (x pins))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 512 pins)) (b (nthcdr 512 pins)))
                 (:instance s03-configured-row-prefix-and-suffix-states-compose
                            (prefix (take 512 pins)) (suffix (nthcdr 512 pins)))
                 (:instance stories260k-fit03-the-actual-released-head-prefix-advances-the-cursor-by-its-exact-clock-length
                            (pins (take 512 pins)))
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor (s03-head-saved-cursor (s03-service-state-after-pins (take 512 pins) prior common)))
                            (row (1+ row)) (age 0) (lane 0)))
           :cases ((equal row 511))
           :in-theory (e/d (acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr
                            unsigned-byte-p integer-range-p)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins s03-head-saved-cursor
                            s03-core-saved-fault s03-head-live-cursor-p s03-head-clocks-left take nthcdr))))
  :rule-classes nil)
