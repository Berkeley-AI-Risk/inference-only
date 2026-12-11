(in-package "SV")
(include-book "source-head-configured-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-split-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun s03-tied-logit-pin-slots (count pins)
  (if (zp count) nil
    (cons (take 8 pins) (s03-tied-logit-pin-slots (1- count) (nthcdr 8 pins)))))

(defthmd s03-the-configured-row-partition-has-exactly-the-requested-slot-count
  (equal (len (s03-tied-logit-pin-slots count pins)) (nfix count)))

(local (defthmd s03-configured-row-segments-compose-at-the-physical-saved-state
  (equal (s03-service-state-after-pins (append a b) prior common)
         (s03-service-state-after-pins b (s03-service-state-after-pins a prior common) common))
  :hints (("Goal" :induct (s03-service-state-after-pins a prior common)
           :in-theory (e/d (s03-service-state-after-pins) (s03-configured-source-edge))))))

(local (defthmd s03-a-released-row-slot-keeps-the-reference-normalization-bank
  (implies (and (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) 0 row col)
                (s03-physical-normalization-matches-reference-p prior normalized tape))
    (s03-physical-normalization-matches-reference-p (s03-service-state-after-pins pins prior common) normalized tape))
  :hints (("Goal"
           :use ((:instance s03-a-released-tied-logit-pin-prefix-preserves-every-final-normalization-word
                            (age 0)
                            (probe (s03-physical-normalization-matches-reference-p-witness
                                     (s03-service-state-after-pins pins prior common) normalized tape)))
                 (:instance s03-physical-normalization-matches-reference-p-necc
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                    (s03-service-state-after-pins pins prior common) normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p
                       (s03-service-state-after-pins pins prior common) normalized tape))
           :in-theory (theory 'minimal-theory)))))

(local (defun s03-follow-the-physical-logit-row-slots (count pins prior col)
  (if (zp count) (list prior col)
    (s03-follow-the-physical-logit-row-slots
      (1- count) (nthcdr 8 pins)
      (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration))
      (1+ col)))))

(local (defthm s03-the-row-prefix-and-tail-retain-the-actual-clock-list-and-release-conditions
  (b* ((common (s260-source-configuration))
       (first (take 8 pins))
       (rest (nthcdr 8 pins))
       (mid (s03-service-state-after-pins first prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 99 0 row col 0))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 col)
                  (equal (s03-core-saved-fault prior) 0)
                  (true-listp pins) (<= 8 (len pins))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (equal (len first) 8) (true-listp first)
           (equal (len rest) (- (len pins) 8)) (true-listp rest)
           (mv-nth 2 (s03-run-measured-head-score-clocks first prior common))
           (mv-nth 2 (s03-run-measured-head-score-clocks rest mid common))
           (equal (s03-service-state-after-pins rest mid common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use ((:instance acl2::append-of-take-and-nthcdr (n 8) (x pins))
                 (:instance s03-head-slot-entry-has-at-least-eight-clocks-left (pc 99) (column col))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 8 pins)) (b (nthcdr 8 pins)) (common (s260-source-configuration)))
                 (:instance s03-configured-row-segments-compose-at-the-physical-saved-state
                            (a (take 8 pins)) (b (nthcdr 8 pins)) (common (s260-source-configuration))))
           :in-theory (e/d (acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins
                            s03-head-saved-cursor s03-core-saved-fault s03-head-live-cursor-p s03-head-clocks-left
                            s260-source-configuration take nthcdr))))
  :rule-classes nil))

(local (defund s03-row-pin-context-p (count pins prior row col normalized tape)
  (and (natp count) (true-listp pins) (equal (len pins) (* 8 count))
       (or (zp count)
           (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))))
             (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 col) (<= (+ col count) 64)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row col 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (s03-physical-normalization-matches-reference-p prior normalized tape)))))))

(local (defthmd s03-a-reference-normalization-lane-is-a-defined-word
  (implies (and (unsigned-byte-p 6 col)
                (s03-physical-normalization-matches-reference-p prior normalized tape))
    (unsigned-byte-p 16 (s03-physical-final-normalization-word col prior)))
  :hints (("Goal"
           :use ((:instance s03-physical-normalization-matches-reference-p-necc (lane col))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size 16) (bitops::size1 16)
                            (bitops::i (acl2::tp-read (list :n col) normalized (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '((:e nfix) (:e <)) (theory 'minimal-theory))))))

(local (defthm s03-a-row-context-provides-the-first-slot-and-the-smaller-row-context
  (b* ((common (s260-source-configuration))
       (first (take 8 pins))
       (rest (nthcdr 8 pins))
       (mid (s03-service-state-after-pins first prior common)))
    (implies (and (s03-row-pin-context-p count pins prior row col normalized tape) (not (zp count)))
      (and (true-listp first) (equal (len first) 8)
           (unsigned-byte-p 16 (s03-physical-final-normalization-word col prior))
           (s03-released-tied-logit-observations-p (s03-head-work-observations first prior common) 0 row col)
           (s03-row-pin-context-p (1- count) rest mid row (1+ col) normalized tape)
           (equal (s03-service-state-after-pins rest mid common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use (s03-the-row-prefix-and-tail-retain-the-actual-clock-list-and-release-conditions
                 s03-a-reference-normalization-lane-is-a-defined-word
                 (:instance stories260k-fit03-a-released-eight-clock-source-segment-exposes-one-complete-head-slot
                            (pins (take 8 pins)) (common (s260-source-configuration)) (pc 99) (column col))
                 (:instance stories260k-fit03-a-released-eight-clock-source-segment-passes-the-real-head-cursor-and-fault
                            (pins (take 8 pins)) (common (s260-source-configuration)) (pc 99) (column col))
                 (:instance s03-a-released-row-slot-keeps-the-reference-normalization-bank
                            (pins (take 8 pins)) (common (s260-source-configuration))))
           :cases ((equal count 1))
           :in-theory (e/d (s03-row-pin-context-p s03-head-next-slot-cursor
                            unsigned-byte-p integer-range-p)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins
                            s03-head-saved-cursor s03-core-saved-fault s03-physical-normalization-matches-reference-p
                            s03-physical-final-normalization-word s03-head-work-observations
                            s03-released-tied-logit-observations-p s260-source-configuration take nthcdr))))
  :rule-classes nil))

(local (defthmd s03-a-zero-slot-context-has-no-physical-clocks
  (implies (and (s03-row-pin-context-p count pins prior row col normalized tape) (zp count))
    (not (consp pins)))
  :hints (("Goal"
           :in-theory (e/d (s03-row-pin-context-p zp)
                           (s03-run-measured-head-score-clocks s03-head-saved-cursor s03-core-saved-fault
                            s03-physical-normalization-matches-reference-p s260-source-configuration))))))

(local (defthm s03-a-configured-row-evaluation-unfolds-just-the-first-complete-slot
  (let* ((common (s260-source-configuration))
         (mid (s03-service-state-after-pins first prior common))
         (tail (s03-run-configured-tied-logit-row rest mid row (+ 1 col))))
    (implies (and (true-listp first) (equal (len first) 8)
                  (unsigned-byte-p 16 (s03-physical-final-normalization-word col prior))
                  (s03-released-tied-logit-observations-p (s03-head-work-observations first prior common) 0 row col))
      (and (equal (mv-nth 2 (s03-run-configured-tied-logit-row (cons first rest) prior row col))
                  (mv-nth 2 tail))
           (equal (mv-nth 0 (s03-run-configured-tied-logit-row (cons first rest) prior row col))
                  (mv-nth 0 tail)))))
  :hints (("Goal"
           :expand ((s03-run-configured-tied-logit-row (cons first rest) prior row col))
           :in-theory (union-theories '(car-cons cdr-cons mv-nth (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthm s03-the-physical-row-context-reaches-the-configured-endpoint-with-every-slot-released
  (let* ((slots (s03-tied-logit-pin-slots count pins))
         (result (s03-run-configured-tied-logit-row slots prior row col)))
    (implies (s03-row-pin-context-p count pins prior row col normalized tape)
      (and (mv-nth 2 result)
           (equal (mv-nth 0 result) (s03-service-state-after-pins pins prior (s260-source-configuration))))))
  :hints (("Goal"
           :induct (s03-follow-the-physical-logit-row-slots count pins prior col)
           :in-theory (union-theories '(s03-tied-logit-pin-slots (:induction s03-follow-the-physical-logit-row-slots)
                                        (:e zp) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-row-context-provides-the-first-slot-and-the-smaller-row-context
                 (:instance s03-a-configured-row-evaluation-unfolds-just-the-first-complete-slot
                            (first (take 8 pins)) (rest (s03-tied-logit-pin-slots (1- count) (nthcdr 8 pins))))))
          ("Subgoal *1/1"
           :use (s03-a-zero-slot-context-has-no-physical-clocks)
           :expand ((s03-run-configured-tied-logit-row nil prior row col)
                    (s03-service-state-after-pins pins prior (s260-source-configuration)))
           :in-theory (union-theories '(s03-tied-logit-pin-slots mv-nth endp atom (:e zp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-the-routed-pin-segment-for-a-logit-row-supplies-each-physical-mac-window
  (b* ((common (s260-source-configuration))
       (slots (s03-tied-logit-pin-slots count pins))
       ((mv last & released) (s03-run-configured-tied-logit-row slots prior row col)))
    (implies (and (natp count) (true-listp pins) (equal (len pins) (* 8 count))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 col) (<= (+ col count) 64)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row col 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (and released (equal last (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use (s03-the-physical-row-context-reaches-the-configured-endpoint-with-every-slot-released)
           :in-theory (union-theories '(s03-row-pin-context-p) (theory 'minimal-theory))))
  :rule-classes nil)
