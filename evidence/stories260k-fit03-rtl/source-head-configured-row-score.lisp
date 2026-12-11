(in-package "SV")
(include-book "source-head-configured-row"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-slot-score"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-an-accumulated-logit-dot-fits-in-a-forty-bit-word
  (unsigned-byte-p 40 (s03-head-accumulate-mac-words operands initial))
  :hints (("Goal" :induct (s03-head-accumulate-mac-words operands initial)
           :in-theory (e/d (s03-head-accumulate-mac-words bitops::unsigned-byte-p-of-loghead)
                           (s03-tied-logit-mac-word unsigned-byte-p loghead))))))

(defthm stories260k-fit03-the-512-physical-logit-clocks-retire-the-fixed-reference-row
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (unsigned-byte-p 9 row)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (equal (s03-physical-logit-row row prior) 0)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (and (unsigned-byte-p 40 (s03-physical-logit-row row out))
           (equal (logext 40 (s03-physical-logit-row row out))
                  (acl2::tp-read (list :logit row) reference rom tape)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-routed-pin-segment-for-a-logit-row-supplies-each-physical-mac-window
                            (count 64) (col 0)
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                           (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-configured-row-partition-has-exactly-the-requested-slot-count (count 64))
                 (:instance stories260k-fit03-the-released-physical-logit-row-folds-the-actual-trained-lane-inputs-in-order
                            (slots (s03-tied-logit-pin-slots 64 pins)) (col 0))
                 (:instance stories260k-fit03-a-released-physical-vocabulary-row-starting-at-zero-stores-the-fixed-reference-logit
                            (slots (s03-tied-logit-pin-slots 64 pins)))
                 (:instance s03-an-accumulated-logit-dot-fits-in-a-forty-bit-word
                            (operands (mv-nth 1 (s03-run-configured-tied-logit-row (s03-tied-logit-pin-slots 64 pins) prior row 0)))
                            (initial 0)))
           :in-theory (union-theories '((:e natp) (:e nfix) (:e unsigned-byte-p) (:e binary-+) (:e binary-*) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (include-book "source-head-live-pin-prefix"
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all))

(local (defthmd s03-the-saved-state-after-two-row-pin-segments-uses-their-concatenation
  (equal (s03-service-state-after-pins (append left right) prior common)
         (s03-service-state-after-pins right (s03-service-state-after-pins left prior common) common))
  :hints (("Goal"
           :induct (s03-service-state-after-pins left prior common)
           :in-theory (e/d (s03-service-state-after-pins) (s03-configured-source-edge))))))

(local (defthmd s03-the-row-entry-cursor-fits-the-512-clock-mac-segment
  (implies (unsigned-byte-p 9 row)
    (let ((entry (list 1 99 0 row 0 0)))
      (and (s03-head-live-cursor-p entry)
           (<= 512 (s03-head-clocks-left entry))
           (equal (s03-head-clocks-left entry) (- 262144 (* 512 row))))))
  :hints (("Goal"
           :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left
                              unsigned-byte-p integer-range-p len nth)))))

(local (defthm s03-a-complete-row-splits-at-the-last-eight-clock-slot
  (b* ((common (s260-source-configuration))
       (prefix (take 504 pins))
       (slot (nthcdr 504 pins))
       (mid (s03-service-state-after-pins prefix prior common)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (true-listp prefix) (equal (len prefix) 504)
           (true-listp slot) (equal (len slot) 8)
           (mv-nth 2 (s03-run-measured-head-score-clocks prefix prior common))
           (mv-nth 2 (s03-run-measured-head-score-clocks slot mid common))
           (equal (s03-head-saved-cursor mid) (list 1 99 0 row 63 0))
           (equal (s03-core-saved-fault mid) 0)
           (equal (s03-service-state-after-pins slot mid common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use (s03-the-row-entry-cursor-fits-the-512-clock-mac-segment
                 (:instance acl2::append-of-take-and-nthcdr (n 504) (x pins))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 504 pins)) (b (nthcdr 504 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-actual-released-head-prefix-advances-the-cursor-by-its-exact-clock-length
                            (pins (take 504 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor (s03-head-saved-cursor
                                      (s03-service-state-after-pins (take 504 pins) prior (s260-source-configuration))))
                            (age 0) (lane 63))
                 (:instance s03-the-saved-state-after-two-row-pin-segments-uses-their-concatenation
                            (left (take 504 pins)) (right (nthcdr 504 pins)) (common (s260-source-configuration))))
           :in-theory (e/d (acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr unsigned-byte-p integer-range-p)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins s03-head-saved-cursor
                            s03-core-saved-fault s03-head-live-cursor-p s03-head-clocks-left
                            s260-source-configuration take nthcdr))))
  :rule-classes nil))

(local (defthm s03-the-last-row-slot-starts-with-defined-dot-and-activation-words
  (b* ((common (s260-source-configuration))
       (prefix (take 504 pins))
       (mid (s03-service-state-after-pins prefix prior common)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (equal (s03-physical-logit-row row prior) 0)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (and (unsigned-byte-p 40 (s03-physical-logit-row row mid))
           (unsigned-byte-p 16 (s03-physical-final-normalization-word 63 mid)))))
  :hints (("Goal"
           :use (s03-a-complete-row-splits-at-the-last-eight-clock-slot
                 s03-the-row-entry-cursor-fits-the-512-clock-mac-segment
                 (:instance stories260k-fit03-the-routed-pin-segment-for-a-logit-row-supplies-each-physical-mac-window
                            (pins (take 504 pins)) (count 63) (col 0))
                 (:instance stories260k-fit03-the-released-physical-logit-row-folds-the-actual-trained-lane-inputs-in-order
                            (slots (s03-tied-logit-pin-slots 63 (take 504 pins))) (col 0))
                 (:instance s03-an-accumulated-logit-dot-fits-in-a-forty-bit-word
                            (operands (mv-nth 1 (s03-run-configured-tied-logit-row
                                                  (s03-tied-logit-pin-slots 63 (take 504 pins)) prior row 0)))
                            (initial 0))
                 (:instance stories260k-fit03-the-released-vocabulary-head-keeps-all-normalization-words-from-its-entry
                            (pins (take 504 pins)) (common (s260-source-configuration)) (norm-col 63))
                 (:instance stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
                            (pins (take 504 pins)) (common (s260-source-configuration)))
                 (:instance s03-physical-normalization-matches-reference-p-necc (lane 63))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::i (acl2::tp-read '(:n 63) normalized (acl2::stories260k-fixed-rom) tape))
                            (bitops::size 16) (bitops::size1 16)))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e nfix) (:e natp)
                                        (:e binary-+) (:e binary-*) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-the-last-clock-of-a-released-logit-row-presents-the-trained-reference-score
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
       (mid (s03-service-state-after-pins (take 504 pins) prior common))
       (slot (nthcdr 504 pins))
       (before-last (s03-service-state-after-pins (take 7 slot) mid common))
       (pre (mv-nth 1 (s03-configured-source-edge before-last (nth 7 slot) common)))
       ((list write index word) (s03-measured-paths '("score_write" "score_index" "score") pre)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (equal (s03-physical-logit-row row prior) 0)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (and (equal write 1) (equal index row) (unsigned-byte-p 40 word)
           (equal (logext 40 word) (acl2::tp-read (list :logit row) reference rom tape)))))
  :hints (("Goal"
           :use (s03-a-complete-row-splits-at-the-last-eight-clock-slot
                 stories260k-fit03-the-512-physical-logit-clocks-retire-the-fixed-reference-row
                 (:instance s03-the-last-row-slot-starts-with-defined-dot-and-activation-words
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                           (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-a-released-eight-clock-source-segment-exposes-one-complete-head-slot
                            (pins (nthcdr 504 pins))
                            (prior (s03-service-state-after-pins (take 504 pins) prior (s260-source-configuration)))
                            (common (s260-source-configuration)) (pc 99) (column 63))
                 (:instance stories260k-fit03-the-final-released-tied-logit-slot-offers-its-exact-stored-row-word-to-the-sampler
                            (pins (nthcdr 504 pins))
                            (prior (s03-service-state-after-pins (take 504 pins) prior (s260-source-configuration)))))
           :in-theory (union-theories '(car-cons cdr-cons (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
