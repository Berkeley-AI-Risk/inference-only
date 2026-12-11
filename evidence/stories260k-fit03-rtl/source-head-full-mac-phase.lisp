(in-package "SV")
(include-book "source-head-row-reference-emission"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-row-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-live-pin-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun-sk s03-uncomputed-logit-rows-are-zero-p (row saved)
  (forall probe
    (implies (and (unsigned-byte-p 9 probe) (<= row probe))
      (equal (s03-physical-logit-row probe saved) 0))))

(local (defthmd s03-the-physical-row-prefix-frames-all-later-rows
  (b* ((common (s260-source-configuration))
       (out (s03-service-state-after-pins pins prior common))
       (probe (s03-uncomputed-logit-rows-are-zero-p-witness (1+ row) out)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (unsigned-byte-p 9 row) (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (s03-uncomputed-logit-rows-are-zero-p row prior))
      (implies (and (unsigned-byte-p 9 probe) (<= (1+ row) probe))
        (equal (s03-physical-logit-row probe out) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-routed-pin-segment-for-a-logit-row-supplies-each-physical-mac-window
                            (count 64) (col 0))
                 (:instance stories260k-fit03-a-released-physical-logit-row-evaluation-preserves-every-other-logit-word
                            (slots (s03-tied-logit-pin-slots 64 pins)) (col 0)
                            (probe (s03-uncomputed-logit-rows-are-zero-p-witness
                                     (1+ row) (s03-service-state-after-pins pins prior (s260-source-configuration)))))
                 (:instance s03-uncomputed-logit-rows-are-zero-p-necc
                            (saved prior)
                            (probe (s03-uncomputed-logit-rows-are-zero-p-witness
                                     (1+ row) (s03-service-state-after-pins pins prior (s260-source-configuration))))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e natp) (:e binary-*)
                                        (:e binary-+) (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-retiring-one-row-preserves-the-remaining-cleared-rows
  (b* ((common (s260-source-configuration))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (unsigned-byte-p 9 row) (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (s03-uncomputed-logit-rows-are-zero-p row prior))
      (s03-uncomputed-logit-rows-are-zero-p (1+ row) out)))
  :hints (("Goal"
           :expand ((s03-uncomputed-logit-rows-are-zero-p
                     (1+ row) (s03-service-state-after-pins pins prior (s260-source-configuration))))
           :use (s03-the-physical-row-prefix-frames-all-later-rows)
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-retiring-one-row-preserves-the-normalization-relation
  (b* ((common (s260-source-configuration))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (equal (len pins) 512)
                  (unsigned-byte-p 9 row) (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (s03-physical-normalization-matches-reference-p out normalized tape)))
  :hints (("Goal"
           :use (s03-the-first-clock-of-a-mac-row-has-the-budget-for-every-remaining-row
                 (:instance stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-vocabulary-head-keeps-all-normalization-words-from-its-entry
                            (common (s260-source-configuration))
                            (norm-col (s03-physical-normalization-matches-reference-p-witness
                                        (s03-service-state-after-pins pins prior (s260-source-configuration))
                                        normalized tape)))
                 (:instance s03-physical-normalization-matches-reference-p-necc
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                    (s03-service-state-after-pins pins prior (s260-source-configuration))
                                    normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p
                     (s03-service-state-after-pins pins prior (s260-source-configuration)) normalized tape))
           :in-theory (theory 'minimal-theory)))))

(local (defund s03-mac-phase-context-p (remaining pins prior row normalized tape)
  (and (natp remaining) (natp row) (equal (+ remaining row) 512)
       (true-listp pins) (equal (len pins) (* 512 remaining))
       (or (zp remaining)
           (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))))
             (and (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (s03-uncomputed-logit-rows-are-zero-p row prior)))))))

(local (defun s03-follow-physical-mac-rows (remaining pins prior row)
  (if (zp remaining) (list prior row)
    (s03-follow-physical-mac-rows (1- remaining) (nthcdr 512 pins)
      (s03-service-state-after-pins (take 512 pins) prior (s260-source-configuration))
      (1+ row)))))

(local (defthm s03-the-mac-phase-context-opens-the-current-row-and-the-remaining-phase
  (b* ((common (s260-source-configuration))
       (prefix (take 512 pins))
       (suffix (nthcdr 512 pins))
       (mid (s03-service-state-after-pins prefix prior common)))
    (implies (and (s03-mac-phase-context-p remaining pins prior row normalized tape) (not (zp remaining)))
      (and (natp row) (unsigned-byte-p 9 row)
           (true-listp prefix) (equal (len prefix) 512)
           (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
           (equal (s03-core-saved-fault prior) 0)
           (mv-nth 2 (s03-run-measured-head-score-clocks prefix prior common))
           (equal (s03-physical-logit-row row prior) 0)
           (s03-physical-normalization-matches-reference-p prior normalized tape)
           (s03-mac-phase-context-p (1- remaining) suffix mid (1+ row) normalized tape)
           (equal (s03-sampler-contact-history pins prior common)
                  (append (s03-sampler-contact-history prefix prior common)
                          (s03-sampler-contact-history suffix mid common))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-mac-phase-splits-after-one-512-clock-physical-row
                            (common (s260-source-configuration)))
                 (:instance s03-retiring-one-row-preserves-the-remaining-cleared-rows (pins (take 512 pins)))
                 (:instance s03-retiring-one-row-preserves-the-normalization-relation (pins (take 512 pins)))
                 (:instance s03-uncomputed-logit-rows-are-zero-p-necc (probe row) (saved prior))
                 (:instance s03-sampler-contact-history-after-an-appended-prefix-uses-the-actual-saved-state
                            (prefix (take 512 pins)) (suffix (nthcdr 512 pins))
                            (common (s260-source-configuration)))
                 (:instance acl2::append-of-take-and-nthcdr (n 512) (x pins)))
           :cases ((equal remaining 1))
           :in-theory (e/d (s03-mac-phase-context-p unsigned-byte-p integer-range-p zp)
                           (s03-run-measured-head-score-clocks s03-head-saved-cursor s03-core-saved-fault
                            s03-physical-logit-row s03-uncomputed-logit-rows-are-zero-p
                            s03-physical-normalization-matches-reference-p s03-service-state-after-pins
                            s03-sampler-contact-history s260-source-configuration take nthcdr))))
  :rule-classes nil))

(local (defthm s03-a-zero-row-phase-context-has-no-sampler-clocks
  (implies (and (s03-mac-phase-context-p remaining pins prior row normalized tape) (zp remaining))
    (equal pins nil))
  :hints (("Goal"
           :in-theory (e/d (s03-mac-phase-context-p zp true-listp)
                           (s03-run-measured-head-score-clocks s03-head-saved-cursor s03-core-saved-fault
                            s03-uncomputed-logit-rows-are-zero-p s03-physical-normalization-matches-reference-p
                            s260-source-configuration))))
  :rule-classes nil))

(local (defthm s03-the-row-cursor-determines-the-number-of-reference-scores-left
  (implies (s03-mac-phase-context-p remaining pins prior row normalized tape)
    (and (equal (- 512 row) remaining)
         (equal (- 511 row) (1- remaining))))
  :hints (("Goal"
           :in-theory (e/d (s03-mac-phase-context-p)
                           (s03-run-measured-head-score-clocks s03-head-saved-cursor s03-core-saved-fault
                            s03-uncomputed-logit-rows-are-zero-p s03-physical-normalization-matches-reference-p
                            s260-source-configuration))))
  :rule-classes nil))

(local (defthm s03-a-mac-phase-context-presents-its-complete-reference-score-suffix
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape)))
    (implies (s03-mac-phase-context-p remaining pins prior row normalized tape)
      (s03-measured-score-stream-matches-logits-p (s03-sampler-contact-history pins prior common)
                                                remaining reference rom tape)))
  :hints (("Goal"
           :induct (s03-follow-physical-mac-rows remaining pins prior row)
           :in-theory (union-theories '((:induction s03-follow-physical-mac-rows) (:e zp) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-mac-phase-context-opens-the-current-row-and-the-remaining-phase
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                          (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-one-complete-physical-row-consumes-exactly-its-own-fresh-reference-score
                            (pins (take 512 pins))
                            (tail (s03-sampler-contact-history
                                    (nthcdr 512 pins)
                                    (s03-service-state-after-pins (take 512 pins) prior (s260-source-configuration))
                                    (s260-source-configuration))))
                 (:instance s03-the-row-cursor-determines-the-number-of-reference-scores-left
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                          (acl2::stories260k-fixed-rom) tape)))))
          ("Subgoal *1/1"
           :use ((:instance s03-a-zero-row-phase-context-has-no-sampler-clocks
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                          (acl2::stories260k-fixed-rom) tape))))
           :expand ((s03-sampler-contact-history nil prior (s260-source-configuration))
                    (s03-measured-score-stream-matches-logits-p
                      nil remaining
                      (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram (acl2::stories260k-fixed-rom) tape)
                      (acl2::stories260k-fixed-rom) tape))
           :in-theory (union-theories '(s03-mac-phase-context-p s03-sampler-contact-history
                                        s03-measured-score-stream-matches-logits-p
                                        (:e endp) (:e zp) (:e len) natp endp atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-physical-mac-phase-presents-all-512-fresh-reference-scores-in-order
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape)))
    (implies (and (true-listp pins) (equal (len pins) 262144)
                  (equal (s03-head-saved-cursor prior) '(1 99 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape)
                  (s03-uncomputed-logit-rows-are-zero-p 0 prior))
      (s03-measured-score-stream-matches-logits-p (s03-sampler-contact-history pins prior common)
                                                512 reference rom tape)))
  :hints (("Goal"
           :use ((:instance s03-a-mac-phase-context-presents-its-complete-reference-score-suffix
                            (remaining 512) (row 0)))
           :in-theory (union-theories '(s03-mac-phase-context-p (:e natp) (:e binary-+) (:e binary-*) (:e zp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
