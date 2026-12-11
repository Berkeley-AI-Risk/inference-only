(in-package "SV")
(include-book "source-head-full-mac-phase"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-cleared-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-clear-quiet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-no-physical-score-writes-means-the-remaining-reference-stream-is-unchanged
  (implies (equal (len (s03-sampler-observed-write-indices prefix)) 0)
    (equal (s03-measured-score-stream-matches-logits-p (append prefix suffix) remaining ram rom tape)
           (s03-measured-score-stream-matches-logits-p suffix remaining ram rom tape)))
  :hints (("Goal" :induct (len prefix)
           :in-theory (e/d (s03-sampler-observed-write-indices s03-measured-score-stream-matches-logits-p len)
                           (acl2::tp-read logext unsigned-byte-p))))))

(defthmd s03-the-physical-clear-phase-prepares-all-512-zero-rows
  (let ((after (s03-service-state-after-pins (take 4096 head) prior common)))
    (implies (and (true-listp head) (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks head prior common)))
      (s03-uncomputed-logit-rows-are-zero-p 0 after)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-first-4096-released-head-clocks-produce-the-cleared-mac-entry
                            (row (s03-uncomputed-logit-rows-are-zero-p-witness
                                   0 (s03-service-state-after-pins (take 4096 head) prior common)))
                            (lane 0)))
           :expand ((s03-uncomputed-logit-rows-are-zero-p
                     0 (s03-service-state-after-pins (take 4096 head) prior common)))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-physical-clear-phase-maintains-the-normalization-relation
  (let ((after (s03-service-state-after-pins (take 4096 head) prior common)))
    (implies (and (true-listp head) (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks head prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (s03-physical-normalization-matches-reference-p after normalized tape)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-first-4096-released-head-clocks-produce-the-cleared-mac-entry
                            (row 0)
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                   (s03-service-state-after-pins (take 4096 head) prior common) normalized tape)))
                 (:instance s03-physical-normalization-matches-reference-p-necc
                            (lane (s03-physical-normalization-matches-reference-p-witness
                                   (s03-service-state-after-pins (take 4096 head) prior common) normalized tape))))
           :expand ((s03-physical-normalization-matches-reference-p
                     (s03-service-state-after-pins (take 4096 head) prior common) normalized tape))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthm s03-the-4096-clock-prefix-of-the-released-head-has-no-sampler-score-writes
  (implies (and (true-listp head) (equal (len head) 266240)
                (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                (equal (s03-core-saved-fault prior) 0)
                (mv-nth 2 (s03-run-measured-head-score-clocks head prior common)))
    (equal (len (s03-sampler-observed-write-indices
                 (s03-sampler-contact-history (take 4096 head) prior common))) 0))
  :hints (("Goal"
           :use ((:instance acl2::append-of-take-and-nthcdr (n 4096) (x head))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 4096 head)) (b (nthcdr 4096 head)))
                 (:instance stories260k-fit03-the-4096-released-logit-clear-clocks-are-quiet-at-the-sampler-score-port
                            (pins (take 4096 head))))
           :in-theory (union-theories '(acl2::len-of-take (:e s03-head-live-cursor-p)
                                        (:e s03-head-clocks-left) (:e nfix) (:e <) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-the-complete-released-physical-head-emits-the-fresh-reference-score-stream
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape)))
    (implies (and (true-listp head) (equal (len head) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks head prior common))
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (s03-measured-score-stream-matches-logits-p (s03-sampler-contact-history head prior common)
                                                512 reference rom tape)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-first-4096-released-head-clocks-produce-the-cleared-mac-entry
                            (row 0) (lane 0) (common (s260-source-configuration)))
                 (:instance s03-the-physical-clear-phase-prepares-all-512-zero-rows
                            (common (s260-source-configuration)))
                 (:instance s03-the-physical-clear-phase-maintains-the-normalization-relation
                            (common (s260-source-configuration))
                            (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram
                                                          (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-the-4096-clock-prefix-of-the-released-head-has-no-sampler-score-writes
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-physical-mac-phase-presents-all-512-fresh-reference-scores-in-order
                            (pins (nthcdr 4096 head)) (prior (s03-service-state-after-pins (take 4096 head)
                                                                              prior (s260-source-configuration))))
                 (:instance s03-no-physical-score-writes-means-the-remaining-reference-stream-is-unchanged
                            (prefix (s03-sampler-contact-history (take 4096 head) prior (s260-source-configuration)))
                            (suffix (s03-sampler-contact-history
                                     (nthcdr 4096 head) (s03-service-state-after-pins (take 4096 head)
                                                                                     prior (s260-source-configuration))
                                     (s260-source-configuration)))
                            (remaining 512) (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-sampler-contact-history-after-an-appended-prefix-uses-the-actual-saved-state
                            (prefix (take 4096 head)) (suffix (nthcdr 4096 head)) (common (s260-source-configuration)))
                 (:instance acl2::append-of-take-and-nthcdr (n 4096) (x head)))
           :in-theory (union-theories '(acl2::len-of-nthcdr acl2::true-listp-of-nthcdr nfix natp
                                        (:e unsigned-byte-p) (:e nfix) (:e natp)
                                        (:e binary-+) (:e unary--) (:e <) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
