(in-package "SV")
(include-book "source-head-configured-row-score"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-clock-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-score-stream-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-phase-clock-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-the-row-slot-504-split-reaches-the-same-last-edge-as-the-511-prefix
  (implies (and (true-listp pins) (equal (len pins) 512))
    (and (equal (append (take 504 pins) (take 7 (nthcdr 504 pins))) (take 511 pins))
         (equal (nth 7 (nthcdr 504 pins)) (nth 511 pins))))
  :hints (("Goal"
           :use ((:instance acl2::take-of-append (n 511) (x (take 504 pins)) (y (nthcdr 504 pins)))
                 (:instance acl2::append-of-take-and-nthcdr (n 504) (x pins)))
           :in-theory (e/d (acl2::len-of-take acl2::nth-of-nthcdr)
                           (take nthcdr acl2::take-of-append))))))

(local (defthmd s03-a-proper-pin-list-one-clock-long-is-the-list-of-its-first-pin
  (implies (and (true-listp tail) (equal (len tail) 1))
    (equal (list (car tail)) tail))
  :hints (("Goal" :in-theory (enable len true-listp)))))

(local (defthm s03-the-sampler-row-history-splits-at-its-single-terminal-clock
  (b* ((before-last (s03-service-state-after-pins (take 511 pins) prior common))
       (pre (mv-nth 1 (s03-configured-source-edge before-last (nth 511 pins) common))))
    (implies (and (true-listp pins) (equal (len pins) 512))
      (equal (s03-sampler-contact-history pins prior common)
             (append (s03-sampler-contact-history (take 511 pins) prior common)
                     (list (s03-measured-paths *s03-sampler-service-paths* pre))))))
  :hints (("Goal"
           :use ((:instance acl2::append-of-take-and-nthcdr (n 511) (x pins))
                 (:instance s03-a-proper-pin-list-one-clock-long-is-the-list-of-its-first-pin
                            (tail (nthcdr 511 pins)))
                 (:instance s03-sampler-contact-history-after-an-appended-prefix-uses-the-actual-saved-state
                            (prefix (take 511 pins)) (suffix (list (nth 511 pins)))))
           :in-theory (e/d (acl2::len-of-nthcdr acl2::true-listp-of-nthcdr acl2::car-of-nthcdr)
                           (take nthcdr s03-service-state-after-pins s03-configured-source-edge
                            s03-measured-paths))
           :expand ((s03-sampler-contact-history
                     (list (nth 511 pins)) (s03-service-state-after-pins (take 511 pins) prior common) common)
                    (:free (state0) (s03-sampler-contact-history nil state0 common)))))
  :rule-classes nil))

(local (defthm s03-a-complete-released-row-has-no-score-write-before-the-terminal-clock
  (b* ((common (s260-source-configuration))
       (prefix (take 511 pins)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (equal (len (s03-sampler-observed-write-indices (s03-sampler-contact-history prefix prior common))) 0)))
  :hints (("Goal"
           :use (s03-the-first-clock-of-a-mac-row-has-the-budget-for-every-remaining-row
                 (:instance acl2::append-of-take-and-nthcdr (n 511) (x pins))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 511 pins)) (b (nthcdr 511 pins)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-first-511-clocks-of-a-released-logit-row-reach-the-retirement-edge-before-any-score-write
                            (pins (take 511 pins)) (common (s260-source-configuration))))
           :in-theory (e/d (acl2::len-of-take)
                           (take nthcdr s260-source-configuration s03-sampler-contact-history
                            s03-sampler-observed-write-indices s03-run-measured-head-score-clocks
                            s03-head-saved-cursor s03-head-live-cursor-p s03-head-clocks-left))))
  :rule-classes nil))

(defthm stories260k-fit03-one-complete-physical-row-consumes-exactly-its-own-fresh-reference-score
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape))
       (reference (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram rom tape))
       (contacts (s03-sampler-contact-history pins prior common)))
    (implies (and (true-listp pins) (equal (len pins) 512)
                  (equal (s03-head-saved-cursor prior) (list 1 99 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (equal (s03-physical-logit-row row prior) 0)
                  (s03-physical-normalization-matches-reference-p prior normalized tape))
      (equal (s03-measured-score-stream-matches-logits-p (append contacts tail) (- 512 row) reference rom tape)
             (s03-measured-score-stream-matches-logits-p tail (- 511 row) reference rom tape))))
  :hints (("Goal"
           :use (s03-the-row-slot-504-split-reaches-the-same-last-edge-as-the-511-prefix
                 (:instance s03-configured-row-prefix-and-suffix-states-compose
                            (prefix (take 504 pins)) (suffix (take 7 (nthcdr 504 pins)))
                            (common (s260-source-configuration)))
                 s03-a-complete-released-row-has-no-score-write-before-the-terminal-clock
                 (:instance s03-the-sampler-row-history-splits-at-its-single-terminal-clock
                            (common (s260-source-configuration)))
                 stories260k-fit03-the-last-clock-of-a-released-logit-row-presents-the-trained-reference-score
                 (:instance s03-the-sampler-measures-the-score-write-triple-in-its-control-row
                            (pre (mv-nth 1 (s03-configured-source-edge
                                            (s03-service-state-after-pins (take 511 pins) prior (s260-source-configuration))
                                            (nth 511 pins) (s260-source-configuration)))))
                 (:instance stories260k-fit03-one-physical-retirement-after-a-quiet-prefix-consumes-one-reference-score
                            (quiet (s03-sampler-contact-history (take 511 pins) prior (s260-source-configuration)))
                            (final (s03-measured-paths *s03-sampler-service-paths*
                                      (mv-nth 1 (s03-configured-source-edge
                                                 (s03-service-state-after-pins (take 511 pins) prior (s260-source-configuration))
                                                 (nth 511 pins) (s260-source-configuration)))))
                            (remaining (- 512 row)) (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::tp-run-plan (take 6 (acl2::tp-head pos)) ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (e/d (acl2::associativity-of-append unsigned-byte-p integer-range-p posp car-cons cdr-cons)
                           (s03-measured-score-stream-matches-logits-p s03-run-measured-head-score-clocks
                            s03-configured-source-edge s03-service-state-after-pins s03-sampler-contact-history
                            s03-physical-normalization-matches-reference-p s260-source-configuration
                            acl2::stories260k-fixed-rom acl2::tp-run-plan acl2::tp-head acl2::tp-rms acl2::tp-read
                            take nthcdr logext))))
  :rule-classes nil)
