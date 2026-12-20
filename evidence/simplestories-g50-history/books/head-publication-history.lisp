(in-package "SV")

(include-book "head-greedy-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-tape-layout" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-head-tape-word (slot shell k outs)
  (fq468-tape-slot-bits slot (fq468-projection-tile-pin 'tape shell k outs)))

; The shell sees two independent terminal acknowledgements. The winning
; token can be retained before the head finishes, or consumed on the
; same edge as the append. The tape slot is the count before that append.
(defund fq468-head-publication-clock (winner slot shell k outs)
  (let* ((next (+ 2 k))
         (phase (fq468-projection-tile-pin 'phase shell k outs))
         (terminals (equal phase 21))
         (count (fq468-projection-tile-pin 'tape-count shell k outs))
         (done-seen (equal (fq468-projection-tile-pin 'head-done-seen shell k outs) 1))
         (winner-seen (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 1))
         (done (equal (fq468-projection-tile-pin 'head-done-transfer shell k outs) 1))
         (take (equal (fq468-projection-tile-pin 'winner-transfer shell k outs) 1))
         (commit (and terminals (or done-seen done) (or winner-seen take)))
         (accept (and (equal phase 22)
                      (equal (fq468-projection-tile-pin 'token-ready shell k outs) 1))))
    (and (natp slot) (< slot 2049) (natp winner) (< winner 4019)
         (member-equal phase '(21 22))
         (equal (fq468-projection-tile-pin 'reset-n shell k outs) 1)
         (equal (fq468-projection-tile-pin 'clear shell k outs) 0)
         (equal (fq468-projection-tile-pin 'fault shell k outs) 0)
         (equal (fq468-projection-tile-pin 'locked shell k outs) 1)
         (equal (fq468-projection-tile-pin 'append-transfer shell k outs) 0)
         (equal (fq468-projection-tile-pin 'head-result-valid shell k outs) 0)
         (implies done (and terminals (not done-seen)))
         (implies take
                  (and terminals (not winner-seen)
                       (equal (fq468-projection-tile-pin 'winner-token shell k outs) winner)))
         (equal (fq468-projection-tile-pin 'generated-commit shell k outs) (if commit 1 0))
         (equal (fq468-projection-tile-pin 'token-valid shell k outs) (if terminals 0 1))
         (equal (fq468-projection-tile-pin 'token-transfer shell k outs) (if accept 1 0))
         (implies (not terminals)
                  (equal (fq468-projection-tile-pin 'token shell k outs)
                         (fq468-projection-tile-pin 'generated-token shell k outs)))
         (equal (fq468-projection-tile-pin 'phase shell next outs)
                (cond (commit 22) (accept 0) (t phase)))
         (equal (fq468-projection-tile-pin 'tape-count shell next outs)
                (if commit (+ 1 count) count))
         (equal (fq468-projection-tile-pin 'generated-token shell next outs)
                (if commit
                    (if winner-seen
                        (fq468-projection-tile-pin 'held-winner shell k outs)
                      (fq468-projection-tile-pin 'winner-token shell k outs))
                  (fq468-projection-tile-pin 'generated-token shell k outs)))
         (implies (and commit (equal count slot))
                  (equal (fq468-head-tape-word slot shell next outs)
                         (fq468-projection-tile-pin 'generated-token shell next outs)))
         (implies (not terminals)
                  (equal (fq468-head-tape-word slot shell next outs)
                         (fq468-head-tape-word slot shell k outs)))
         (implies (and terminals (not commit))
                  (and (equal (fq468-projection-tile-pin 'head-done-seen shell next outs)
                              (if (or done-seen done) 1 0))
                       (equal (fq468-projection-tile-pin 'winner-seen shell next outs)
                              (if (or winner-seen take) 1 0))
                       (equal (fq468-projection-tile-pin 'held-winner shell next outs)
                              (if take (fq468-projection-tile-pin 'winner-token shell k outs)
                                (fq468-projection-tile-pin 'held-winner shell k outs))))))))

(defun fq468-head-publication-window (n k winner slot shell outs)
  (if (zp n)
      t
    (and (fq468-head-publication-clock winner slot shell k outs)
         (fq468-head-publication-window (1- n) (+ 2 k) winner slot shell outs))))

(defund fq468-head-publication-ranked (winner slot shell k outs)
  (case (fq468-projection-tile-pin 'phase shell k outs)
    (21
     (and (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
          (implies (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 1)
                   (equal (fq468-projection-tile-pin 'held-winner shell k outs) winner))))
    ((22 0)
     (and (equal (fq468-projection-tile-pin 'tape-count shell k outs) (+ 1 slot))
          (equal (fq468-head-tape-word slot shell k outs) winner)
          (equal (fq468-projection-tile-pin 'generated-token shell k outs) winner)))
    (otherwise nil)))

(defund fq468-head-publication-rank (shell k outs)
  (case (fq468-projection-tile-pin 'phase shell k outs)
    (21 0)
    (22 1)
    (otherwise 2)))

(defun fq468-head-count-publication (n k event shell outs)
  (if (zp n)
      0
    (+ (if (equal (fq468-projection-tile-pin event shell k outs) 1) 1 0)
       (fq468-head-count-publication (1- n) (+ 2 k) event shell outs))))

(local
 (defthm fq468-head-publication-preserves-the-owned-value-and-slot
   (implies (and (fq468-head-publication-clock winner slot shell k outs)
                 (fq468-head-publication-ranked winner slot shell k outs))
            (and (fq468-head-publication-ranked winner slot shell (+ 2 k) outs)
                 (implies (equal (fq468-projection-tile-pin 'phase shell k outs) 22)
                          (and (equal (fq468-projection-tile-pin 'token-valid shell k outs) 1)
                               (equal (fq468-projection-tile-pin 'token shell k outs) winner)))))
   :hints (("Goal" :in-theory (enable fq468-head-publication-clock fq468-head-publication-ranked)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-publication-clock-accounts-for-its-distinct-effects
   (implies (fq468-head-publication-clock winner slot shell k outs)
            (let ((before (fq468-head-publication-rank shell k outs))
                  (after (fq468-head-publication-rank shell (+ 2 k) outs)))
              (and (equal (- (if (<= 1 after) 1 0) (if (<= 1 before) 1 0))
                          (if (equal (fq468-projection-tile-pin 'generated-commit shell k outs) 1) 1 0))
                   (equal (- (if (equal after 2) 1 0) (if (equal before 2) 1 0))
                          (if (equal (fq468-projection-tile-pin 'token-transfer shell k outs) 1) 1 0)))))
   :hints (("Goal" :in-theory (enable fq468-head-publication-clock fq468-head-publication-rank)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-publication-history-retains-the-winner-and-counts-the-effects
  (let* ((end (+ k (* 2 n)))
         (before (fq468-head-publication-rank shell k outs))
         (after (fq468-head-publication-rank shell end outs)))
    (implies (and (natp n) (natp k)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-head-publication-window n k winner slot shell outs))
             (and (fq468-head-publication-ranked winner slot shell end outs)
                  (equal (fq468-head-count-publication n k 'generated-commit shell outs)
                         (- (if (<= 1 after) 1 0) (if (<= 1 before) 1 0)))
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs)
                         (- (if (equal after 2) 1 0) (if (equal before 2) 1 0))))))
  :hints (("Goal" :induct (fq468-head-publication-window n k winner slot shell outs)
           :in-theory (disable fq468-head-publication-clock fq468-head-publication-ranked
                               fq468-head-publication-rank))
          ("Subgoal *1/2" :use (fq468-head-publication-preserves-the-owned-value-and-slot
                               fq468-head-publication-clock-accounts-for-its-distinct-effects)))
  :rule-classes nil)

(defthm fq468-head-completed-publication-appends-and-releases-the-same-token-once
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (fq468-head-publication-window n k winner slot shell outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 0))
             (and (equal (fq468-head-count-publication n k 'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs) 1)
                  (equal (fq468-projection-tile-pin 'tape-count shell end outs) (+ 1 slot))
                  (equal (fq468-head-tape-word slot shell end outs) winner)
                  (equal (fq468-projection-tile-pin 'generated-token shell end outs) winner))))
  :hints (("Goal" :use fq468-head-publication-history-retains-the-winner-and-counts-the-effects
           :in-theory (e/d (fq468-head-publication-rank fq468-head-publication-ranked)
                           (fq468-head-publication-window fq468-head-count-publication))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-public-offer-is-the-retained-winner-through-stalls
  (let ((sample (+ k (* 2 n))))
    (implies (and (natp k) (natp n)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-head-publication-window n k winner slot shell outs)
                  (fq468-head-publication-clock winner slot shell sample outs)
                  (equal (fq468-projection-tile-pin 'phase shell sample outs) 22))
             (and (equal (fq468-projection-tile-pin 'token-valid shell sample outs) 1)
                  (equal (fq468-projection-tile-pin 'token shell sample outs) winner))))
  :hints (("Goal" :use (fq468-head-publication-history-retains-the-winner-and-counts-the-effects
                       (:instance fq468-head-publication-preserves-the-owned-value-and-slot
                                  (k (+ k (* 2 n)))))
           :in-theory (disable fq468-head-publication-ranked fq468-head-publication-clock
                               fq468-head-publication-window fq468-head-count-publication)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-scanned-maximum-is-appended-and-accepted-exactly-once
  (let* ((terminal (+ k (* 2 scan-clocks)))
         (end (+ terminal (* 2 publication-clocks)))
         (id (hc-tuple-id (fq468-head-best-row argmax terminal outs))))
    (implies (and (natp k) (natp scan-clocks) (natp publication-clocks) (integerp basis)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                  (not (fq468-head-best-row argmax k outs))
                  (equal (fq468-projection-tile-pin 'phase argmax terminal outs) 2)
                  (fq468-head-greedy-window scan-clocks k logits basis argmax outs)
                  (equal (fq468-projection-tile-pin 'phase shell terminal outs) 21)
                  (equal (fq468-projection-tile-pin 'tape-count shell terminal outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell terminal outs) 0)
                  (fq468-head-publication-window publication-clocks terminal id slot shell outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 0))
             (and (equal (fq468-head-count-publication publication-clocks terminal
                                                      'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication publication-clocks terminal
                                                      'token-transfer shell outs) 1)
                  (equal (fq468-head-tape-word slot shell end outs)
                         (hc-tuple-id (hc-first-maximum (fq468-head-model-prefix 4019 logits) basis)))
                  (equal (fq468-projection-tile-pin 'generated-token shell end outs)
                         (fq468-head-tape-word slot shell end outs)))))
  :hints (("Goal" :use ((:instance fq468-head-complete-scan-keeps-the-smallest-indexed-maximum
                                  (n scan-clocks) (candidate nil))
                       (:instance fq468-head-completed-publication-appends-and-releases-the-same-token-once
                                  (n publication-clocks) (k (+ k (* 2 scan-clocks)))
                                  (winner (hc-tuple-id (fq468-head-best-row argmax (+ k (* 2 scan-clocks)) outs)))))
           :in-theory (disable fq468-head-publication-window fq468-head-count-publication
                               fq468-head-greedy-window fq468-head-best-row
                               hc-first-maximum fq468-head-model-prefix)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-head-acks-await-a-terminal-transfer (shell k outs)
  (implies (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
           (not (and (equal (fq468-projection-tile-pin 'head-done-seen shell k outs) 1)
                     (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 1)))))

(local
 (defthm fq468-head-last-ack-leaves-the-terminal-phase
   (implies (fq468-head-publication-clock winner slot shell k outs)
            (fq468-head-acks-await-a-terminal-transfer shell (+ 2 k) outs))
   :hints (("Goal" :in-theory (enable fq468-head-publication-clock
                                     fq468-head-acks-await-a-terminal-transfer)))
   :rule-classes nil))

(defthm fq468-head-live-terminal-prefix-cannot-have-two-retained-acks
  (implies (and (natp k) (natp n)
                (fq468-head-acks-await-a-terminal-transfer shell k outs)
                (fq468-head-publication-window n k winner slot shell outs))
           (fq468-head-acks-await-a-terminal-transfer shell (+ k (* 2 n)) outs))
  :hints (("Goal" :induct (fq468-head-publication-window n k winner slot shell outs)
           :in-theory (disable fq468-head-acks-await-a-terminal-transfer
                               fq468-head-publication-clock))
          ("Subgoal *1/2" :use fq468-head-last-ack-leaves-the-terminal-phase))
  :rule-classes nil)
