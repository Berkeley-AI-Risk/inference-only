(in-package "SV")

(include-book "service-ram-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Split at any prefix, with the shared low sample counted exactly once.
(defthm fq684-ram-window-split
  (implies (and (natp n) (natp m) (natp k))
           (equal (fq684-ram-window (+ n m) k envs outs)
                  (and (fq684-ram-window n k envs outs)
                       (fq684-ram-window m (+ k (* 2 n)) envs outs))))
  :hints (("Goal" :induct (fq684-ram-window n k envs outs)
           :in-theory (disable (tau-system))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq684-ram-run-split
  (implies (and (natp n) (natp m) (natp k))
           (equal (fq684-ram-run (+ n m) k outs tape)
                  (fq684-ram-run m (+ k (* 2 n)) outs (fq684-ram-run n k outs tape))))
  :hints (("Goal" :induct (fq684-ram-run n k outs tape)
           :in-theory (disable (tau-system))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq684-ram-window-last
  (implies (and (posp n) (natp k))
           (equal (fq684-ram-window n k envs outs)
                  (and (fq684-ram-window (1- n) k envs outs)
                       (fq684-ram-clock-p (+ k (* 2 (1- n))) envs outs))))
  :hints (("Goal"
           :use ((:instance fq684-ram-window-split (n (1- n)) (m 1)))
           :in-theory (disable (tau-system))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-ram-run-list
   (implies (true-listp tape)
            (true-listp (fq684-ram-run n k outs tape)))
   :hints (("Goal" :induct (fq684-ram-run n k outs tape)
            :in-theory (enable fq684-ram-next)))
   :rule-classes :type-prescription))

(defthm fq684-ram-from-reset-last
  (implies (and (natp n) (natp k))
           (equal (fq684-ram-from-reset-p reset (+ 1 n) (+ 2 k) envs outs)
                  (and (fq684-ram-from-reset-p reset n k envs outs)
                       (fq684-ram-clock-p k envs outs))))
  :hints (("Goal"
           :use ((:instance fq684-ram-window-last (n (+ 1 n)) (k (+ 2 reset))))
           :in-theory (e/d (fq684-ram-from-reset-p)
                           ((tau-system) fq684-ram-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-ram-run-advance
  (implies (fq684-ram-from-reset-p reset n k envs outs)
           (equal (fq684-ram-run (+ 1 n) (+ 2 reset) outs nil)
                  (fq684-ram-next (fq684-ram-run n (+ 2 reset) outs nil) k outs)))
  :hints (("Goal"
           :use ((:instance fq684-ram-run-split (m 1) (k (+ 2 reset)) (tape nil)))
           :in-theory (e/d (fq684-ram-from-reset-p) (fq684-ram-run fq684-ram-window))
           :expand ((:free (i p) (fq684-ram-run 1 i outs p))
                    (:free (i p) (fq684-ram-run 0 i outs p)))
           :do-not-induct t))
  :rule-classes nil)

; The two write sources are disjoint. Derive the choice from native port
; equations, including the actual token selected by each source.
(local
 (defthm fq684-ram-extension-source
   (let ((phase (fq676-pin 'phase-seen k outs))
         (write (fq684-ram-write k outs)))
     (implies (and (fq684-ram-port-equations-p k outs)
                   (fq684-ram-extend-p k outs))
              (or (and (equal phase 0)
                       (equal (fq468-tape-pin 'append-seen k outs) 1)
                       (equal write (fq468-tape-pin 'token-seen k outs)))
                  (and (equal phase 21)
                       (equal (fq468-head-tape-pin 'commit-seen k outs) 1)
                       (equal write (fq676-pin 'winner-seen k outs))))))
   :hints (("Goal"
            :in-theory (e/d (fq684-ram-port-equations-p fq684-ram-ports fq684-ram-commands
                             fq684-ram-extend-p fq684-ram-extend fq684-ram-write)
                            ((tau-system)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-ram-empty-list
   (implies (and (true-listp tape) (equal (len tape) 0))
            (equal tape nil))
   :hints (("Goal" :cases ((consp tape))))
   :rule-classes nil))

(defthm fq684-ram-g50-list-update-at-any-cut
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq676-pin 'phase-seen k outs))
         (count (fq676-pin 'tape-seen k outs))
         (after (fq676-pin 'tape-seen (+ 2 k) outs))
         (next (fq684-ram-next tape k outs)))
    (implies (and (fq676-reached-p k outs) (fq684-ram-clock-p k envs outs)
                  (true-listp tape) (equal (len tape) count))
             (and (equal after (len next))
                  (implies (fq684-ram-erase-p k outs) (and (equal after 0) (equal next nil)))
                  (implies (equal after 0) (equal next nil))
                  (implies (< after count) (and (equal after 0) (equal next nil)))
                  (implies (equal after count) (equal next tape))
                  (implies (< count after)
                           (and (equal after (+ 1 count))
                                (or (and (equal phase 0)
                                         (equal (fq468-tape-pin 'append-seen k outs) 1)
                                         (equal next (append tape
                                                             (list (fq468-tape-pin 'token-seen k outs)))))
                                    (and (equal phase 21)
                                         (equal (fq468-head-tape-pin 'commit-seen k outs) 1)
                                         (equal next (append tape
                                                             (list (fq676-pin 'winner-seen k outs)))))))))))
  :hints (("Goal"
           :use (fq684-ram-g50-update-classification
                 fq684-ram-g50-actual-write-enables-and-count
                 (:instance fq684-ram-extension-source (outs (fq468-outputs envs initst)))
                 fq684-ram-empty-list)
           :in-theory (e/d (fq684-ram-next acl2::len-of-append)
                           ((tau-system) fq468-outputs binary-append))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-ram-g50-run-advance
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq676-pin 'phase-seen k outs))
         (count (fq676-pin 'tape-seen k outs))
         (after (fq676-pin 'tape-seen (+ 2 k) outs))
         (position (fq676-pin 'position-seen k outs))
         (tape (fq684-ram-run n (+ 2 reset) outs nil))
         (next (fq684-ram-run (+ 1 n) (+ 2 reset) outs nil)))
    (implies (and (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs))
             (and (fq684-ram-from-reset-p reset (+ 1 n) (+ 2 k) envs outs)
                  (equal (len tape) count)
                  (equal (len next) after)
                  (implies (equal phase 1)
                           (and (natp position) (< position count)
                                (equal (fq468-tape-pin 'read-token (+ 2 k) outs)
                                       (nth position tape))))
                  (implies (fq684-ram-erase-p k outs) (and (equal after 0) (equal next nil)))
                  (implies (equal after 0) (equal next nil))
                  (implies (< after count) (and (equal after 0) (equal next nil)))
                  (implies (equal after count) (equal next tape))
                  (implies (< count after)
                           (and (equal after (+ 1 count))
                                (or (and (equal phase 0)
                                         (equal (fq468-tape-pin 'append-seen k outs) 1)
                                         (equal next (append tape
                                                             (list (fq468-tape-pin 'token-seen k outs)))))
                                    (and (equal phase 21)
                                         (equal (fq468-head-tape-pin 'commit-seen k outs) 1)
                                         (equal next (append tape
                                                             (list (fq676-pin 'winner-seen k outs)))))))))))
  :hints (("Goal"
           :use ((:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end k) (slot 0))
                 (:instance fq684-ram-g50-every-tape-read-loads-the-selected-history-word (end k))
                 (:instance fq684-ram-g50-list-update-at-any-cut
                            (tape (fq684-ram-run n (+ 2 reset) (fq468-outputs envs initst) nil)))
                 (:instance fq684-ram-run-advance (outs (fq468-outputs envs initst)))
                 (:instance fq684-ram-from-reset-last (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq684-ram-clock-p fq684-ram-from-reset-p)
                           ((tau-system) fq468-outputs fq684-ram-run fq684-ram-window binary-append nth))
           :do-not-induct t))
  :rule-classes nil)
