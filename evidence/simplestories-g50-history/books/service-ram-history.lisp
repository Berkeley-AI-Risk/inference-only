(in-package "SV")

(include-book "service-ram-word" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq684-ram-window (n k envs outs)
  (if (zp n)
      t
    (and (fq684-ram-clock-p k envs outs)
         (fq684-ram-window (1- n) (+ 2 k) envs outs))))

; Execute one list update for each complete clock, including interrupted
; clocks. The list is independent of the array contents and next count.
(defun fq684-ram-run (n k outs tape)
  (if (zp n)
      tape
    (fq684-ram-run (1- n) (+ 2 k) outs (fq684-ram-next tape k outs))))

(defund fq684-ram-slot-p (slot k outs tape)
  (and (equal (len tape) (fq676-pin 'tape-seen k outs))
       (implies (< slot (len tape))
                (and (unsigned-byte-p 12 (nth slot tape))
                     (equal (fq468-tape-watched-word slot k outs) (nth slot tape))))))

(local
 (defthm fq684-ram-nth-of-single-extension
   (implies (and (natp slot) (<= slot (len tape)))
            (equal (nth slot (append tape (list word)))
                   (if (equal slot (len tape)) word (nth slot tape))))
   :hints (("Goal"
            :cases ((equal slot (len tape)))
            :in-theory (enable acl2::nth-of-append nth)
            :do-not-induct t))))

(defthm fq684-ram-g50-one-clock-preserves-the-list-relation
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp slot) (< slot 2049)
                  (fq676-reached-p k outs) (fq684-ram-clock-p k envs outs)
                  (fq684-ram-slot-p slot k outs tape))
             (fq684-ram-slot-p slot (+ 2 k) outs (fq684-ram-next tape k outs))))
  :hints (("Goal"
           :use (fq684-ram-g50-update-classification
                 fq684-ram-g50-every-write-and-retained-word)
           :in-theory (e/d (fq684-ram-slot-p fq684-ram-next acl2::len-of-append
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs acl2::nth-of-append nth binary-append))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-ram-g50-every-window-preserves-the-list-relation
  (let* ((outs (fq468-outputs envs initst))
         (end (+ k (* 2 n))))
    (implies (and (natp k) (natp n) (natp slot) (< slot 2049)
                  (fq676-reached-p k outs) (fq684-ram-window n k envs outs)
                  (fq684-ram-slot-p slot k outs tape))
             (and (fq676-reached-p end outs)
                  (fq684-ram-slot-p slot end outs (fq684-ram-run n k outs tape)))))
  :hints (("Goal"
           :induct (fq684-ram-run n k (fq468-outputs envs initst) tape)
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
                 fq684-ram-g50-one-clock-preserves-the-list-relation)
           :in-theory (enable fq684-ram-clock-p)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-ram-reset-starts-an-empty-list
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (natp slot) (fq468-shell-committed-prefix-reset-clock reset envs outs))
              (fq684-ram-slot-p slot (+ 2 reset) outs nil)))
   :hints (("Goal"
            :use ((:instance fq468-g50-sampled-board-reset-starts-an-empty-committed-prefix
                             (k reset)))
            :in-theory (e/d (fq684-ram-slot-p fq676-pin fq468-shell-prefix-pin
                             (:e fq676-step-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fq468-outputs lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(defund fq684-ram-from-reset-p (reset n end envs outs)
  (and (natp reset) (natp n) (equal end (+ 2 reset (* 2 n)))
       (fq468-shell-committed-prefix-reset-clock reset envs outs)
       (fq684-ram-window n (+ 2 reset) envs outs)))

(defthm fq684-ram-g50-every-visible-slot-matches-its-reset-history
  (let* ((outs (fq468-outputs envs initst))
         (tape (fq684-ram-run n (+ 2 reset) outs nil)))
    (implies (and (fq684-ram-from-reset-p reset n end envs outs)
                  (natp slot) (< slot 2049))
             (and (fq676-reached-p end outs)
                  (equal (fq676-pin 'tape-seen end outs) (len tape))
                  (implies (< slot (len tape))
                           (and (unsigned-byte-p 12 (nth slot tape))
                                (equal (fq468-tape-watched-word slot end outs)
                                       (nth slot tape)))))))
  :hints (("Goal"
           :use ((:instance fq676-g50-board-reset-establishes-the-replay-invariant (k reset))
                 fq684-ram-reset-starts-an-empty-list
                 (:instance fq684-ram-g50-every-window-preserves-the-list-relation
                            (k (+ 2 reset)) (tape nil)))
           :in-theory (e/d (fq684-ram-from-reset-p fq684-ram-slot-p)
                           ((tau-system) fq468-outputs unsigned-byte-p nth
                            fq684-ram-window fq684-ram-run))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-ram-reached-read-is-in-bounds
   (let ((slot (fq676-pin 'position-seen end outs)))
     (implies (and (fq676-reached-p end outs) (equal (fq676-pin 'phase-seen end outs) 1))
              (and (natp slot) (< slot 2049) (< slot (fq676-pin 'tape-seen end outs)))))
   :hints (("Goal"
            :in-theory (enable fq676-reached-p fq676-shell-invariant
                               unsigned-byte-p acl2::integer-range-p)))
   :rule-classes nil))

(defthm fq684-ram-g50-every-tape-read-loads-the-selected-history-word
  (let* ((outs (fq468-outputs envs initst))
         (tape (fq684-ram-run n (+ 2 reset) outs nil))
         (slot (fq676-pin 'position-seen end outs)))
    (implies (and (fq684-ram-from-reset-p reset n end envs outs)
                  (fq676-clock-p end envs outs)
                  (equal (fq676-pin 'phase-seen end outs) 1))
             (and (natp slot) (< slot (len tape))
                  (equal (fq468-tape-pin 'read-token (+ 2 end) outs) (nth slot tape)))))
  :hints (("Goal"
           :use ((:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history (slot 0))
                 (:instance fq684-ram-reached-read-is-in-bounds (outs (fq468-outputs envs initst)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (slot (fq676-pin 'position-seen end (fq468-outputs envs initst))))
                 (:instance fq684-ram-g50-indexed-read (k end)))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq684-ram-run nth))
           :do-not-induct t))
  :rule-classes nil)
