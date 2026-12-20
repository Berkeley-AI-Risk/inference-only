(in-package "SV")

(include-book "service-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-uart-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Neither the count, RAM, physical write enables, next state nor an
; oracle for publication appear among the inputs. A late fault can
; coincide with a visible extension. Machine reset can follow board reset.
(defund fq684-update (tape command restart phase complete extra-row winner)
  (cond ((or restart (equal (nth 3 command) 1)) nil)
        ((equal (nth 0 command) 1) (append tape (list (nth 4 command))))
        ((and (equal phase 21) (equal complete 1) (equal extra-row 0)
              (< winner 4019) (< (len tape) 2049))
         (append tape (list winner)))
        (t tape)))

(defund fq684-restart (k outs)
  (or (equal (fq676-pin 'reset-low-seen k outs) 0)
      (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 0)
      (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 0)))

(defund fq684-next-list (tape command k outs)
  (fq684-update tape command (fq684-restart k outs)
                (fq676-pin 'phase-seen k outs) (fq676-pin 'complete-seen k outs)
                (fq676-pin 'extra-row-seen k outs) (fq676-pin 'winner-seen k outs)))


(local
 (defthm fq684-ram-inputs
   (let ((p (fq676-pin 'phase-seen k outs))
         (appendp (fq468-tape-pin 'append-seen k outs)))
     (implies (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                   (fq684-ram-port-equations-p k outs))
              (and (implies (equal appendp 1)
                            (and (equal p 0) (equal (fq676-pin 'fail-seen k outs) 0)
                                 (equal (fq676-pin 'owner-seen k outs) 0)))
                   (implies (equal p 21) (equal (fq676-pin 'fail-seen k outs) 0))
                   (equal (fq468-head-tape-pin 'commit-seen k outs)
                          (if (and (equal p 21) (equal (fq676-pin 'complete-seen k outs) 1)
                                   (< (fq676-pin 'winner-seen k outs) 4019)
                                   (< (fq676-pin 'tape-seen k outs) 2049)) 1 0)))))
   :hints (("Goal"
            :in-theory (e/d (fq676-reached-p fq676-shell-invariant fq684-ram-port-equations-p
                             fq684-ram-ports fq684-ram-commands fq684-cursor-at fq684-cursor
                             (:e fq684-live))
                            ((tau-system) unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-ram-command-equivalence
   (implies (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                 (fq684-ram-port-equations-p k outs)
                 (equal (fq676-pin 'tape-seen k outs) (len tape))
                 (equal (fq468-tape-pin 'append-seen k outs) (nth 0 command))
                 (equal (fq468-tape-pin 'token-seen k outs) (nth 4 command))
                 (equal (fq676-pin 'clear-low-seen k outs) (nth 3 command)))
            (equal (fq684-ram-next tape k outs) (fq684-next-list tape command k outs)))
   :hints (("Goal"
            :use fq684-ram-inputs
            :in-theory (e/d (fq684-restart fq684-ram-next fq684-ram-erase-p
                             fq684-ram-erase fq684-ram-extend-p fq684-ram-extend
                             fq684-ram-write fq684-next-list fq684-update)
                            ((tau-system) nth binary-append))
            :do-not-induct t))
   :rule-classes nil))


(defthm fq684-g50-facts-at-cut
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs))
             (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                  (fq684-flow-at k outs) (fq676-transfer-result-p k outs)
                  (fq684-ram-port-equations-p k outs)
                  (equal (fq676-pin 'tape-seen k outs) (len (fq684-tape reset n outs)))
                  (equal (fq684-tape reset (+ 1 n) outs)
                         (fq684-ram-next (fq684-tape reset n outs) k outs)))))
  :hints (("Goal"
           :use (fq684-g50-transcript-through-every-prefix
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n)) (slot 0))
                 (:instance fq684-ram-run-advance (outs (fq468-outputs envs initst))
                            (k (fq684-time reset n)))
                 (:instance fq684-g50-one-clock-tracks-the-replay-frontier (k (fq684-time reset n)))
                 (:instance fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
                            (k (fq684-time reset n)))
                 (:instance fq684-ram-g50-actual-write-enables-and-count (k (fq684-time reset n))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '((:e natp) fq684-ram-clock-p fq684-tracked fq684-tape))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-command-list-advance
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (command (fq684-uart-decision (+ 2 reset) (1- n) k envs outs)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (fq684-ram-clock-p k envs outs)
                  (fq684-uart-history-p (+ 2 reset) (1- n) k envs outs))
             (equal (fq684-tape reset (+ 1 n) outs)
                    (fq684-next-list (fq684-tape reset n outs) command k outs))))
  :hints (("Goal"
           :use (fq684-g50-facts-at-cut
                 (:instance fq684-uart-command-from-inputs
                   (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-ram-command-equivalence
                   (k (fq684-time reset n)) (outs (fq468-outputs envs initst))
                   (tape (fq684-tape reset n (fq468-outputs envs initst)))
                   (command (fq684-uart-decision (+ 2 reset) (1- n) (fq684-time reset n)
                                                   envs (fq468-outputs envs initst)))))
           :in-theory (theory 'minimal-theory) :do-not-induct t))
  :rule-classes nil)
