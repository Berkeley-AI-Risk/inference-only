(in-package "SV")

(include-book "shell-current-epoch-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The epoch reference reconstructs the visible prefix from append and
; commit events. Cells outside that prefix are absent from the list.
(defun fq468-shell-epoch-reference-tape (count slot n start envs outs)
  (if (zp count)
      nil
    (cons (fq468-shell-visible-tape-model-word n slot start envs outs nil)
          (fq468-shell-epoch-reference-tape (1- count) (+ 1 slot) n start envs outs))))

(defthm fq468-shell-epoch-reference-tape-has-the-prefix-length
  (equal (len (fq468-shell-epoch-reference-tape count slot n start envs outs)) (nfix count))
  :hints (("Goal" :induct (fq468-shell-epoch-reference-tape count slot n start envs outs)
           :in-theory (disable fq468-shell-visible-tape-model-word))))

(local (defun fq468-shell-epoch-reference-word-induct (count slot index)
  (if (or (zp count) (zp index))
      (list count slot index)
    (fq468-shell-epoch-reference-word-induct (1- count) (+ 1 slot) (1- index)))))

(defthm fq468-shell-epoch-reference-tape-selects-the-indexed-visible-event
  (implies (and (natp index) (< index count) (natp count) (natp slot))
           (equal (nth index (fq468-shell-epoch-reference-tape count slot n start envs outs))
                  (fq468-shell-visible-tape-model-word n (+ slot index) start envs outs nil)))
  :hints (("Goal" :induct (fq468-shell-epoch-reference-word-induct count slot index)
           :in-theory (e/d (nth) (fq468-shell-visible-tape-model-word))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-shell-epoch-reference-tape count slot n start envs outs))))
  :rule-classes nil)

(defund fq468-shell-cleared-epoch-tape (clear drain-stalls wait envs outs)
  (let* ((epoch (+ 2 (+ 2 clear (* 2 drain-stalls))))
         (step (+ epoch (* 2 wait)))
         (count (fq468-tape-pin 'count-seen (+ 2 step) outs)))
    (fq468-shell-epoch-reference-tape count 0 (+ 1 wait) epoch envs outs)))

(local (defthm fq468-shell-cleared-count-observes-the-same-tape-as-replay
  (equal (fq468-shell-clear-drain-pin 'tape-seen k outs) (fq468-tape-pin 'count-seen k outs))
  :hints (("Goal"
           :in-theory (e/d (fq468-tape-pin fq468-shell-clear-drain-pin
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-shell-clear-drain-ports-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-cleared-epoch-reference-tape-matches-every-visible-slot
  (let* ((outs (fq468-outputs envs initst))
         (last (+ 2 clear (* 2 drain-stalls)))
         (epoch (+ 2 last))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (count (fq468-tape-pin 'count-seen read outs))
         (reference (fq468-shell-cleared-epoch-tape clear drain-stalls wait envs outs))
         (word (nth slot reference)))
    (implies (and (natp clear) (natp drain-stalls) (natp wait)
                  (fq468-shell-qualified-clear-pulse clear envs outs)
                  (fq468-shell-clear-drain-history drain-stalls (+ 2 clear) envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)
                  (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
                  (equal (fq468-shell-tape-count-pin 'fail-seen read outs) 0)
                  (natp count) (<= count 2049)
                  (natp slot) (< slot count))
             (and (equal (len reference) count)
                  (equal (fq468-tape-watched-word slot read outs) word)
                  (unsigned-byte-p 12 word) (< word 4019))))
  :hints (("Goal"
           :use ((:instance fq468-g50-clear-and-service-drain-return-a-fresh-command-prefix
                   (k clear) (stalls drain-stalls))
                 (:instance fq468-shell-cleared-count-observes-the-same-tape-as-replay
                   (k (+ 2 (+ 2 clear (* 2 drain-stalls)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-healthy-live-tape-sample-has-no-earlier-fault-in-its-epoch
                   (k (+ 2 (+ 2 clear (* 2 drain-stalls)))) (n (+ 1 wait)))
                 (:instance fq468-g50-live-tape-prefix-contains-only-words-installed-in-its-epoch
                   (k (+ 2 (+ 2 clear (* 2 drain-stalls)))) (n (+ 1 wait)) (prior nil))
                 (:instance fq468-shell-epoch-reference-tape-selects-the-indexed-visible-event
                   (count (fq468-tape-pin 'count-seen
                            (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))) (fq468-outputs envs initst)))
                   (slot 0) (index slot) (n (+ 1 wait))
                   (start (+ 2 (+ 2 clear (* 2 drain-stalls)))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-cleared-epoch-tape fq468-shell-empty-prefix-state)
                           ((tau-system) fq468-outputs fq468-shell-live-tape-window
                            fq468-shell-healthy-live-tape-window fq468-shell-visible-tape-model-word
                            fq468-shell-epoch-reference-tape fq468-tape-pin fq468-shell-clear-drain-pin
                            fq468-shell-tape-count-pin fq468-tape-watched-word unsigned-byte-p nth))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
