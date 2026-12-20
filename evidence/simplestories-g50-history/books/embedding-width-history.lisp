(in-package "SV")

(include-book "embedding-width-adapter-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-width-stream" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-width-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-width-adapter-fsm-output-map)))
               (nth k outs)))

(defund fq468-width-snapshot (k outs)
  (list (fq468-width-pin 'phase-seen k outs)
        (fq468-width-pin 'low-word-seen k outs)
        (fq468-width-pin 'middle-seen k outs)
        (fq468-width-pin 'shared-seen k outs)))

(defund fq468-width-board-clock (k envs outs)
  (let ((phase (fq468-width-pin 'phase-seen k outs))
        (take-word (fq468-width-pin 'take-word-seen k outs))
        (word (fq468-width-pin 'word-seen k outs)))
    (and (fq468-clock (fq468-embedding-width-adapter-fsm-constraints) k envs outs)
         (equal (fq468-width-pin 'reset-seen k outs) 1)
         (equal (fq468-width-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-width-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-width-pin 'rise-take-seen (+ 1 k) outs) take-word)
         (equal (fq468-width-pin 'rise-word-seen (+ 1 k) outs) word)
         (unsigned-byte-p 3 phase) (<= phase 4)
         (unsigned-byte-p 1 take-word)
         (unsigned-byte-p 1 (fq468-width-pin 'ready-seen k outs))
         (unsigned-byte-p 1 (fq468-width-pin 'valid-seen k outs))
         (unsigned-byte-p 256 word)
         (unsigned-byte-p 256 (fq468-width-pin 'low-word-seen k outs))
         (unsigned-byte-p 256 (fq468-width-pin 'middle-seen k outs))
         (unsigned-byte-p 128 (fq468-width-pin 'shared-seen k outs)))))

(defund fq468-width-input-transfer-p (k outs)
  (equal (fq468-width-pin 'take-word-seen k outs) 1))

(defund fq468-width-output-transfer-p (k outs)
  (and (equal (fq468-width-pin 'beat-valid k outs) 1)
       (equal (fq468-width-pin 'ready-seen k outs) 1)))

(local (defthm fq468-width-clock-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-g50-width-adapter-clock-matches-the-accepted-word-step
  (let* ((outs (fq468-outputs envs initst))
         (snapshot (fq468-width-snapshot k outs))
         (word (fq468-width-pin 'word-seen k outs))
         (take-word (fq468-width-input-transfer-p k outs))
         (take-beat (fq468-width-output-transfer-p k outs)))
    (implies (fq468-width-board-clock k envs outs)
             (and (equal (fq468-width-snapshot (+ 2 k) outs)
                         (if take-word (fq468-width-advance snapshot word) snapshot))
                  (equal take-beat (and take-word (fq468-width-beat-phase-p (car snapshot))))
                  (equal (fq468-width-pin 'beat k outs) (fq468-width-emitted-beat snapshot word)))))
  :hints (("Goal"
           :use (fq468-width-clock-indices
                 (:instance fq468-g50-width-adapter-offers-the-physical-even-and-odd-beats
                   (base-cycle k))
                 (:instance fq468-g50-width-adapter-captures-only-accepted-words-and-holds-on-stalls
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-width-board-clock fq468-width-snapshot fq468-width-pin
                            fq468-width-input-transfer-p fq468-width-output-transfer-p
                            fq468-width-advance fq468-width-beat-phase-p fq468-width-emitted-beat
                            fq468-embedding-width-adapter-fsm-output-map fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            loghead logtail logapp lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-width-board-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-width-board-clock k envs outs)
         (fq468-width-board-window (1- n) (+ 2 k) envs outs))))

(defun fq468-width-board-input-words (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-width-board-input-words (1- n) (+ 2 k) outs)))
      (if (fq468-width-input-transfer-p k outs)
          (cons (fq468-width-pin 'word-seen k outs) rest)
        rest))))

(defun fq468-width-board-output-beats (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-width-board-output-beats (1- n) (+ 2 k) outs)))
      (if (fq468-width-output-transfer-p k outs)
          (cons (fq468-width-pin 'beat k outs) rest)
        rest))))

(defthm fq468-g50-width-adapter-transfers-follow-the-accepted-word-history
  (let* ((outs (fq468-outputs envs initst))
         (snapshot (fq468-width-snapshot k outs))
         (words (fq468-width-board-input-words n k outs)))
    (implies (fq468-width-board-window n k envs outs)
             (and (equal (fq468-width-snapshot (fq468-after-clocks n k) outs)
                         (mv-nth 0 (fq468-width-run snapshot words)))
                  (equal (fq468-width-board-output-beats n k outs)
                         (mv-nth 1 (fq468-width-run snapshot words))))))
  :hints (("Goal"
           :induct (fq468-width-board-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-width-board-window fq468-width-board-input-words
                            fq468-width-board-output-beats fq468-after-clocks fq468-width-run)
                           (fq468-width-board-clock fq468-width-snapshot fq468-width-pin
                            fq468-width-input-transfer-p fq468-width-output-transfer-p
                            fq468-width-advance fq468-width-beat-phase-p fq468-width-emitted-beat))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-width-adapter-clock-matches-the-accepted-word-step
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-width-adapter-delivers-the-reference-stripes-of-the-completed-group
  (let* ((outs (fq468-outputs envs initst))
         (snapshot (fq468-width-snapshot k outs))
         (words (fq468-width-board-input-words n k outs))
         (beats (fq468-width-board-output-beats n k outs))
         (packed (acl2::ssv-pack-words words)))
    (implies (and (fq468-width-board-window n k envs outs)
                  (equal (car snapshot) 0) (equal (len words) 640) (qpw-wordsp words)
                  (natp pair) (< pair 128))
             (and (equal (car (fq468-width-snapshot (fq468-after-clocks n k) outs)) 0)
                  (equal (len beats) 256)
                  (equal (nth (* 2 pair) beats) (acl2::ssv-stripe packed (* 2 pair)))
                  (equal (nth (+ 1 (* 2 pair)) beats) (acl2::ssv-stripe packed (+ 1 (* 2 pair)))))))
  :hints (("Goal"
           :use (fq468-g50-width-adapter-transfers-follow-the-accepted-word-history
                 (:instance fq468-width-run-complete-pairs-end-at-boundary-and-emit-two-beats-each
                   (snapshot (fq468-width-snapshot k (fq468-outputs envs initst)))
                   (words (fq468-width-board-input-words n k (fq468-outputs envs initst)))
                   (pairs 128))
                 (:instance fq468-width-run-emits-each-indexed-reference-stripe
                   (snapshot (fq468-width-snapshot k (fq468-outputs envs initst)))
                   (words (fq468-width-board-input-words n k (fq468-outputs envs initst)))))
           :in-theory (disable nth acl2::ssv-stripe acl2::ssv-pack-words
                               fq468-width-run fq468-after-clocks fq468-width-board-window
                               fq468-width-board-input-words fq468-width-board-output-beats)
           :do-not-induct t))
  :rule-classes nil)
