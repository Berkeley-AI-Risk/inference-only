(in-package "SV")

(include-book "shell-paired-cleared-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; A record is (slot . token), in acceptance order. Clocks with no new
; visible word leave this history alone.
(defun fq468-shell-tape-publications (n k envs outs)
  (if (zp n)
      nil
    (let* ((slot (fq468-tape-pin 'count-seen k outs))
           (after (+ 2 k))
           (suffix (fq468-shell-tape-publications (1- n) after envs outs)))
      (if (< slot (fq468-tape-pin 'count-seen after outs))
          (cons (cons slot (fq468-shell-tape-write-token slot k envs outs)) suffix)
        suffix))))

(defun fq468-shell-tape-publications-at-slot (slot publications)
  (if (endp publications)
      nil
    (let ((suffix (fq468-shell-tape-publications-at-slot slot (cdr publications))))
      (if (equal slot (caar publications))
          (cons (cdar publications) suffix)
        suffix))))

(defund fq468-shell-cleared-tape-publications (clear stalls wait envs outs)
  (fq468-shell-tape-publications (+ 1 wait) (+ 2 (+ 2 clear (* 2 stalls))) envs outs))

(local (defthm fq468-publication-count-probes-match-the-tape-array
  (and (equal (fq468-shell-tape-count-pin 'count-seen k outs) (fq468-tape-pin 'count-seen k outs))
       (equal (fq468-shell-tape-count-pin 'next-count k outs) (fq468-tape-pin 'count-seen k outs))
       (equal (fq468-shell-clear-drain-pin 'tape-seen k outs) (fq468-tape-pin 'count-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-shell-tape-count-pin fq468-tape-pin fq468-shell-clear-drain-pin
                            (:e fq468-shell-tape-count-ports-fsm-output-map)
                            (:e fq468-shell-clear-drain-ports-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-live-clock-keeps-or-increments-the-publication-count
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-tape-pin 'count-seen k outs))
         (after (fq468-tape-pin 'count-seen (+ 2 k) outs)))
    (implies (fq468-shell-live-tape-clock k envs outs)
             (and (natp before) (natp after)
                  (or (equal after before) (equal after (+ 1 before))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-live-tape-count-grows-only-with-a-physical-write
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-publication-count-probes-match-the-tape-array
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-publication-count-probes-match-the-tape-array
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-live-tape-clock fq468-shell-tape-count-pin fq468-clock fq468-outputs
                            (:e fq468-shell-tape-count-ports-fsm-output-map) unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-live-tape-publications-cover-each-new-slot-and-count
  (let* ((outs (fq468-outputs envs initst))
         (count (fq468-tape-pin 'count-seen k outs))
         (after (fq468-tape-pin 'count-seen (+ k (* 2 n)) outs))
         (publications (fq468-shell-tape-publications n k envs outs)))
    (implies (and (natp k) (natp n) (natp slot) (natp count)
                  (fq468-shell-live-tape-window n k envs outs))
             (and (equal (len publications) (- after count))
                  (equal (fq468-shell-tape-publications-at-slot slot publications)
                         (fq468-shell-tape-slot-installations n slot k envs outs)))))
  :hints (("Goal"
           :induct (fq468-shell-live-tape-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-live-tape-clock
                               fq468-tape-pin fq468-shell-tape-write-token)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-live-clock-keeps-or-increments-the-publication-count
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-cleared-tape-slot-installations-are-selected-from-the-publication-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-cleared-visible-slot-clocks clear stalls wait slot envs outs)
             (equal (fq468-shell-cleared-slot-installations clear stalls wait slot envs outs)
                    (fq468-shell-tape-publications-at-slot
                     slot (fq468-shell-cleared-tape-publications clear stalls wait envs outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-live-tape-publications-cover-each-new-slot-and-count
                   (n (+ 1 wait)) (k (+ 2 (+ 2 clear (* 2 stalls)))))
                 (:instance fq468-g50-clear-and-service-drain-return-a-fresh-command-prefix
                   (k clear))
                 (:instance fq468-publication-count-probes-match-the-tape-array
                   (k (+ 2 (+ 2 clear (* 2 stalls)))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-cleared-tape-publications fq468-shell-cleared-slot-installations
                            fq468-shell-cleared-visible-slot-clocks fq468-shell-empty-prefix-state)
                           ((tau-system) fq468-outputs fq468-shell-live-tape-window fq468-tape-pin
                            fq468-shell-tape-publications fq468-shell-tape-publications-at-slot))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-two-cleared-tapes-agree-on-their-visible-slots-when-new-publications-match
  (let* ((left (fq468-outputs left-envs left-initst))
         (right (fq468-outputs right-envs right-initst))
         (left-read (+ 2 (+ (+ 2 (+ 2 left-clear (* 2 left-stalls))) (* 2 left-wait))))
         (right-read (+ 2 (+ (+ 2 (+ 2 right-clear (* 2 right-stalls))) (* 2 right-wait)))))
    (implies (and (fq468-shell-cleared-visible-slot-clocks left-clear left-stalls left-wait slot left-envs left)
                  (fq468-shell-cleared-visible-slot-clocks right-clear right-stalls right-wait slot right-envs right)
                  (equal (fq468-shell-cleared-tape-publications left-clear left-stalls left-wait left-envs left)
                         (fq468-shell-cleared-tape-publications right-clear right-stalls right-wait right-envs right)))
             (equal (fq468-tape-watched-word slot left-read left)
                    (fq468-tape-watched-word slot right-read right))))
  :hints (("Goal"
           :use (fq468-g50-matching-slot-installations-after-two-clears-give-the-same-physical-tape-word
                 (:instance fq468-cleared-tape-slot-installations-are-selected-from-the-publication-history
                   (envs left-envs) (initst left-initst) (clear left-clear) (stalls left-stalls) (wait left-wait))
                 (:instance fq468-cleared-tape-slot-installations-are-selected-from-the-publication-history
                   (envs right-envs) (initst right-initst) (clear right-clear) (stalls right-stalls) (wait right-wait)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
