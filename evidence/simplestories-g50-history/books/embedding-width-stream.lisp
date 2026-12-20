(in-package "SV")

(include-book "embedding-weight-stripe" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun fq468-width-beat-phase-p (phase)
  (or (equal phase 2) (equal phase 4)))

(defun fq468-width-emitted-beat (snapshot word)
  (let ((phase (car snapshot))
        (low (cadr snapshot))
        (middle (caddr snapshot))
        (shared (cadddr snapshot)))
    (cond ((equal phase 2) (logapp 256 low (logapp 256 middle (loghead 128 word))))
          ((equal phase 4) (logapp 128 shared (logapp 256 middle word)))
          (t 0))))

(defun fq468-width-advance (snapshot word)
  (let ((phase (car snapshot)))
    (list (if (equal phase 4) 0 (+ 1 phase))
          (if (equal phase 0) word (cadr snapshot))
          (if (or (equal phase 1) (equal phase 3)) word (caddr snapshot))
          (if (equal phase 2) (logtail 128 word) (cadddr snapshot)))))

; Only accepted 256-bit input words advance the adapter. At phases 2 and 4
; the same transfers enqueue packed beats in the receiving register.
(defun fq468-width-run (snapshot words)
  (if (endp words)
      (mv snapshot nil)
    (mv-let (final beats)
      (fq468-width-run (fq468-width-advance snapshot (car words)) (cdr words))
      (mv final
          (if (fq468-width-beat-phase-p (car snapshot))
              (cons (fq468-width-emitted-beat snapshot (car words)) beats)
            beats)))))

(local (defun fq468-width-after-pair (words)
  (list 0 (car words) (cadddr words) (logtail 128 (caddr words)))))

(local (defthm fq468-width-run-first-pair-at-a-boundary
  (implies (and (equal (car snapshot) 0) (<= 5 (len words)))
           (let* ((tail (nthcdr 5 words))
                  (next (fq468-width-after-pair words))
                  (even (logapp 256 (nth 0 words) (logapp 256 (nth 1 words) (loghead 128 (nth 2 words)))))
                  (odd (logapp 128 (logtail 128 (nth 2 words)) (logapp 256 (nth 3 words) (nth 4 words)))))
             (and (equal (mv-nth 0 (fq468-width-run snapshot words))
                         (mv-nth 0 (fq468-width-run next tail)))
                  (equal (mv-nth 1 (fq468-width-run snapshot words))
                         (list* even odd (mv-nth 1 (fq468-width-run next tail)))))))
  :hints (("Goal" :in-theory (enable fq468-width-run fq468-width-advance fq468-width-beat-phase-p
                                    fq468-width-emitted-beat fq468-width-after-pair nth nthcdr)
           :do-not-induct t))
  :rule-classes nil))

(local (defun fq468-width-pair-induct (j snapshot words)
  (if (zp j)
      (list snapshot words)
    (fq468-width-pair-induct (1- j) (fq468-width-after-pair words) (nthcdr 5 words)))))

(local (defthm fq468-width-nth-after-two-beats
  (implies (and (natp n) (<= 2 n))
           (equal (nth n (list* first second rest)) (nth (- n 2) rest)))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-nthcdr (n (- n 2)) (acl2::m 2)
                   (acl2::x (list* first second rest))))
           :in-theory (e/d (nthcdr) (acl2::nth-of-nthcdr nth))
           :do-not-induct t))))

(defthm fq468-width-run-emits-the-indexed-pair-of-the-accepted-word-stream
  (implies (and (equal (car snapshot) 0) (natp j) (< (+ 4 (* 5 j)) (len words)))
           (let* ((offset (* 5 j))
                  (beats (mv-nth 1 (fq468-width-run snapshot words)))
                  (w0 (nth offset words))
                  (w1 (nth (+ 1 offset) words))
                  (w2 (nth (+ 2 offset) words))
                  (w3 (nth (+ 3 offset) words))
                  (w4 (nth (+ 4 offset) words)))
             (and (equal (nth (* 2 j) beats)
                         (logapp 256 w0 (logapp 256 w1 (loghead 128 w2))))
                  (equal (nth (+ 1 (* 2 j)) beats)
                         (logapp 128 (logtail 128 w2) (logapp 256 w3 w4))))))
  :hints (("Goal" :induct (fq468-width-pair-induct j snapshot words)
           :in-theory (disable fq468-width-run fq468-width-advance fq468-width-beat-phase-p
                               fq468-width-emitted-beat logapp loghead logtail nth nthcdr))
          ("Subgoal *1/2" :use fq468-width-run-first-pair-at-a-boundary)
          ("Subgoal *1/1" :use fq468-width-run-first-pair-at-a-boundary))
  :rule-classes nil)

(defthm fq468-width-run-complete-pairs-end-at-boundary-and-emit-two-beats-each
  (implies (and (equal (car snapshot) 0) (natp pairs) (equal (len words) (* 5 pairs)))
           (and (equal (car (mv-nth 0 (fq468-width-run snapshot words))) 0)
                (equal (len (mv-nth 1 (fq468-width-run snapshot words))) (* 2 pairs))))
  :hints (("Goal" :induct (fq468-width-pair-induct pairs snapshot words)
           :in-theory (disable fq468-width-run fq468-width-advance
                               fq468-width-beat-phase-p fq468-width-emitted-beat nthcdr))
          ("Subgoal *1/2" :use fq468-width-run-first-pair-at-a-boundary)
          ("Subgoal *1/1" :in-theory (enable fq468-width-run)))
  :rule-classes nil)

(local (defthm fq468-width-nfix-of-indexed-word
  (implies (and (qpw-wordsp words) (natp n) (< n (len words)))
           (equal (nfix (nth n words)) (nth n words)))
  :hints (("Goal" :induct (qpw-tail-induct n words)
           :in-theory (enable qpw-tail-induct qpw-wordsp nth len unsigned-byte-p)))))

(defthm fq468-width-run-emits-each-indexed-reference-stripe
  (implies (and (equal (car snapshot) 0) (natp pair) (qpw-wordsp words)
                (< (+ 4 (* 5 pair)) (len words)))
           (let* ((beats (mv-nth 1 (fq468-width-run snapshot words)))
                  (packed (acl2::ssv-pack-words words)))
             (and (equal (nth (* 2 pair) beats) (acl2::ssv-stripe packed (* 2 pair)))
                  (equal (nth (+ 1 (* 2 pair)) beats) (acl2::ssv-stripe packed (+ 1 (* 2 pair)))))))
  :hints (("Goal"
           :use (fq468-five-model-words-supply-the-two-reference-stripes
                 (:instance fq468-width-run-emits-the-indexed-pair-of-the-accepted-word-stream (j pair)))
           :in-theory (disable fq468-width-run acl2::ssv-stripe
                               acl2::ssv-pack-words nth logapp loghead logtail)))
  :rule-classes nil)
