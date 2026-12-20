(in-package "SV")

(include-book "service-uart-exits" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-embed-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq684-credit-at-any-prefix
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq684-history reset n envs outs) (posp i) (<= i n))
              (equal (fq676-pin 'committed-seen (fq684-time reset i) outs)
                     (fq684-retired reset i outs))))
   :hints (("Goal"
            :use ((:instance fq684-history-prefix (outs (fq468-outputs envs initst)))
                  (:instance fq684-g50-committed-count-is-the-retirement-history (n i)))
            :in-theory (e/d (fq684-history) ((tau-system) fq468-outputs fq684-retired))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-g50-reply-after-delivery
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (token (fq684-win-pin 'generated k outs))
         (frame (fq468-uart-step-frame token)))
    (implies (and (fq684-history reset n envs outs)
                  (fq684-uart-capture-p k outs)
                  (fq684-uart-window 10855 (+ 2 k) envs outs))
             (and (equal (fq684-uart-pads 10855 (+ 2 k) outs) (fq684-uart-waveform frame))
                  (equal (fq468-uart-frame-token frame) token)
                  (equal (car (fq684-uart-tx-at (+ 21712 k) outs)) 0)
                  (equal (fq684-uart-queue-at (+ 21712 k) outs) '(0 0 0 0 0 0)))))
  :hints (("Goal"
           :use ((:instance fq684-uart-captured-step-returns-its-token-over-uart
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-uart-owner-aliases
                    (outs (fq468-outputs envs initst)) (k (fq684-time reset n))))
           :in-theory (union-theories (theory 'minimal-theory) '(fq684-history))
           :do-not-induct t))
  :rule-classes nil)


(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defthm fq684-g50-last-word
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (fq684-history reset n envs outs)
                  (equal (fq684-service reset n envs outs) (append source (list word))))
             (and (< (len source) 2049)
                  (equal (fq676-pin 'tape-seen k outs) (+ 1 (len source)))
                  (equal (fq468-tape-watched-word (len source) k outs) word))))
  :hints (("Goal"
           :use ((:instance fq684-g50-physical-tape-refines-service (slot (len source)))
                 (:instance fq684-g50-physical-tape-refines-service (slot 0))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                            (end (fq684-time reset n)) (slot 0)))
           :in-theory (e/d (fq684-history fq676-reached-p fq676-shell-invariant
                            acl2::len-of-append acl2::nth-of-append nth)
                           ((tau-system) fq468-outputs fq684-service fq684-ram-run
                            unsigned-byte-p binary-append))
           :do-not-induct t))
  :rule-classes nil)


; All quantities below come from one unforced run. The proof does not
; quantify over proposed request indices, replay or publication times,
; winners, reply bits, memory initial contents or expected tapes.
(defthm fq684-g50-every-successful-step-refines-the-inference-service
  (let* ((outs (fq468-outputs envs initst))
         (k (fq684-time reset n))
         (rec (fq684-transcript reset n outs))
         (i (nth 0 rec))
         (start (fq684-time reset i))
         (entry (fq684-service reset i envs outs))
         (base (fq684-retired reset i outs))
         (limit (len entry))
         (token (fq684-win-pin 'generated k outs))
         (frame (fq468-uart-step-frame token)))
    (implies (and (fq684-history reset n envs outs)
                  (fq684-win-history reset n envs outs)
                  (or (fq684-deliverable k outs) (fq684-uart-capture-p k outs))
                  (fq684-uart-window 10855 (+ 2 k) envs outs))
             (and (posp i) (< i n)
                  (fq684-uart-step-accepted-p start outs)
                  (equal (nth 1 (fq684-uart-decision (+ 2 reset) (1- i) start envs outs)) 1)
                  (equal (fq676-pin 'phase-seen start outs) 0)
                  (equal (fq676-pin 'phase-seen (+ 2 start) outs) 1)
                  (natp base) (< base limit) (< limit 2049)
                  (equal (nth 3 rec) (fq684-slots base limit))
                  (equal (nth 4 rec) (nthcdr base entry))
                  (equal (fq684-embeddings reset n outs) (nthcdr base entry))
                  (equal (fq684-retired reset n outs) limit)
                  (equal (fq676-pin 'committed-seen k outs) limit)
                  (< token 4019)
                  (equal (fq684-winners reset n outs) (list token))
                  (equal (nth 5 rec) (list token))
                  (equal (fq684-service reset n envs outs) (append entry (list token)))
                  (equal (fq684-tape reset n outs) (append entry (list token)))
                  (equal (fq676-pin 'tape-seen k outs) (+ 1 limit))
                  (equal (fq468-tape-watched-word limit k outs) token)
                  (fq684-uart-capture-p k outs)
                  (not (fq684-uart-pending-p (+ 2 k) outs))
                  (equal (fq684-uart-pads 10855 (+ 2 k) outs) (fq684-uart-waveform frame))
                  (equal (fq468-uart-frame-token frame) token)
                  (equal (car (fq684-uart-tx-at (+ 21712 k) outs)) 0)
                  (equal (fq684-uart-queue-at (+ 21712 k) outs) '(0 0 0 0 0 0)))))
  :hints (("Goal"
           :use (fq684-g50-captured-step fq684-g50-all-read-words-reach-embedding
                 fq684-g50-ready-delivers-and-capture-is-owned
                 fq684-g50-reply-after-delivery
                 (:instance fq684-credit-at-any-prefix (i n))
                 (:instance fq684-credit-at-any-prefix
                    (i (nth 0 (fq684-transcript reset n (fq468-outputs envs initst)))))
                 (:instance fq684-g50-last-word
                    (source (fq684-service reset
                              (nth 0 (fq684-transcript reset n (fq468-outputs envs initst)))
                              envs (fq468-outputs envs initst)))
                    (word (fq684-win-pin 'generated (fq684-time reset n)
                                         (fq468-outputs envs initst)))))
           :in-theory (e/d (fq684-history)
                           ((tau-system) fq468-outputs fq684-retired fq684-transcript
                            fq684-service fq684-winners fq684-embeddings nth nthcdr binary-append fq684-slots
                            fq468-uart-step-frame fq684-uart-pads fq684-uart-window
                            fq684-uart-waveform fq468-uart-frame-token))
           :do-not-induct t))
  :rule-classes nil)
