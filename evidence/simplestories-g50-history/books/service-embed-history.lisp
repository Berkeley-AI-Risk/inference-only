(in-package "SV")

(include-book "service-embed-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Follow the handshake on the fixed embedding child, independently of
; what was recorded by the synchronous read monitor.
(defund fq684-feed (k outs prior)
  (cond ((equal (fq676-pin 'step-take k outs) 1) nil)
        ((fq684-embed-fire k outs) (append prior (list (fq684-embed-token k outs))))
        (t prior)))

(defun fq684-embeddings (reset n outs)
  (if (zp n) nil
    (fq684-feed (fq684-time reset (1- n)) outs
                (fq684-embeddings reset (1- n) outs))))

; At most the last RAM read awaits consumption. Only phase 2 has
; that extra word, and it remains available through backpressure.
(defund fq684-fed (k outs sent rec)
  (let ((latch (fq468-tape-pin 'read-token k outs)))
    (implies (fq684-active k outs)
             (if (equal (fq676-pin 'phase-seen k outs) 2)
                 (and (unsigned-byte-p 12 latch)
                      (equal (nth 4 rec) (append sent (list latch))))
               (equal (nth 4 rec) sent)))))

(defund fq684-feed-at (reset n outs)
  (fq684-fed (fq684-time reset n) outs
             (fq684-embeddings reset n outs) (fq684-transcript reset n outs)))

(local
 (defthm fq684-load-word-domain
   (let* ((outs (fq468-outputs envs initst))
          (p (fq676-pin 'position-seen k outs)))
     (implies (and (fq676-reached-p k outs) (equal (fq676-pin 'phase-seen k outs) 1))
              (and (natp p) (< p 2049))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant
                                       unsigned-byte-p acl2::integer-range-p)))
   :rule-classes nil))

(local
 (defthm fq684-load-word-width
   (let* ((outs (fq468-outputs envs initst)))
     (implies (and (fq684-ram-from-reset-p reset n k envs outs)
                   (fq676-clock-p k envs outs)
                   (equal (fq676-pin 'phase-seen k outs) 1))
              (unsigned-byte-p 12 (fq468-tape-pin 'read-token (+ 2 k) outs))))
   :hints (("Goal"
            :use ((:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                             (end k) (slot 0))
                  fq684-load-word-domain
                  (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                             (end k) (slot (fq676-pin 'position-seen k (fq468-outputs envs initst))))
                  (:instance fq684-ram-g50-every-tape-read-loads-the-selected-history-word
                             (end k)))
            :in-theory (union-theories (theory 'minimal-theory) '((:e natp)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-read-log-update
   (equal (nth 4 (fq684-observe n tape action address data rec))
          (cond ((eq action :step) nil)
                ((eq action :read) (append (nth 4 rec) (list data)))
                (t (nth 4 rec))))
   :hints (("Goal" :in-theory (enable fq684-observe nth)))))


(local
 (defthm fq684-feed-edge
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq684-ram-from-reset-p reset n k envs outs)
                   (fq676-reached-p k outs) (fq676-clock-p k envs outs)
                   (fq684-flow-at k outs) (fq684-fed k outs sent rec))
              (fq684-fed (+ 2 k) outs (fq684-feed k outs sent)
                         (fq684-observe n tape (fq684-action k outs)
                                        (fq684-address k outs) (fq684-data k outs) rec))))
   :hints (("Goal"
            :cases ((equal (fq676-pin 'step-take k (fq468-outputs envs initst)) 1)
                    (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 1)
                    (equal (fq676-pin 'phase-seen k (fq468-outputs envs initst)) 2))
            :use (fq684-load-word-width fq684-g50-embed-edge
                  (:instance fq684-embed-token-is-tape-latch (outs (fq468-outputs envs initst)))
                  (:instance fq684-surviving-clock (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq684-fed fq684-feed fq684-embed-fire fq684-action fq684-data)
                            ((tau-system) fq468-outputs nth binary-append unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-embeddings-step
   (implies (natp n)
            (equal (fq684-embeddings reset (+ 1 n) outs)
                   (fq684-feed (fq684-time reset n) outs (fq684-embeddings reset n outs))))
   :hints (("Goal" :expand (fq684-embeddings reset (+ 1 n) outs)))
   :rule-classes nil))

(local
 (defthm fq684-next-feed
   (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
     (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                   (fq684-ram-clock-p k envs outs)
                   (fq684-feed-at reset n outs))
              (fq684-feed-at reset (+ 1 n) outs)))
   :hints (("Goal"
            :use (fq684-g50-transcript-through-every-prefix
                  (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                             (end (fq684-time reset n)) (slot 0))
                  (:instance fq684-g50-one-clock-tracks-the-replay-frontier
                             (k (fq684-time reset n)))
                  (:instance fq684-transcript-step (outs (fq468-outputs envs initst)))
                  (:instance fq684-embeddings-step (outs (fq468-outputs envs initst)))
                  (:instance fq684-feed-edge
                    (k (fq684-time reset n))
                    (tape (fq684-tape reset n (fq468-outputs envs initst)))
                    (rec (fq684-transcript reset n (fq468-outputs envs initst)))
                    (sent (fq684-embeddings reset n (fq468-outputs envs initst)))))
            :in-theory (union-theories (theory 'minimal-theory)
                        '((:e natp) fq684-ram-clock-p fq684-tracked fq684-feed-at fq684-time-next))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-g50-embedding-through-every-prefix
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs))
             (fq684-feed-at reset n outs)))
  :hints (("Goal" :induct (fq684-clock-induct n)
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq684-qualified-shorter-prefix (outs (fq468-outputs envs initst)))
                 (:instance fq684-next-feed (n (1- n))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq684-g50-reset-starts-idle (k reset)))
           :in-theory (e/d (fq684-feed-at fq684-fed fq684-active
                            fq684-ram-from-reset-p (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-embeddings fq684-transcript))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-g50-all-read-words-reach-embedding
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                  (equal (fq676-pin 'phase-seen k outs) 22))
             (equal (fq684-embeddings reset n outs) (nth 4 (fq684-transcript reset n outs)))))
  :hints (("Goal"
           :use fq684-g50-embedding-through-every-prefix
           :in-theory (e/d (fq684-feed-at fq684-fed fq684-active (:e fq684-live))
                           ((tau-system) fq468-outputs fq684-embeddings fq684-transcript nth))
           :do-not-induct t))
  :rule-classes nil)
