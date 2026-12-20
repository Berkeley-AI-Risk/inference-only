(in-package "SV")

(include-book "service-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; nil denotes no raw write. A write of token zero is distinct from nil.
(defund fq684-ram-write (k outs)
  (cond ((equal (fq468-tape-pin 'append-seen k outs) 1)
         (fq468-tape-pin 'token-seen k outs))
        ((equal (fq468-head-tape-pin 'commit-seen k outs) 1)
         (fq676-pin 'winner-seen k outs))
        (t nil)))

(defund fq684-ram-erase-p (k outs)
  (fq684-ram-erase (fq676-pin 'reset-low-seen k outs)
                   (fq676-pin 'reset-rise-seen (+ 1 k) outs)
                   (fq676-pin 'reset-after-seen (+ 2 k) outs)
                   (fq676-pin 'clear-low-seen k outs)))

(defund fq684-ram-extend-p (k outs)
  (fq684-ram-extend (fq676-pin 'fail-seen k outs) (fq676-pin 'owner-seen k outs)
                    (fq676-pin 'extra-row-seen k outs) (fq468-tape-pin 'append-seen k outs)
                    (fq468-head-tape-pin 'commit-seen k outs)))

(defund fq684-ram-next (tape k outs)
  (cond ((fq684-ram-erase-p k outs) nil)
        ((fq684-ram-extend-p k outs) (append tape (list (fq684-ram-write k outs))))
        (t tape)))

(local
 (defthm fq684-ram-clocks-and-contacts-agree
   (and (equal (fq468-first-tape-edge-fsm-constraints) (fq676-step-ports-fsm-constraints))
        (equal (fq468-head-tape-edge-fsm-constraints) (fq676-step-ports-fsm-constraints))
        (equal (fq468-head-tape-pin 'append-seen k outs) (fq468-tape-pin 'append-seen k outs))
        (equal (fq468-tape-pin 'count-seen k outs) (fq676-pin 'tape-seen k outs))
        (equal (fq468-head-tape-pin 'count-seen k outs) (fq676-pin 'tape-seen k outs))
        (equal (fq468-head-tape-pin 'token-seen k outs) (fq676-pin 'winner-seen k outs))
        (equal (fq468-tape-pin 'phase-seen k outs) (fq676-pin 'phase-seen k outs))
        (equal (fq468-tape-pin 'position-seen k outs) (fq676-pin 'position-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-tape-pin fq468-head-tape-pin fq676-pin
                             (:e fq468-head-tape-edge-fsm-output-map)
                             (:e fq468-first-tape-edge-fsm-output-map)
                             (:e fq676-step-ports-fsm-output-map)
                             (:e fq468-first-tape-edge-fsm-constraints)
                             (:e fq468-head-tape-edge-fsm-constraints)
                             (:e fq676-step-ports-fsm-constraints))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

; Every raw write has a physical destination and a defined 12-bit word.
; Even malformed 12-bit APPENDs are covered at this level. They may
; simultaneously raise a protocol fault.
(defthm fq684-ram-g50-update-classification
  (let* ((outs (fq468-outputs envs initst))
         (count (fq676-pin 'tape-seen k outs))
         (next (fq676-pin 'tape-seen (+ 2 k) outs))
         (write (fq684-ram-write k outs)))
    (implies (and (fq684-ram-clock-p k envs outs) (fq676-reached-p k outs))
             (and (equal next (cond ((fq684-ram-erase-p k outs) 0)
                                    ((fq684-ram-extend-p k outs) (+ 1 count))
                                    (t count)))
                  (implies (fq684-ram-extend-p k outs) write)
                  (implies write (and (< count 2049) (unsigned-byte-p 12 write))))))
  :hints (("Goal"
           :use fq684-ram-g50-actual-write-enables-and-count
           :in-theory (e/d (fq684-ram-port-equations-p fq684-ram-ports fq684-ram-clock-p
                            fq684-ram-erase-p fq684-ram-extend-p fq684-ram-write)
                           ((tau-system) fq468-outputs unsigned-byte-p))
           :expand ((:free (fail owner extra-row append generated)
                     (fq684-ram-extend fail owner extra-row append generated)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-ram-watch-qualification
   (let* ((outs (fq468-outputs envs initst))
          (count (fq676-pin 'tape-seen k outs))
          (write (fq684-ram-write k outs)))
     (implies (and (fq684-ram-clock-p k envs outs) (fq676-reached-p k outs))
              (if (and (equal slot count) write)
                  (or (and (fq468-tape-indexed-append-clock k envs outs)
                           (equal (fq468-tape-pin 'count-seen k outs) slot)
                           (equal (fq468-tape-pin 'token-seen k outs) write))
                      (equal (fq468-shell-tape-write-token slot k envs outs) write))
                (fq468-tape-preserves-watched-clock slot k envs outs))))
   :hints (("Goal"
            :use (fq684-ram-g50-actual-write-enables-and-count
                  (:instance fq684-ram-clocks-and-contacts-agree
                             (outs (fq468-outputs envs initst))))
            :in-theory (e/d (fq684-ram-port-equations-p fq684-ram-ports fq684-ram-clock-p
                             fq684-ram-write fq676-clock-p fq676-reached-p fq676-shell-invariant
                             fq468-tape-indexed-append-clock fq468-tape-preserves-watched-clock
                             fq468-shell-tape-write-token fq468-shell-tape-generated-write-clock)
                            ((tau-system) fq468-outputs unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-ram-g50-every-write-and-retained-word
  (let* ((outs (fq468-outputs envs initst))
         (prior (fq468-tape-watched-word slot k outs))
         (count (fq676-pin 'tape-seen k outs))
         (write (fq684-ram-write k outs))
         (install (and (equal count slot) write)))
    (implies (and (natp k) (natp slot) (< slot 2049)
                  (fq684-ram-clock-p k envs outs) (fq676-reached-p k outs)
                  (or install (integerp prior)))
             (equal (fq468-tape-watched-word slot (+ 2 k) outs)
                    (if install write prior))))
  :hints (("Goal"
           :use (fq684-ram-watch-qualification
                 fq468-g50-qualified-append-selects-one-watched-tape-word
                 fq468-g50-watched-tape-write-uses-the-accepted-token
                 fq468-g50-one-unselected-clock-preserves-the-watched-tape-word)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq684-ram-g50-indexed-read
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq676-pin 'position-seen k outs))
         (word (fq468-tape-watched-word slot k outs)))
    (implies (and (fq676-clock-p k envs outs) (fq676-reached-p k outs)
                  (equal (fq676-pin 'phase-seen k outs) 1) (integerp word))
             (equal (fq468-tape-pin 'read-token (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq684-ram-clocks-and-contacts-agree
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-qualified-replay-latches-the-indexed-watched-tape-word
                            (slot (fq676-pin 'position-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq676-clock-p fq676-reached-p fq676-shell-invariant
                            fq468-tape-indexed-replay-clock)
                           ((tau-system) fq468-outputs unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
