(in-package "SV")

(include-book "projection-normalizer-record-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-record-ram-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-record-ram-fsm-output-map) key k outs))

(defund fq468-projection-record-slot (slot k outs)
  (4vec-part-select (* 58 (- 681 slot)) 58 (fq468-projection-record-ram-pin 'memory-seen k outs)))

(defund fq468-projection-record-write-to-slot (slot k outs)
  (and (equal (fq468-projection-record-ram-pin 'write-seen k outs) 1)
       (equal (fq468-projection-record-ram-pin 'row-seen k outs) slot)))

(defund fq468-projection-record-write-word (k outs)
  (logapp 50 (fq468-projection-record-ram-pin 'raw-seen k outs)
          (fq468-projection-record-ram-pin 'exp-seen k outs)))

(defund fq468-projection-record-clock (k envs outs)
  (let ((write (fq468-projection-record-ram-pin 'write-seen k outs))
        (row (fq468-projection-record-ram-pin 'row-seen k outs)))
    (and (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 write) (unsigned-byte-p 10 row)
         (implies (equal write 1)
                  (and (< row 682)
                       (unsigned-byte-p 50 (fq468-projection-record-ram-pin 'raw-seen k outs))
                       (unsigned-byte-p 8 (fq468-projection-record-ram-pin 'exp-seen k outs)))))))

(local (defthm fq468-projection-record-ram-reconstructs-its-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
               (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local (defthm fq468-projection-record-ram-has-two-bounded-rails
  (let ((mem (fq468-projection-record-ram-pin 'memory-seen k outs)))
    (and (unsigned-byte-p 39556 (4vec->upper mem))
         (unsigned-byte-p 39556 (4vec->lower mem))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-record-ram-fsm-output-map
                            4vec-concat 2vec-p 2vec->val)
                           (lhs-eval-zx unsigned-byte-p nth))))))

(defthm fq468-g50-projection-record-clock-writes-or-holds-the-watched-slot
  (let* ((outs (fq468-outputs envs initst))
         (write (fq468-projection-record-write-to-slot slot k outs))
         (prior (fq468-projection-record-slot slot k outs)))
    (implies (and (fq468-projection-record-clock k envs outs)
                  (unsigned-byte-p 10 slot) (< slot 682)
                  (or write (integerp prior)))
             (equal (fq468-projection-record-slot slot (+ 2 k) outs)
                    (if write (fq468-projection-record-write-word k outs) prior))))
  :hints (("Goal"
           :use ((:instance fq468-projection-record-ram-has-two-bounded-rails
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-normalizer-ram-captures-the-raw-value-and-exponent
                    (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-normalizer-ram-retains-a-known-unselected-record
                    (base-cycle k) (base-cycle+2 (+ 2 k)) (watched slot)
                    (hi (4vec->upper (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst))))
                    (lo (4vec->lower (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-record-clock
                            fq468-projection-record-slot fq468-projection-record-write-to-slot
                            fq468-projection-record-write-word fq468-projection-record-ram-pin
                            fq468-frame-buffer-pin fq468-projection-normalizer-record-ram-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm 4vec->upper 4vec->lower
                            lhs-eval-zx lhs-eval-zx-of-cons 4vec-part-select unsigned-byte-p nth nthcdr take
                            fq468-projection-record-ram-has-two-bounded-rails
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-record-read-loads-the-watched-slot
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
                  (equal (fq468-projection-record-ram-pin 'read-seen k outs) 1)
                  (equal (fq468-projection-record-ram-pin 'scan-seen k outs) slot)
                  (unsigned-byte-p 10 slot) (< slot 682)
                  (integerp (fq468-projection-record-slot slot k outs)))
             (equal (fq468-projection-record-ram-pin 'next-read (+ 2 k) outs)
                    (fq468-projection-record-slot slot k outs))))
  :hints (("Goal"
           :use ((:instance fq468-projection-record-ram-has-two-bounded-rails
                    (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-normalizer-ram-reads-the-pre-edge-record
                    (base-cycle k) (base-cycle+2 (+ 2 k))
                    (hi (4vec->upper (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst))))
                    (lo (4vec->lower (fq468-projection-record-ram-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-record-slot
                            fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-normalizer-record-ram-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm 4vec->upper 4vec->lower
                            lhs-eval-zx lhs-eval-zx-of-cons 4vec-part-select unsigned-byte-p nth nthcdr take
                            fq468-projection-record-ram-has-two-bounded-rails
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

