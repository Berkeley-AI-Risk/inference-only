(in-package "SV")

(include-book "rotary-normalizer-scratch-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-memory-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-rotary-scratch-output-map (stage)
  (case stage
    (4 (fq468-projection-query-scratch-fsm-output-map))
    (5 (fq468-projection-key-scratch-fsm-output-map))))

(defund fq468-rotary-scratch-constraints (stage)
  (case stage
    (4 (fq468-projection-query-scratch-fsm-constraints))
    (5 (fq468-projection-key-scratch-fsm-constraints))))

(local (defthm fq468-rotary-scratch-memory-observes-the-selected-write-pins
  (let ((map (fq468-rotary-scratch-output-map stage)))
    (implies (member-equal stage '(4 5))
             (equal (list (fq468-frame-buffer-pin map 'write-seen k outs)
                          (fq468-frame-buffer-pin map 'write-row-seen k outs)
                          (fq468-frame-buffer-pin map 'write-word-seen k outs))
                    (if (equal stage 4)
                        (list (fq468-projection-scratch-port-pin 'q-write k outs)
                              (fq468-projection-scratch-port-pin 'q-write-row k outs)
                              (fq468-projection-scratch-port-pin 'q-write-word k outs))
                      (list (fq468-projection-scratch-port-pin 'k-write k outs)
                            (fq468-projection-scratch-port-pin 'k-write-row k outs)
                            (fq468-projection-scratch-port-pin 'k-write-word k outs))))))
  :hints (("Goal"
           :in-theory (e/d (fq468-rotary-scratch-output-map fq468-projection-scratch-port-pin
                            fq468-frame-buffer-pin fq468-qkv-scratch-ports-fsm-output-map
                            fq468-projection-query-scratch-fsm-output-map fq468-projection-key-scratch-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil))

(defthm fq468-g50-accepted-rotary-normalization-stores-the-indexed-scratch-cell
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-rotary-scratch-output-map stage))
         (rows (if (equal stage 4) 256 128)))
    (implies (and (natp k) (member-equal stage '(4 5)) (natp slot) (< slot rows)
                  (unsigned-byte-p 16 mantissa)
                  (fq468-rotary-scratch-write-context stage slot k envs outs)
                  (fq468-projection-scratch-sampled-write
                   map (fq468-rotary-scratch-constraints stage) (if (equal stage 4) 8 7) k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0))))
             (equal (fq468-projection-scratch-indexed-cell map rows slot (+ 2 k) outs) mantissa)))
  :hints (("Goal"
           :use (fq468-g50-accepted-rotary-normalizer-result-drives-its-indexed-q-or-k-write
                 fq468-projection-query-scratch-sampled-cell-update fq468-projection-key-scratch-sampled-cell-update
                 (:instance fq468-rotary-scratch-memory-observes-the-selected-write-pins
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-rotary-scratch-output-map fq468-rotary-scratch-constraints unsigned-byte-p)
                           (fq468-outputs fq468-frame-buffer-pin fq468-rotary-scratch-write-context
                            fq468-projection-scratch-sampled-write fq468-projection-scratch-indexed-cell
                            fq468-projection-write-pin fq468-projection-written-result fq468-projection-scratch-port-pin))
           :do-not-induct t))
  :rule-classes nil)
