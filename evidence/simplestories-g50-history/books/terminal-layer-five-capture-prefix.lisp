(in-package "SV")

(include-book "terminal-layer-five-capture-memory" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-input-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-layer-five-capture-memory-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-final-rms-relay-memory-fsm-output-map) k outs))

(defund fq468-layer-five-capture-memory-clock (k envs outs)
  (let ((memory (fq468-layer-five-capture-memory-pin 'memory-seen k outs)))
    (and (fq468-g50-final-rms-relay-clock k envs outs)
         (unsigned-byte-p 1 (fq468-layer-five-capture-memory-pin 'write-seen k outs))
         (unsigned-byte-p 8 (fq468-layer-five-capture-memory-pin 'wr-seen k outs))
         (unsigned-byte-p 16 (fq468-layer-five-capture-memory-pin 'word-seen k outs))
         (unsigned-byte-p 4096 (4vec->upper memory))
         (unsigned-byte-p 4096 (4vec->lower memory)))))

(defthm fq468-g50-layer-five-capture-keeps-the-earlier-physical-prefix
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp count) (<= count 256)
                  (fq468-layer-five-capture-memory-clock k envs outs)
                  (or (equal (fq468-layer-five-capture-memory-pin 'write-seen k outs) 0)
                      (<= count (fq468-layer-five-capture-memory-pin 'wr-seen k outs)))
                  (fq468-g50-layer-five-resident-frame count k frame outs))
             (fq468-g50-layer-five-resident-frame count (+ 2 k) frame outs)))
  :hints (("Goal"
           :induct (fq468-g50-layer-five-resident-frame count k frame (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable (tau-system) fsm-eval g50-candidate-board-fsm fq468-layer-five-capture-memory-clock
                               fq468-layer-five-capture-memory-pin fq468-g50-layer-five-cell loghead nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-layer-five-capture-updates-only-the-selected-physical-row (row (1- count))))
           :in-theory (e/d (fq468-layer-five-capture-memory-clock fq468-layer-five-capture-memory-pin
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin fq468-g50-layer-five-cell
                            fq468-g50-final-rms-relay-clock loghead nth 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-layer-five-capture-adds-one-ordered-row-to-the-physical-frame
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (word (loghead 16 (nth count frame))))
    (implies (and (unsigned-byte-p 8 count) (not (equal word 32768))
                  (fq468-layer-five-capture-memory-clock k envs outs)
                  (equal (fq468-layer-five-capture-memory-pin 'write-seen k outs) 1)
                  (equal (fq468-layer-five-capture-memory-pin 'wr-seen k outs) count)
                  (equal (fq468-layer-five-capture-memory-pin 'word-seen k outs) word)
                  (fq468-g50-layer-five-resident-frame count k frame outs))
             (fq468-g50-layer-five-resident-frame (+ 1 count) (+ 2 k) frame outs)))
  :hints (("Goal"
           :use (fq468-g50-layer-five-capture-keeps-the-earlier-physical-prefix
                 (:instance fq468-g50-layer-five-capture-updates-only-the-selected-physical-row (row count)))
           :expand ((fq468-g50-layer-five-resident-frame (+ 1 count) (+ 2 k) frame
                                                        (fsm-eval envs initst (g50-candidate-board-fsm))))
           :in-theory (e/d (fq468-layer-five-capture-memory-clock fq468-layer-five-capture-memory-pin
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin fq468-g50-layer-five-cell
                            fq468-g50-final-rms-relay-clock loghead nth 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil)
