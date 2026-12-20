(in-package "SV")

(include-book "terminal-layer-five-stream-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-hidden-read-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-relay-memory-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-terminal-sequence-stream-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-terminal-sequence-stream-ports-fsm-output-map) name k outs))

(defund fq468-terminal-hidden-read-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-terminal-hidden-read-ports-fsm-output-map) name k outs))

(defund fq468-terminal-layer-five-shell-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-terminal-layer-five-shell-ports-fsm-output-map) name k outs))

(defthm fq468-g50-terminal-stream-observes-the-physical-hidden-ram-and-exponent
  (let ((ram (fq468-projection-residual-hidden-scratch-fsm-output-map)))
    (and (equal (fq468-terminal-sequence-stream-pin 'requested-row k outs)
                (fq468-terminal-hidden-read-pin 'index-seen k outs))
         (equal (fq468-terminal-sequence-stream-pin 'word-seen k outs)
                (fq468-terminal-hidden-read-pin 'result-word k outs))
         (equal (fq468-terminal-sequence-stream-pin 'source-seen k outs)
                (fq468-terminal-hidden-read-pin 'result-code k outs))
         (equal (fq468-terminal-hidden-read-pin 'read-enable k outs)
                (fq468-frame-buffer-pin ram 'read-seen k outs))
         (equal (fq468-terminal-hidden-read-pin 'read-row k outs)
                (fq468-frame-buffer-pin ram 'read-row-seen k outs))
         (equal (fq468-terminal-hidden-read-pin 'word-seen k outs)
                (fq468-frame-buffer-pin ram 'next-read-word k outs))
         (equal (fq468-terminal-hidden-read-pin 'write-enable k outs)
                (fq468-frame-buffer-pin ram 'write-seen k outs))
         (equal (fq468-terminal-hidden-read-pin 'code-seen k outs)
                (fq468-frame-buffer-pin (fq468-residual-ports-fsm-output-map) 'he-seen k outs))))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-terminal-sequence-stream-pin fq468-terminal-hidden-read-pin fq468-frame-buffer-pin
                 (:e fq468-terminal-sequence-stream-ports-fsm-output-map)
                 (:e fq468-terminal-hidden-read-ports-fsm-output-map) (:e fq468-residual-ports-fsm-output-map)
                 (:e fq468-projection-residual-hidden-scratch-fsm-output-map))
                ((tau-system) lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-terminal-sequencer-and-shell-share-the-layer-five-transfer
  (let ((ram (fq468-final-rms-relay-memory-fsm-output-map)))
    (and (equal (fq468-terminal-sequence-stream-pin 'ready-seen k outs)
                (fq468-terminal-layer-five-shell-pin 'ready k outs))
         (equal (fq468-terminal-sequence-stream-pin 'valid k outs)
                (fq468-terminal-layer-five-shell-pin 'valid-seen k outs))
         (equal (fq468-terminal-sequence-stream-pin 'offered-row k outs)
                (fq468-terminal-layer-five-shell-pin 'row-seen k outs))
         (equal (fq468-terminal-sequence-stream-pin 'offered-word k outs)
                (fq468-terminal-layer-five-shell-pin 'word-seen k outs))
         (equal (fq468-terminal-sequence-stream-pin 'offered-code k outs)
                (fq468-terminal-layer-five-shell-pin 'exponent-seen k outs))
         (equal (fq468-terminal-sequence-stream-pin 'last-row k outs)
                (fq468-terminal-layer-five-shell-pin 'last-seen k outs))
         (equal (fq468-terminal-layer-five-shell-pin 'stored k outs)
                (fq468-frame-buffer-pin ram 'write-seen k outs))
         (equal (fq468-terminal-layer-five-shell-pin 'row-seen k outs)
                (fq468-frame-buffer-pin ram 'wr-seen k outs))
         (equal (fq468-terminal-layer-five-shell-pin 'word-seen k outs)
                (fq468-frame-buffer-pin ram 'word-seen k outs))))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-terminal-sequence-stream-pin fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin
                 (:e fq468-terminal-sequence-stream-ports-fsm-output-map)
                 (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                 (:e fq468-final-rms-relay-memory-fsm-output-map))
                ((tau-system) lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil)
