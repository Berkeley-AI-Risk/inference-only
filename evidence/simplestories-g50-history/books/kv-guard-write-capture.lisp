(in-package "SV")

(include-book "kv-guard-write-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-typed-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-guard-write-capture-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-guard-write-capture-ports-fsm-output-map) k outs))

(defund fq468-kv-guard-captured-write (k outs)
  (list (fq468-kv-guard-write-capture-pin 'next-layer k outs)
        (fq468-kv-guard-write-capture-pin 'next-position k outs)
        (fq468-kv-guard-write-capture-pin 'next-head k outs)
        (fq468-kv-guard-write-capture-pin 'next-word k outs)
        (fq468-kv-guard-write-capture-pin 'next-data k outs)))

(defund fq468-kv-guard-source-write (k outs)
  (list (fq468-kv-write-guard-pin 'write-layer k outs)
        (fq468-kv-write-guard-pin 'write-position k outs)
        (fq468-kv-write-guard-pin 'write-head k outs)
        (fq468-kv-write-guard-pin 'write-word k outs)
        (fq468-kv-write-guard-pin 'write-data k outs)))

(defund fq468-kv-guard-write-captured-clock (k envs outs)
  (let* ((rise (+ 1 k))
         (layer (fq468-kv-write-guard-pin 'write-layer k outs))
         (position (fq468-kv-write-guard-pin 'write-position k outs))
         (head (fq468-kv-write-guard-pin 'write-head k outs))
         (word (fq468-kv-write-guard-pin 'write-word k outs))
         (data (fq468-kv-write-guard-pin 'write-data k outs)))
    (and (fq468-clock (fq468-kv-guard-write-capture-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-guard-write-capture-pin 'state-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'owner-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'aborted-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'clear-low-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'terminal-low-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'terminal-rise-seen rise outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'fire-seen k outs) 1)
         (equal (fq468-kv-guard-write-capture-pin 'read-fire-seen k outs) 0)
         (equal (fq468-kv-guard-write-capture-pin 'legal-seen k outs) 1)
         (equal (fq468-kv-guard-write-capture-pin 'fire-rise-seen rise outs) 1)
         (equal (fq468-kv-guard-write-capture-pin 'legal-rise-seen rise outs) 1)
         (unsigned-byte-p 3 layer) (unsigned-byte-p 12 position)
         (unsigned-byte-p 2 head) (< head 2) (unsigned-byte-p 4 word) (unsigned-byte-p 256 data)
         (equal (fq468-kv-guard-write-capture-pin 'layer-rise-seen rise outs) layer)
         (equal (fq468-kv-guard-write-capture-pin 'position-rise-seen rise outs) position)
         (equal (fq468-kv-guard-write-capture-pin 'head-rise-seen rise outs) head)
         (equal (fq468-kv-guard-write-capture-pin 'word-rise-seen rise outs) word)
         (equal (fq468-kv-guard-write-capture-pin 'data-rise-seen rise outs) data))))

(defthm fq468-g50-kv-guard-capture-saves-the-accepted-physical-port-record
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-guard-write-captured-clock k envs outs)
             (and (equal (fq468-kv-guard-write-capture-pin 'next-state (+ 2 k) outs) 1)
                  (equal (fq468-kv-guard-write-capture-pin 'next-owner (+ 2 k) outs) 1)
                  (equal (fq468-kv-guard-write-capture-pin 'next-aborted (+ 2 k) outs) 0)
                  (equal (fq468-kv-guard-captured-write (+ 2 k) outs)
                         (fq468-kv-guard-source-write k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-guard-latches-a-legal-write-record-and-owns-the-request
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-guard-write-captured-clock fq468-kv-guard-captured-write fq468-kv-guard-source-write
                 fq468-kv-guard-write-capture-pin fq468-kv-write-guard-pin fq468-clock fq468-outputs
                 fq468-kv-guard-write-capture-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
