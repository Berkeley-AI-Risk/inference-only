(in-package "SV")

(include-book "kv-guard-owned-write-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-write-boundary-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-write-capture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-guard-owned-write-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-guard-owned-write-ports-fsm-output-map) k outs))

(defund fq468-kv-guard-boundary-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-guard-write-boundary-ports-fsm-output-map) k outs))

(defund fq468-kv-guard-boundary-write (k outs)
  (list (fq468-kv-guard-boundary-pin 'request-layer k outs)
        (fq468-kv-guard-boundary-pin 'request-position k outs)
        (fq468-kv-guard-boundary-pin 'request-head k outs)
        (fq468-kv-guard-boundary-pin 'request-word k outs)
        (fq468-kv-guard-boundary-pin 'request-data k outs)))

(defund fq468-kv-guard-owned-write-clock (k envs outs)
  (let* ((rise (+ 1 k))
         (phase (fq468-kv-guard-owned-write-pin 'phase-seen k outs))
         (ready (fq468-kv-guard-owned-write-pin 'ready-seen k outs))
         (complete (fq468-kv-guard-owned-write-pin 'complete-seen k outs)))
    (and (fq468-clock (fq468-kv-guard-owned-write-ports-fsm-constraints) k envs outs)
         (member-equal phase '(1 2 3))
         (equal (fq468-kv-guard-owned-write-pin 'owner-seen k outs) 1)
         (equal (fq468-kv-guard-owned-write-pin 'aborted-seen k outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'clear-low-seen k outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'terminal-low-seen k outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'terminal-rise-seen rise outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'write-fire-seen k outs) 0)
         (equal (fq468-kv-guard-owned-write-pin 'write-fire-rise-seen rise outs) 0)
         (unsigned-byte-p 3 (fq468-kv-guard-owned-write-pin 'layer-seen k outs))
         (unsigned-byte-p 12 (fq468-kv-guard-owned-write-pin 'position-seen k outs))
         (unsigned-byte-p 1 (fq468-kv-guard-owned-write-pin 'head-seen k outs))
         (unsigned-byte-p 4 (fq468-kv-guard-owned-write-pin 'word-seen k outs))
         (unsigned-byte-p 256 (fq468-kv-guard-owned-write-pin 'data-seen k outs))
         (unsigned-byte-p 3 (fq468-kv-guard-owned-write-pin 'chunk-seen k outs))
         (unsigned-byte-p 1 ready) (unsigned-byte-p 1 complete)
         (equal (fq468-kv-guard-owned-write-pin 'ready-rise-seen rise outs) ready)
         (equal (fq468-kv-guard-owned-write-pin 'complete-rise-seen rise outs) complete))))

(defthm fq468-g50-kv-guard-owned-clock-preserves-record-and-advances-the-ddr-phase
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-kv-guard-owned-write-pin 'phase-seen k outs))
         (ready (fq468-kv-guard-owned-write-pin 'ready-seen k outs))
         (complete (fq468-kv-guard-owned-write-pin 'complete-seen k outs))
         (head (fq468-kv-guard-owned-write-pin 'head-seen k outs))
         (word (fq468-kv-guard-owned-write-pin 'word-seen k outs))
         (chunk (fq468-kv-guard-owned-write-pin 'chunk-seen k outs))
         (next (+ 2 k)))
    (implies (fq468-kv-guard-owned-write-clock k envs outs)
             (and (equal (fq468-kv-guard-captured-write next outs) (fq468-kv-guard-captured-write k outs))
                  (equal (fq468-kv-guard-owned-write-pin 'phase-seen next outs)
                         (fq468-kv-guard-owned-write-next-state phase ready complete chunk head word))
                  (equal (fq468-kv-guard-owned-write-pin 'chunk-seen next outs)
                         (fq468-kv-guard-owned-write-next-chunk phase complete chunk))
                  (equal (fq468-kv-guard-owned-write-pin 'owner-seen next outs) 1)
                  (equal (fq468-kv-guard-owned-write-pin 'aborted-seen next outs) 0)
                  (equal (fq468-kv-guard-boundary-pin 'completion-ready k outs) (if (equal phase 2) 1 0))
                  (equal (fq468-kv-write-guard-pin 'completion-valid k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-guard-keeps-the-owned-word-through-issue-completion-and-store
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-guard-owned-write-clock fq468-kv-guard-captured-write
                 fq468-kv-guard-owned-write-pin fq468-kv-guard-write-capture-pin
                 fq468-kv-guard-boundary-pin fq468-kv-write-guard-pin fq468-clock fq468-outputs
                 fq468-kv-guard-owned-write-ports-fsm-output-map fq468-kv-guard-write-capture-ports-fsm-output-map
                 fq468-kv-guard-write-boundary-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-guard-boundary-write-clock (k envs outs)
  (let ((layer (fq468-kv-guard-boundary-pin 'layer-seen k outs))
        (position (fq468-kv-guard-boundary-pin 'position-seen k outs))
        (word (fq468-kv-guard-boundary-pin 'word-seen k outs)))
    (and (natp k) (< k (len envs))
         (lhprobe-constraintlist-overridemux-eval
          (fq468-kv-guard-write-boundary-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-kv-guard-boundary-pin 'live-seen k outs) 1)
         (equal (fq468-kv-guard-boundary-pin 'phase-seen k outs) 1)
         (unsigned-byte-p 3 layer) (< layer 6)
         (unsigned-byte-p 12 position) (< position 2048)
         (unsigned-byte-p 1 (fq468-kv-guard-boundary-pin 'head-seen k outs))
         (unsigned-byte-p 4 word) (< word 9)
         (unsigned-byte-p 256 (fq468-kv-guard-boundary-pin 'data-seen k outs)))))

(defthm fq468-g50-kv-guard-requests-its-saved-word-and-typed-address
  (let* ((outs (fq468-outputs envs initst))
         (layer (fq468-kv-guard-boundary-pin 'layer-seen k outs))
         (position (fq468-kv-guard-boundary-pin 'position-seen k outs))
         (head (fq468-kv-guard-boundary-pin 'head-seen k outs))
         (word (fq468-kv-guard-boundary-pin 'word-seen k outs)))
    (implies (fq468-kv-guard-boundary-write-clock k envs outs)
             (and (equal (fq468-kv-guard-boundary-pin 'request-valid k outs) 1)
                  (equal (fq468-kv-guard-boundary-write k outs) (fq468-kv-guard-captured-write k outs))
                  (equal (fq468-kv-guard-boundary-pin 'request-address k outs)
                         (fq468-kv-write-shadow-address layer position head word)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-guard-presents-the-owned-record-at-the-typed-ddr-boundary (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-guard-boundary-write-clock fq468-kv-guard-boundary-write fq468-kv-guard-captured-write
                 fq468-kv-guard-boundary-pin fq468-kv-guard-write-capture-pin fq468-outputs
                 fq468-kv-guard-write-boundary-ports-fsm-output-map fq468-kv-guard-write-capture-ports-fsm-output-map
                 fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons fq468-kv-write-shadow-address
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-guard-owned-write-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-guard-owned-write-clock k envs outs)
         (fq468-kv-guard-owned-write-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-kv-guard-owned-window-retains-the-captured-record
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-guard-owned-write-window n k envs outs))
             (equal (fq468-kv-guard-captured-write (+ k (* 2 n)) outs)
                    (fq468-kv-guard-captured-write k outs))))
  :hints (("Goal"
           :induct (fq468-kv-guard-owned-write-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-guard-owned-write-clock fq468-kv-guard-captured-write)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-kv-guard-owned-clock-preserves-record-and-advances-the-ddr-phase))
  :rule-classes nil)

(defthm fq468-g50-kv-guard-boundary-accepts-the-record-from-its-source-handshake
  (let* ((outs (fq468-outputs envs initst))
         (first-owned (+ 2 k))
         (issue (+ first-owned (* 2 n))))
    (implies (and (natp n) (natp k)
                  (fq468-kv-guard-write-captured-clock k envs outs)
                  (fq468-kv-guard-owned-write-window n first-owned envs outs)
                  (fq468-kv-guard-boundary-write-clock issue envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1))
             (and (equal (fq468-kv-guard-boundary-pin 'request-valid issue outs) 1)
                  (equal (fq468-kv-guard-boundary-write issue outs) (fq468-kv-guard-source-write k outs)))))
  :hints (("Goal"
           :use (fq468-g50-kv-guard-capture-saves-the-accepted-physical-port-record
                 (:instance fq468-g50-kv-guard-owned-window-retains-the-captured-record (k (+ 2 k)))
                 (:instance fq468-g50-kv-guard-requests-its-saved-word-and-typed-address
                   (k (+ 2 k (* 2 n)))))
           :in-theory
           (disable fq468-outputs fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                    fq468-kv-guard-boundary-write-clock fq468-kv-guard-boundary-pin fq468-kv-guard-boundary-write
                    fq468-kv-guard-captured-write fq468-kv-guard-source-write)
           :do-not-induct t))
  :rule-classes nil)
