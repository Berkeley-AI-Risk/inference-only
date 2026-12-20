(in-package "SV")

(include-book "kv-write-root-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-mux" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *fq468-kv-write-guard-pins*
  (pairlis$ '(write-valid write-ready write-layer write-position write-head write-word write-shadow
              write-data completion-valid completion-ready completion-fault)
            (take 11 (nthcdr 4 *fq468-kv-compiled-guard-ports*))))

(defund fq468-kv-write-guard-pin (name k outs)
  (lhs-eval-zx (cdr (assoc-eq name *fq468-kv-write-guard-pins*)) (nth k outs)))

(defund fq468-kv-write-root-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-write-root-ports-fsm-output-map) k outs))

(defund fq468-kv-write-root-clock (k envs outs)
  (and (natp k) (<= (+ k 1) (len envs))
       (lhprobe-constraintlist-overridemux-eval
        (fq468-kv-write-root-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
       (unsigned-byte-p 1 (fq468-kv-write-root-pin 'terminal-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-write-root-pin 'child-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-write-root-pin 'root-ready-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-write-root-pin 'root-complete-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-write-root-pin 'child-complete-ready-seen k outs))))

(local (defthm fq468-kv-write-root-guard-and-serializer-share-the-wired-contacts
  (and (equal (fq468-kv-write-guard-pin 'write-valid k outs) (fq468-kv-write-root-pin 'root-valid k outs))
       (equal (fq468-kv-write-guard-pin 'write-ready k outs) (fq468-kv-write-root-pin 'root-ready-seen k outs))
       (equal (fq468-kv-write-guard-pin 'completion-valid k outs) (fq468-kv-write-root-pin 'root-complete-seen k outs))
       (equal (fq468-kv-write-guard-pin 'completion-ready k outs) (fq468-kv-write-root-pin 'root-complete-ready k outs))
       (equal (fq468-kv-write-native-pin 'write-valid k outs) (fq468-kv-write-root-pin 'child-valid-seen k outs))
       (equal (fq468-kv-write-guard-pin 'write-data k outs) (fq468-kv-write-native-pin 'write-data k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-guard-pin fq468-kv-write-root-pin fq468-kv-write-native-pin
                            fq468-kv-write-root-ports-fsm-output-map fq468-kv-write-data-ports-fsm-output-map
                            fq468-projection-tile-pin)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-root-routes-the-serializer-into-the-integrity-guard
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-write-root-clock k envs outs)
             (and (equal (fq468-kv-write-guard-pin 'write-data k outs)
                         (fq468-kv-write-native-pin 'write-data k outs))
                  (if (equal (fq468-kv-write-root-pin 'terminal-seen k outs) 0)
                      (and (equal (fq468-kv-write-guard-pin 'write-valid k outs)
                                  (fq468-kv-write-native-pin 'write-valid k outs))
                           (equal (fq468-kv-write-root-pin 'child-ready k outs)
                                  (fq468-kv-write-guard-pin 'write-ready k outs))
                           (equal (fq468-kv-write-root-pin 'child-complete k outs)
                                  (fq468-kv-write-guard-pin 'completion-valid k outs))
                           (equal (fq468-kv-write-guard-pin 'completion-ready k outs)
                                  (fq468-kv-write-root-pin 'child-complete-ready-seen k outs)))
                    (and (equal (fq468-kv-write-guard-pin 'write-valid k outs) 0)
                         (equal (fq468-kv-write-root-pin 'child-ready k outs) 0)
                         (equal (fq468-kv-write-root-pin 'child-complete k outs) 0)
                         (equal (fq468-kv-write-guard-pin 'completion-ready k outs) 1))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-root-gate-forwards-live-handshakes-and-drains-on-fault
                   (base-cycle k))
                 (:instance fq468-kv-write-root-guard-and-serializer-share-the-wired-contacts
                   (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-kv-write-root-clock fq468-kv-write-root-pin
                 fq468-kv-write-root-ports-fsm-output-map fq468-projection-tile-pin fq468-outputs)
                (fq468-kv-write-guard-pin fq468-kv-write-native-pin
                 fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
