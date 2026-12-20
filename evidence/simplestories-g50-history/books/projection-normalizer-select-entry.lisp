(in-package "SV")

(include-book "projection-normalizer-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-normalizer-last-row-to-fit-algebra
     :svtv fq468-projection-normalizer-capture-ports :svtv-spec fq468-projection-normalizer-capture-spec
     :input-vars () :spec-override-vars () :override-vars (cycles rows cursor row)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                             (locked 1) (clear 0) (upstream 0) (fault 0)
                             (phase 1) (start 0) (valid 1) (last-row 1))
     :unsigned-byte-hyps t
     :output-vars (input-ready record-write next-phase next-rows next-scan next-candidate next-nonzero)
     :hyp (and (< cycles 1999999) (member-equal rows '(128 256)) (equal row cursor)
               (equal (+ 1 cursor) rows))
     :concl (and (equal input-ready 1) (equal record-write 1)
                 (equal next-phase 2) (equal next-rows rows) (equal next-scan 0)
                 (equal next-candidate 224) (equal next-nonzero 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-last-qkv-capture-installs-the-selection-registers
     :svtv-spec-thmname fq468-projection-normalizer-last-row-to-fit-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-projection-capture-port-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-normalizer-capture-ports-fsm-output-map) key k outs))

(defund fq468-projection-final-capture-clock (k rows envs outs)
  (let ((cycles (fq468-projection-capture-port-pin 'cycles-seen k outs)))
    (and (fq468-clock (fq468-projection-normalizer-capture-ports-fsm-constraints) k envs outs)
         (member-equal rows '(128 256))
         (equal (fq468-projection-capture-port-pin 'rst-low-seen k outs) 1)
         (equal (fq468-projection-capture-port-pin 'rst-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-projection-capture-port-pin 'rst-after-seen (+ 2 k) outs) 1)
         (equal (fq468-projection-capture-port-pin 'lock-seen k outs) 1)
         (equal (fq468-projection-capture-port-pin 'clear-seen k outs) 0)
         (equal (fq468-projection-capture-port-pin 'upstream-seen k outs) 0)
         (equal (fq468-projection-capture-port-pin 'fault-seen k outs) 0)
         (equal (fq468-projection-capture-port-pin 'phase-seen k outs) 1)
         (equal (fq468-projection-capture-port-pin 'start-seen k outs) 0)
         (equal (fq468-projection-capture-port-pin 'valid-seen k outs) 1)
         (equal (fq468-projection-capture-port-pin 'last-seen k outs) 1)
         (equal (fq468-projection-capture-port-pin 'rows-seen k outs) rows)
         (equal (fq468-projection-capture-port-pin 'row-seen k outs) (1- rows))
         (equal (fq468-projection-capture-port-pin 'cursor-seen k outs) (1- rows))
         (unsigned-byte-p 32 cycles) (< cycles 1999999))))

(defthm fq468-g50-projection-final-capture-establishes-the-select-sweep-seed
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-final-capture-clock k rows envs outs)
             (and (equal (fq468-projection-fit-sweep-state (+ 2 k) outs)
                         (list 2 rows 0 -32 0))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen (+ 2 k) outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-last-qkv-capture-installs-the-selection-registers
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-final-capture-clock
                            fq468-projection-capture-port-pin fq468-frame-buffer-pin
                            fq468-projection-fit-sweep-state fq468-projection-fit-pin
                            fq468-projection-normalizer-capture-ports-fsm-output-map
                            fq468-projection-normalizer-fit-pipeline-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p logext
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
