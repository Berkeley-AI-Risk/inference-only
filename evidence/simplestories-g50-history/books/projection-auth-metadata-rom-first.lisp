(in-package "SV")

(include-book "projection-auth-metadata-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-metadata-capture" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; These 64 cells include all three layer-zero Q/K/V group-zero headers.
(defconst *fq468-projection-metadata-rom-first-64*
  (logtail 434688 *fq468-auth-metadata-memory*))
(defconst *fq468-projection-metadata-tree-first-64* (fq468-auth-metadata-tree 6 0))

(defsvtv$ fq468-projection-metadata-rom-first :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("u_machine.u_auth.g_metadata.memory[446975:434688]" memory :hold t))
   :overrides
   (("u_machine.u_auth.metadata_read" read-enable :cond re-c :output read-enable-seen)
    ("u_machine.u_auth.g_metadata.address" address :cond address-c :output address-seen)
    ("u_machine.u_auth.head_word" head :cond head-c :output head-seen)
    ("u_machine.u_auth.model_locked_i" lock :cond lock-c :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-c :output fault-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-c :output head-valid-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-c :output pending-seen)
    ("u_machine.u_auth.response_source" source :cond source-c :output source-seen)
    ("u_machine.u_auth.response_ready_i" ready :cond ready-c :output ready-seen)
    ("u_machine.u_auth.g_metadata.valid_q" valid :cond valid-c :output valid-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_auth.g_metadata.data_q" data)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-metadata-rom-first-data)
 (make-event
  '(def-svtv-refinement fq468-projection-metadata-rom-first fq468-projection-metadata-rom-first-data
    :svtv-spec fq468-projection-metadata-rom-first-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-rom-first-algebra
    :svtv fq468-projection-metadata-rom-first :svtv-spec fq468-projection-metadata-rom-first-spec
    :input-vars () :input-var-bindings ((memory *fq468-projection-metadata-rom-first-64*))
    :spec-override-vars () :override-vars (pending source ready valid)
    :override-var-bindings ((read-enable 1) (address (logapp 6 offset 0))
                            (head (+ 211920 (logapp 6 offset 0)))
                            (lock 1) (fault 0) (head-valid 1))
    :unsigned-byte-hyps t :output-vars (data)
    :lemma-args (:counterexample-analysis-enabledp nil)
    :hyp (and (unsigned-byte-p 6 offset) (< pending 32)
              (or (equal valid 0) (and (< 0 pending) (logbitp 2 source) (equal ready 1))))
    :concl (equal data (fq468-auth-metadata-tree-lookup offset 5 *fq468-projection-metadata-tree-first-64*))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-rom-reads-physical-cells-zero-through-63
    :svtv-spec-thmname fq468-projection-metadata-rom-first-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(local (defun fq468-projection-metadata-tree-matches-cells (limit)
  (if (zp limit)
      t
    (let ((offset (1- limit)))
      (and (equal (fq468-auth-metadata-tree-lookup offset 5 *fq468-projection-metadata-tree-first-64*)
                  (fq468-auth-metadata-cell offset))
           (fq468-projection-metadata-tree-matches-cells offset))))))

(local (defthm fq468-board-metadata-tree-first-64-is-the-packed-rom
  (fq468-projection-metadata-tree-matches-cells 64)
  :hints (("Goal" :in-theory (enable fq468-auth-metadata-cell)))
  :rule-classes nil))

(local (defthm fq468-projection-metadata-tree-selects-the-checked-cell
  (implies (and (natp offset) (< offset limit) (natp limit)
                (fq468-projection-metadata-tree-matches-cells limit))
           (equal (fq468-auth-metadata-tree-lookup offset 5 *fq468-projection-metadata-tree-first-64*)
                  (fq468-auth-metadata-cell offset)))
  :hints (("Goal" :induct (fq468-projection-metadata-tree-matches-cells limit)
           :in-theory (disable fq468-auth-metadata-tree-lookup fq468-auth-metadata-cell)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defund fq468-first-projection-metadata-rom-request-clock (k envs outs)
  (let ((head (fq468-auth-rom-pin 'head-seen k outs))
        (pending (fq468-auth-rom-pin 'pending-seen k outs))
        (source (fq468-auth-rom-pin 'source-seen k outs))
        (ready (fq468-auth-rom-pin 'ready-seen k outs))
        (valid (fq468-auth-rom-pin 'valid-seen k outs)))
    (and (fq468-clock (fq468-projection-metadata-rom-first-fsm-constraints) k envs outs)
         (lhprobe-constraintlist-overridemux-eval (fq468-auth-metadata-edge-fsm-constraints)
                                               (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (lhs-eval-zx '((12288 (:var ("u_machine" "u_auth" "g_metadata" . "memory") . 0) . 434688))
                             (nth k envs))
                *fq468-projection-metadata-rom-first-64*)
         (unsigned-byte-p 18 head) (<= 211920 head) (< head 211984)
         (equal (fq468-auth-rom-pin 'lock-seen k outs) 1)
         (equal (fq468-auth-rom-pin 'fault-seen k outs) 0)
         (equal (fq468-auth-rom-pin 'head-valid-seen k outs) 1)
         (unsigned-byte-p 6 pending) (< pending 32)
         (unsigned-byte-p 3 source)
         (unsigned-byte-p 1 ready) (unsigned-byte-p 1 valid)
         (or (equal valid 0) (and (< 0 pending) (logbitp 2 source) (equal ready 1))))))

(local (defthm fq468-projection-rom-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-projection-router-supplies-the-rom-address
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-first-projection-metadata-rom-request-clock k envs outs)
             (and (equal (fq468-auth-rom-pin 'read-enable-seen k outs) 1)
                  (equal (fq468-auth-rom-pin 'address-seen k outs)
                         (- (fq468-auth-rom-pin 'head-seen k outs) 211920)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-metadata-head-selects-the-physical-rom-address-when-admitted
                    (base-cycle k)))
           :in-theory (e/d (fq468-outputs fq468-first-projection-metadata-rom-request-clock
                            fq468-auth-rom-pin fq468-clock fq468-auth-metadata-rom-fsm-output-map
                            fq468-auth-metadata-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (fgl::def-fgl-thm fq468-projection-head-selects-a-first-band-rom-cell
  :hyp (and (unsigned-byte-p 18 head) (<= 211920 head) (< head 211984))
  :concl (let ((offset (- head 211920)))
           (and (natp offset) (< offset 64) (unsigned-byte-p 6 offset)
                (equal (logapp 6 offset 0) offset)
                (equal (+ 211920 offset) head)))
  :rule-classes nil))

(local (defthm fq468-constrained-projection-metadata-word-selects-the-checked-rom-cell
  (implies (fq468-first-projection-metadata-rom-request-clock k envs outs)
           (let* ((head (fq468-auth-rom-pin 'head-seen k outs))
                  (offset (- head 211920)))
             (and (natp head) (<= 211920 head) (< head 211984)
                  (natp offset) (< offset 64) (unsigned-byte-p 6 offset)
                  (equal (logapp 6 offset 0) offset)
                  (equal (+ 211920 offset) head))))
  :hints (("Goal"
           :use ((:instance fq468-projection-head-selects-a-first-band-rom-cell
                    (head (fq468-auth-rom-pin 'head-seen k outs))))
           :in-theory (enable fq468-first-projection-metadata-rom-request-clock)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-first-projection-metadata-loads-the-checked-cell
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-rom-pin 'head-seen k outs)))
    (implies (fq468-first-projection-metadata-rom-request-clock k envs outs)
             (equal (fq468-auth-rom-pin 'data (+ 2 k) outs)
                    (fq468-auth-metadata-cell (- head 211920)))))
  :hints
  (("Goal"
    :use (fq468-projection-rom-clock-indices
          fq468-projection-router-supplies-the-rom-address
          fq468-board-metadata-tree-first-64-is-the-packed-rom
          (:instance fq468-constrained-projection-metadata-word-selects-the-checked-rom-cell
            (outs (fq468-outputs envs initst)))
          (:instance fq468-projection-metadata-tree-selects-the-checked-cell
            (offset (- (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)) 211920)) (limit 64))
          (:instance fq468-g50-projection-metadata-rom-reads-physical-cells-zero-through-63
            (base-cycle k) (base-cycle+2 (+ 2 k))
            (offset (- (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)) 211920))))
    :in-theory (e/d (fq468-first-projection-metadata-rom-request-clock fq468-auth-rom-pin fq468-outputs fq468-clock
                     fq468-auth-metadata-rom-fsm-output-map)
                    (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                     logapp loghead logbitp floor oddp
                     fq468-auth-metadata-cell fq468-auth-metadata-tree-lookup
                     fq468-projection-metadata-tree-matches-cells
                     lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
    :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-first-projection-metadata-loads-the-pinned-model-word
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-auth-rom-pin 'head-seen k outs)))
    (implies (fq468-first-projection-metadata-rom-request-clock k envs outs)
             (and (equal (fq468-auth-rom-pin 'read-enable-seen k outs) 1)
                  (equal (fq468-auth-rom-pin 'data (+ 2 k) outs)
                         (fq468-auth-metadata-cell (- head 211920)))
                  (equal (fq468-auth-expand-metadata 8 (fq468-auth-rom-pin 'data (+ 2 k) outs))
                         (nth (- head 211920) *fq468-pinned-projection-metadata-words*)))))
  :hints (("Goal"
           :use (fq468-projection-router-supplies-the-rom-address
                 fq468-g50-first-projection-metadata-loads-the-checked-cell
                 (:instance fq468-constrained-projection-metadata-word-selects-the-checked-rom-cell
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-projection-metadata-rom-decodes-the-pinned-model-address
                   (word (fq468-auth-rom-pin 'head-seen k (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp))
           :do-not-induct t))
  :rule-classes nil)
