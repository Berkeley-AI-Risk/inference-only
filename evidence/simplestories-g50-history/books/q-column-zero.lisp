(in-package "SV")

(include-book "q-operand-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; This is the physical projection RAM. Row zero is the high 16 bits of
; the 682-by-16 array. Other rows may carry four-state values.
(defsvtv$ fq468-column-zero-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_write"
     write-enable :cond write-c :output write-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_count_q"
     write-address :cond address-c :output write-address-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_i"
     write-data :cond data-c :output write-data-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_memory_q"
     memory :cond memory-c :output memory-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_memory_q" next-memory)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-column-zero-data)
 (make-event '(def-svtv-refinement fq468-column-zero-edge fq468-column-zero-data
               :svtv-spec fq468-column-zero-spec :inclusive-overridekeys t
               :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-write-column-zero-algebra
     :svtv fq468-column-zero-edge :svtv-spec fq468-column-zero-spec
     :input-vars () :spec-override-vars () :override-vars (write-enable write-address write-data)
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select 10896 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (equal write-enable 1) (equal write-address 0))
     :concl (equal (4vec-part-select 10896 16 next-memory) write-data)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-a-write-to-column-zero-stores-the-actual-input
     :svtv-spec-thmname fq468-write-column-zero-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-retain-column-zero-algebra
     :svtv fq468-column-zero-edge :svtv-spec fq468-column-zero-spec
     :input-vars () :spec-override-vars () :override-vars (write-enable write-address)
     :override-var-bindings ((memory (4vec hi lo))) :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (next-memory)
     :output-parts ((4vec-part-select 10896 16 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
     :hyp (and (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo)
               (or (equal write-enable 0) (not (equal write-address 0)))
               (integerp (4vec-part-select 10896 16 (4vec hi lo))))
     :concl (equal (4vec-part-select 10896 16 next-memory)
                   (4vec-part-select 10896 16 (4vec hi lo)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-an-unselected-write-preserves-column-zero
     :svtv-spec-thmname fq468-retain-column-zero-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-store-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-column-zero-edge-fsm-output-map))) (nth k outs)))

(defund fq468-column-zero (k outs)
  (4vec-part-select 10896 16 (fq468-store-pin 'memory-seen k outs)))

(in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs lhs-eval-zx
                   fq468-column-zero-edge-fsm-constraints fq468-memory-edge-fsm-constraints
                   acl2::ssv-rms-norm acl2::ssv-embedding
                   4vec-part-select 4vec 4vec->upper 4vec->lower unsigned-byte-p
                   nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))

(local (defthm fq468-array-read-observer-agrees
  (equal (fq468-store-pin 'memory-seen k outs) (fq468-read-pin 'memory-seen k outs))
  :hints (("Goal" :in-theory (enable fq468-store-pin fq468-read-pin)))
  :rule-classes nil))

(local (defthm fq468-store-4vec-reconstruct
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defund fq468-column-zero-write (k envs outs)
  (and (fq468-clock (fq468-column-zero-edge-fsm-constraints) k envs outs)
       (equal (fq468-store-pin 'write-seen k outs) 1)
       (equal (fq468-store-pin 'write-address-seen k outs) 0)
       (unsigned-byte-p 16 (fq468-store-pin 'write-data-seen k outs))))

(defund fq468-column-zero-untouched (k envs outs)
  (let ((memory (fq468-store-pin 'memory-seen k outs))
        (write (fq468-store-pin 'write-seen k outs))
        (address (fq468-store-pin 'write-address-seen k outs)))
    (and (fq468-clock (fq468-column-zero-edge-fsm-constraints) k envs outs)
         (unsigned-byte-p 10912 (4vec->upper memory))
         (unsigned-byte-p 10912 (4vec->lower memory))
         (unsigned-byte-p 1 write)
         (unsigned-byte-p 10 address)
         (or (equal write 0) (not (equal address 0))))))

(local (defthm fq468-column-zero-after-write
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-column-zero-write k envs outs)
             (equal (fq468-column-zero (+ 2 k) outs)
                    (fq468-store-pin 'write-data-seen k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-a-write-to-column-zero-stores-the-actual-input
                                   (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (enable fq468-column-zero-write fq468-column-zero
                              fq468-store-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-column-zero-retains-one-edge
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-column-zero-untouched k envs outs)
                  (integerp (fq468-column-zero k outs)))
             (equal (fq468-column-zero (+ 2 k) outs)
                    (fq468-column-zero k outs))))
  :hints (("Goal" :use ((:instance fq468-g50-an-unselected-write-preserves-column-zero
                                   (base-cycle k) (base-cycle+2 (+ 2 k))
                                   (hi (4vec->upper (fq468-store-pin 'memory-seen k (fq468-outputs envs initst))))
                                   (lo (4vec->lower (fq468-store-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory (enable fq468-column-zero-untouched fq468-column-zero
                              fq468-store-pin fq468-clock fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-column-zero-no-overwrite (n k envs outs)
  (if (zp n)
      t
    (and (fq468-column-zero-untouched k envs outs)
         (fq468-column-zero-no-overwrite (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-column-zero-keeps-its-value-until-another-authorized-write
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-column-zero-no-overwrite n k envs outs)
                  (integerp (fq468-column-zero k outs)))
             (equal (fq468-column-zero (fq468-after-clocks n k) outs)
                    (fq468-column-zero k outs))))
  :hints (("Goal" :induct (fq468-column-zero-no-overwrite n k envs (fq468-outputs envs initst))
           :in-theory (enable fq468-column-zero-no-overwrite fq468-after-clocks)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-column-zero-retains-one-edge :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-most-recent-column-zero-store-supplies-the-actual-read-cell
  (let* ((outs (fq468-outputs envs initst))
         (read-phase (fq468-after-clocks n (+ 2 write-phase))))
    (implies (and (fq468-column-zero-write write-phase envs outs)
                  (fq468-column-zero-no-overwrite n (+ 2 write-phase) envs outs))
             (equal (4vec-part-select 10896 16 (fq468-read-pin 'memory-seen read-phase outs))
                    (fq468-store-pin 'write-data-seen write-phase outs))))
  :hints (("Goal" :use ((:instance fq468-column-zero-after-write (k write-phase))
                        (:instance fq468-g50-column-zero-keeps-its-value-until-another-authorized-write
                                   (k (+ 2 write-phase)))
                        (:instance fq468-array-read-observer-agrees
                                   (k (fq468-after-clocks n (+ 2 write-phase)))
                                   (outs (fq468-outputs envs initst))))
           :in-theory (enable fq468-column-zero-write fq468-column-zero)
           :do-not-induct t))
  :rule-classes nil)

; The caller supplies the model relation at the actual write-data pin. The
; read, the stalled latch, and the receiving tile are consequences.
(defthm fq468-g50-last-column-zero-store-of-model-data-supplies-tile-0
  (let* ((outs (fq468-outputs envs initst))
         (read-phase (fq468-after-clocks gap (+ 2 write-phase)))
         (take-phase (fq468-after-clocks stalls (+ 2 read-phase)))
         (memory (fq468-read-pin 'memory-seen read-phase outs))
         (norm (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image))
         (expected (loghead 16 (nth 0 (cdr norm)))))
    (implies
     (and (natp token) (< token 4019)
          (fq468-column-zero-write write-phase envs outs)
          (equal (fq468-store-pin 'write-data-seen write-phase outs) expected)
          (fq468-column-zero-no-overwrite gap (+ 2 write-phase) envs outs)
          (fq468-clock (fq468-memory-edge-fsm-constraints) read-phase envs outs)
          (equal (fq468-read-pin 'read-seen read-phase outs) 1)
          (equal (fq468-read-pin 'address-seen read-phase outs) 0)
          (unsigned-byte-p 10912 (4vec->upper memory))
          (unsigned-byte-p 10912 (4vec->lower memory))
          (fq468-no-activation-read stalls (+ 2 read-phase) envs outs)
          (fq468-clock (fq468-tile-edge-fsm-constraints) take-phase envs outs)
          (equal (fq468-tile-pin 'valid-seen take-phase outs) 1)
          (equal (fq468-tile-pin 'ready-seen take-phase outs) 1))
     (and (equal (fq468-tile-pin 'accept take-phase outs) 1)
          (equal (fq468-tile-pin 'tile-input take-phase outs) expected)
          (equal (fq468-tile-pin 'retained (+ 2 take-phase) outs) expected))))
  :hints
  (("Goal" :use
    ((:instance fq468-g50-most-recent-column-zero-store-supplies-the-actual-read-cell (n gap))
     (:instance fq468-g50-tile-uses-the-model-coordinate-encoding-from-the-most-recent-read
       (column 0) (read-phase (fq468-after-clocks gap (+ 2 write-phase)))))
    :do-not-induct t))
  :rule-classes nil)
