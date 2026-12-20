(in-package "SV")

(include-book "embedding-auth-metadata-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; All covered addresses are at least 1792. Their 536 cells occupy the low
; 102,912 bits of the packed physical ROM. Bits above this input slice are free.
(defconst *fq468-auth-metadata-rom-suffix*
  (loghead 102912 *fq468-auth-metadata-memory*))

(defsvtv$ fq468-auth-metadata-rom :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("u_machine.u_auth.g_metadata.memory[102911:0]" memory :hold t))
   :overrides
   (("u_machine.u_auth.metadata_read" read-enable :cond re-test :output read-enable-seen)
    ("u_machine.u_auth.g_metadata.address" address :cond address-test :output address-seen)
    ("u_machine.u_auth.head_word" head :cond head-test :output head-seen)
    ("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-test :output head-valid-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_auth.response_source" source :cond source-test :output source-seen)
    ("u_machine.u_auth.response_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_auth.g_metadata.valid_q" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.g_metadata.data_q" old-data :cond old-data-test :output old-data-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_auth.g_metadata.data_q" data)))))

; Precompute the reference words. A symbolic offset chooses a branch at
; each bit, so FGL need not shift the entire fixed packed ROM symbolically.
(defun fq468-auth-metadata-tree (bits first-address)
  (if (zp bits)
      (if (< first-address 2328) (fq468-auth-metadata-cell first-address) 0)
    (let ((half (expt 2 (1- bits))))
      (cons (fq468-auth-metadata-tree (1- bits) first-address)
            (fq468-auth-metadata-tree (1- bits) (+ first-address half))))))

(defun fq468-auth-metadata-tree-lookup (offset bit-index tree)
  (declare (xargs :measure (acl2-count tree)))
  (if (atom tree)
      tree
    (fq468-auth-metadata-tree-lookup
     offset (1- bit-index) (if (logbitp bit-index offset) (cdr tree) (car tree)))))

(defconst *fq468-metadata-tree-7* (fq468-auth-metadata-tree 8 1792))
(defconst *fq468-metadata-tree-8* (fq468-auth-metadata-tree 8 2048))
(defconst *fq468-metadata-tree-9* (fq468-auth-metadata-tree 8 2304))

(defmacro fq468-metadata-rom-chunk (algebra physical high limit tree)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
        :svtv fq468-auth-metadata-rom :svtv-spec fq468-auth-metadata-rom-spec
        :input-vars () :input-var-bindings ((memory *fq468-auth-metadata-rom-suffix*))
        :spec-override-vars () :override-vars (pending source ready valid)
        :override-var-bindings ((read-enable 1)
                                (address (logapp 8 offset ,high))
                                (head (+ 211920 (logapp 8 offset ,high)))
                                (lock 1) (fault 0) (head-valid 1))
        :unsigned-byte-hyps t :output-vars (data)
        :lemma-args (:counterexample-analysis-enabledp nil)
        :hyp (and (unsigned-byte-p 8 offset) (< offset ,limit)
                  (< pending 32)
                  (or (equal valid 0)
                      (and (< 0 pending) (logbitp 2 source) (equal ready 1))))
        :concl (equal data (fq468-auth-metadata-tree-lookup offset 7 ,tree))))
     (make-event
      '(def-svtv-to-fsm-thm ,physical
        :svtv-spec-thmname ,algebra
        :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-metadata-rom-data)
 (make-event
  '(def-svtv-refinement fq468-auth-metadata-rom fq468-auth-metadata-rom-data
    :svtv-spec fq468-auth-metadata-rom-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 ; Each proof fixes the high address bits. Together these ranges cover
 ; physical ROM addresses 1824 through 2327 used by the tied embedding.
 (fq468-metadata-rom-chunk fq468-auth-metadata-rom-chunk-7
                            fq468-g50-metadata-rom-addresses-1792-through-2047 7 256 *fq468-metadata-tree-7*)
 (fq468-metadata-rom-chunk fq468-auth-metadata-rom-chunk-8
                            fq468-g50-metadata-rom-addresses-2048-through-2303 8 256 *fq468-metadata-tree-8*)
 (fq468-metadata-rom-chunk fq468-auth-metadata-rom-chunk-9
                            fq468-g50-metadata-rom-addresses-2304-through-2327 9 24 *fq468-metadata-tree-9*)

 (make-event
  '(def-svtv-generalized-thm fq468-auth-metadata-rom-hold-algebra
    :svtv fq468-auth-metadata-rom :svtv-spec fq468-auth-metadata-rom-spec
    :input-vars () :spec-override-vars () :override-vars (old-data)
    :override-var-bindings ((read-enable 0) (head-valid 0))
    :unsigned-byte-hyps t :output-vars (data)
    :concl (equal data old-data)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-rom-register-holds-when-no-head-is-valid
    :svtv-spec-thmname fq468-auth-metadata-rom-hold-algebra
    :eliminate-override-vars :all :rule-classes nil)))
