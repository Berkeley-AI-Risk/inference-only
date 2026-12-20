(in-package "SV")

(include-book "terminal-final-rms-input-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-gamma-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-final-rms-gamma-port ()
  (let ((p "u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_norm_rom."))
    `(defsvtv$ fq468-terminal-final-rms-gamma-port :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) (,(concatenate 'string p "norm_rom") memory :hold t))
         :overrides
         ((,(concatenate 'string p "read_i") read :cond read-c :output read-seen)
          (,(concatenate 'string p "fixed_address_i") address :cond addr-c :output addr-seen)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string p "coefficient_o") coefficient)
                   (,(concatenate 'string p "multiplier_o") multiplier)
                   (,(concatenate 'string p "tensor_exponent_o") exponent)))))))

(fq468-define-terminal-final-rms-gamma-port)

; Selector 12 occupies the final 256 physical words in the packed ROM.
(defun fq468-final-rms-gamma-tree (bits first-row)
  (if (zp bits)
      (loghead 34 (logtail (* 34 (- 255 first-row)) *fq468-rms-gamma-memory*))
    (cons (fq468-final-rms-gamma-tree (1- bits) first-row)
          (fq468-final-rms-gamma-tree (1- bits) (+ first-row (expt 2 (1- bits)))))))

(defconst *fq468-final-rms-gamma-tree* (fq468-final-rms-gamma-tree 8 0))

(defun fq468-final-rms-gamma-lookup (row bit tree)
  (declare (xargs :measure (acl2-count tree)))
  (if (atom tree)
      tree
    (if (logbitp bit row)
        (fq468-final-rms-gamma-lookup row (1- bit) (cdr tree))
      (fq468-final-rms-gamma-lookup row (1- bit) (car tree)))))

(defund fq468-final-rms-pinned-gamma-word (row)
  (fq468-final-rms-gamma-lookup row 7 *fq468-final-rms-gamma-tree*))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-final-rms-gamma-port-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-final-rms-gamma-port fq468-terminal-final-rms-gamma-port-data
     :svtv-spec fq468-terminal-final-rms-gamma-port-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-pinned-gamma-read-algebra
     :svtv fq468-terminal-final-rms-gamma-port :svtv-spec fq468-terminal-final-rms-gamma-port-spec
     :input-vars () :input-var-bindings ((memory *fq468-rms-gamma-memory*))
     :spec-override-vars () :override-vars (address) :override-var-bindings ((read 1))
     :unsigned-byte-hyps t :output-vars (coefficient multiplier exponent)
     :enable (fq468-final-rms-pinned-gamma-word)
     :hyp (and (<= 3072 address) (< address 3328))
     :concl (let ((word (fq468-final-rms-pinned-gamma-word (loghead 8 address))))
              (and (equal coefficient (loghead 10 word))
                   (equal multiplier (loghead 16 (logtail 10 word)))
                   (equal exponent (logtail 26 word))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-gamma-registers-capture-the-pinned-rom-word
     :svtv-spec-thmname fq468-final-rms-pinned-gamma-read-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(fgl::def-fgl-thm fq468-pinned-final-rms-gamma-matches-the-released-model-and-fits-the-lane
  (implies (unsigned-byte-p 8 row)
           (let ((word (fq468-final-rms-pinned-gamma-word row))
                 (meta *fq468-model-final-rms-metadata*))
             (and (equal (loghead 10 word)
                         (acl2::ssv-bits *fq468-model-final-rms-gamma* (* 10 row) 10))
                  (not (equal (loghead 10 word) 512))
                  (equal (loghead 16 (logtail 10 word)) (acl2::ssv-meta-multiplier meta 0))
                  (equal (loghead 16 (logtail 10 word)) 23930)
                  (equal (logtail 26 word) (acl2::ssv-bits meta 0 8))
                  (equal (logtail 26 word) 249))))
  :rule-classes nil)
