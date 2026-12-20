(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-fifo-gray (pointer)
  (logxor pointer (logtail 1 pointer)))

(defund fq468-kv-ddr-request-slot (pointer memory)
  (4vec-part-select (* 318 (- 3 (loghead 2 pointer))) 318 memory))

(defund fq468-kv-ddr-request-push-to-slot (core-edge valid ready pointer watch)
  (and (equal core-edge 1) (equal valid 1) (equal ready 1)
       (equal (loghead 2 pointer) watch)))

(defmacro fq468-define-kv-ddr-request-fifo-source-ports ()
  (let ((p "u_machine.u_boundary.request_fifo_i."))
    `(defsvtv$ fq468-kv-ddr-request-fifo-source-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "s_reset_n_i") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "write_binary_q") pointer :cond pointer-c :output pointer-seen)
          (,(concatenate 'string p "write_gray_q") gray :cond gray-c :output gray-seen)
          (,(concatenate 'string p "s_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "s_ready_o") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "s_data_i") packet :cond packet-c :output packet-seen)
          (,(concatenate 'string p "memory_q") memory :cond memory-c :output memory-seen))
         :outputs
         (("u_machine.u_boundary.request_take" request-take)
          (,(concatenate 'string p "source_push") push)))
        (:label middle :inputs (("core_clk_i" core-edge))
         :overrides
         ((,(concatenate 'string p "s_reset_n_i") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "s_valid_i") valid-rise :cond valid-r-c :output valid-rise-seen)
          (,(concatenate 'string p "s_ready_o") ready-rise :cond ready-r-c :output ready-rise-seen)
          (,(concatenate 'string p "s_data_i") packet-rise :cond packet-r-c :output packet-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "s_reset_n_i") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "memory_q") next-memory)
          (,(concatenate 'string p "write_binary_q") next-pointer)
          (,(concatenate 'string p "write_gray_q") next-gray)))))))

(fq468-define-kv-ddr-request-fifo-source-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-request-fifo-source-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-request-fifo-source-ports fq468-kv-ddr-request-fifo-source-data
     :svtv-spec fq468-kv-ddr-request-fifo-source-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-request-fifo-source-algebra
     :svtv fq468-kv-ddr-request-fifo-source-ports :svtv-spec fq468-kv-ddr-request-fifo-source-spec
     :input-vars (core-edge) :spec-override-vars ()
     :override-vars (pointer gray valid ready packet)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (valid-rise valid) (ready-rise ready) (packet-rise packet)
                             (memory (4vec hi lo)))
     :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (request-take push next-memory next-pointer next-gray)
     :output-parts ((4vec-part-select (* 318 (- 3 watch)) 318 next-memory))
     :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=
              fq468-kv-ddr-request-slot fq468-kv-ddr-fifo-gray fq468-kv-ddr-request-push-to-slot)
     :hyp (and (unsigned-byte-p 2 watch)
               (unsigned-byte-p 1272 hi) (unsigned-byte-p 1272 lo)
               (or (fq468-kv-ddr-request-push-to-slot core-edge valid ready pointer watch)
                   (integerp (fq468-kv-ddr-request-slot watch (4vec hi lo)))))
     :concl
     (let* ((fire (and (equal valid 1) (equal ready 1)))
            (advance (and (equal core-edge 1) fire))
            (new (loghead 3 (+ 1 pointer))))
       (and (equal request-take (if fire 1 0))
            (equal push request-take)
            (equal next-pointer (if advance new pointer))
            (equal next-gray (if advance (fq468-kv-ddr-fifo-gray new) gray))
            (equal (4vec-part-select (* 318 (- 3 watch)) 318 next-memory)
                   (if (fq468-kv-ddr-request-push-to-slot core-edge valid ready pointer watch)
                       packet
                     (fq468-kv-ddr-request-slot watch (4vec hi lo))))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-request-fifo-source-step-preserves-or-installs-the-watched-slot
     :svtv-spec-thmname fq468-kv-ddr-request-fifo-source-algebra
     :eliminate-override-vars :all :rule-classes nil)))
