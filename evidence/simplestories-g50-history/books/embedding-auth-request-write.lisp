(in-package "SV")

(include-book "embedding-auth-request-head"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-request-write :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.request_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_auth.request_write_q" pointer :cond pointer-test :output pointer-seen)
    ("u_machine.u_auth.request_word_i" address :cond address-test :output address-seen)
    ("u_machine.u_auth.request_valid_i" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.request_fifo" fifo :cond fifo-test :output fifo-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_auth.request_fifo" next-fifo)))))

; A fixed observed slice lets the bridge demand definedness only from the
; written or retained cell. The other resetless cells may still contain X.
(defmacro fq468-auth-request-write-cell (slot)
  (let* ((offset (* 18 (- 63 slot)))
         (suffix (str::natstr slot))
         (algebra (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-AUTH-REQUEST-CELL-ALGEBRA-" suffix)
                   'fq468))
         (physical (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-G50-AUTH-REQUEST-FIFO-CELL-" suffix)
                    'fq468))
         (cell `(4vec-part-select ,offset 18 next-fifo))
         (expected `(if (and (equal lock 1) (equal fault 0) (< count 64)
                             (equal valid 1) (equal pointer ,slot))
                        (loghead 18 address)
                      (4vec-part-select ,offset 18 (4vec hi lo)))))
    `(progn
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv fq468-auth-request-write :svtv-spec fq468-auth-request-write-spec
          :input-vars () :spec-override-vars ()
          :override-vars (lock fault count pointer address valid)
          :override-var-bindings ((fifo (4vec hi lo)))
          :lemma-svtv-run-args (:boolvars nil)
          :unsigned-byte-hyps t :output-vars (next-fifo)
          :output-parts (,cell)
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :hyp (and (unsigned-byte-p 1152 hi) (unsigned-byte-p 1152 lo) (integerp ,expected))
          :concl (equal ,cell ,expected)))
       (make-event
        '(def-svtv-to-fsm-thm ,physical
          :svtv-spec-thmname ,algebra
          :eliminate-override-vars :all :rule-classes nil)))))

(local (defun fq468-auth-request-slot-events (count)
  (if (zp count)
      nil
    (cons (list 'fq468-auth-request-write-cell (1- count))
          (fq468-auth-request-slot-events (1- count))))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-request-write-data)
 (make-event
  '(def-svtv-refinement fq468-auth-request-write fq468-auth-request-write-data
    :svtv-spec fq468-auth-request-write-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event (cons 'progn (fq468-auth-request-slot-events 64))))
