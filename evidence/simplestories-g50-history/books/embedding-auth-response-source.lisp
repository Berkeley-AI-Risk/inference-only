(in-package "SV")

(include-book "embedding-auth-queue-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-auth-response-source-cell (pointer fifo)
  (4vec-part-select (* 3 (- 31 pointer)) 3 fifo))

(defsvtv$ fq468-auth-response-source-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_auth.response_fifo" fifo :cond fifo-test :output fifo-seen)
    ("u_machine.u_auth.response_write_q" wr :cond wr-test :output write-seen)
    ("u_machine.u_auth.response_read_q" rd :cond rd-test :output read-seen)
    ("u_machine.u_auth.read_fire" dispatch :cond dispatch-test :output dispatch-seen)
    ("u_machine.u_auth.head_bank" bank :cond bank-test :output bank-seen)
    ("u_machine.u_auth.metadata_read" metadata :cond metadata-test :output metadata-seen))
   :outputs (("u_machine.u_auth.response_source" source)))
  (:label rise
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_auth.read_fire" rise-dispatch :cond rdispatch-test :output rise-dispatch-seen)
    ("u_machine.u_auth.head_bank" rise-bank :cond rbank-test :output rise-bank-seen)
    ("u_machine.u_auth.metadata_read" rise-metadata :cond rmetadata-test :output rise-metadata-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_auth.response_fifo" next-fifo)))))

(defmacro fq468-auth-response-source-write-cell (slot)
  (let* ((offset (* 3 (- 31 slot)))
         (suffix (str::natstr slot))
         (algebra (intern-in-package-of-symbol
                   (concatenate 'string "FQ468-AUTH-RESPONSE-SOURCE-ALGEBRA-" suffix)
                   'fq468))
         (physical (intern-in-package-of-symbol
                    (concatenate 'string "FQ468-G50-AUTH-RESPONSE-SOURCE-CELL-" suffix)
                    'fq468))
         (cell `(4vec-part-select ,offset 3 next-fifo))
         (expected `(if (and (equal dispatch 1) (equal wr ,slot))
                        (logapp 2 bank metadata)
                      (4vec-part-select ,offset 3 (4vec hi lo)))))
    `(progn
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv fq468-auth-response-source-edge :svtv-spec fq468-auth-response-source-spec
          :input-vars () :spec-override-vars () :override-vars (dispatch wr bank metadata)
          :override-var-bindings ((fifo (4vec hi lo)) (rise-dispatch dispatch)
                                  (rise-bank bank) (rise-metadata metadata))
          :lemma-svtv-run-args (:boolvars nil)
          :unsigned-byte-hyps t :output-vars (next-fifo)
          :output-parts (,cell)
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :hyp (and (unsigned-byte-p 96 hi) (unsigned-byte-p 96 lo) (integerp ,expected))
          :concl (equal ,cell ,expected)))
       (make-event
        '(def-svtv-to-fsm-thm ,physical
          :svtv-spec-thmname ,algebra
          :eliminate-override-vars :all :rule-classes nil)))))

(local (defun fq468-auth-response-source-slot-events (count)
  (if (zp count)
      nil
    (cons (list 'fq468-auth-response-source-write-cell (1- count))
          (fq468-auth-response-source-slot-events (1- count))))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-response-source-data)
 (make-event
  '(def-svtv-refinement fq468-auth-response-source-edge fq468-auth-response-source-data
    :svtv-spec fq468-auth-response-source-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-response-head-algebra
    :svtv fq468-auth-response-source-edge :svtv-spec fq468-auth-response-source-spec
    :input-vars () :spec-override-vars () :override-vars (rd)
    :override-var-bindings ((fifo (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (source)
    :hyp (and (unsigned-byte-p 96 hi) (unsigned-byte-p 96 lo)
              (integerp (fq468-auth-response-source-cell rd (4vec hi lo))))
    :concl (equal source (fq468-auth-response-source-cell rd (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-response-source-follows-the-physical-head-tag
    :svtv-spec-thmname fq468-auth-response-head-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event (cons 'progn (fq468-auth-response-source-slot-events 32))))
