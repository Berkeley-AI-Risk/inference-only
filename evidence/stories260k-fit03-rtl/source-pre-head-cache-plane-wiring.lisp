(in-package "SV")
(include-book "source-pre-head-cache-plane-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svtv/fsm" :dir :system))

(defconst *s03-cache-plane-bus-keys*
  '("write_enable" "read_enable" "write_addr" "read_addr" "result" "registered"))

(defund s03-cache-plane-is-key-p (prefix)
  (equal (cadr prefix) "kc_mem_bank"))

(defund s03-cache-plane-bus-input-equations (prefix)
  (let ((paths (if (s03-cache-plane-is-key-p prefix)
                   '(("core" . "kc_we") ("core" . "kc_re") ("core" . "kc_wa") ("core" . "kc_ra"))
                 '(("core" . "vc_we") ("core" . "vc_re") ("core" . "vc_wa") ("core" . "vc_ra")))))
    (append (s03-work-low-equations (append paths '(("core" . "result"))))
            (s03-cache-plane-clock-equations nil (s260-child-paths prefix '("bp_reg_sync"))))))

(defund s03-cache-plane-bus-output-equations (prefix)
  (s03-cache-plane-clock-equations nil (s260-child-paths prefix '("CEA" "CEB" "ADA" "ADB" "DI" "DO"))))

(defund s03-cache-plane-bus-recipe (prefix)
  (let ((half (nfix (nth 2 prefix))) (bit (nfix (nth 4 prefix))))
    (list (svex-call 'bitand (list '(concat 1 "write_enable" 0)
                                  (svex-call '== (list '(partsel 14 1 "write_addr") half))))
          (svex-call 'bitand (list '(concat 1 "read_enable" 0)
                                  (svex-call '== (list '(partsel 14 1 "read_addr") half))))
          '(concat 14 "write_addr" 0)
          '(concat 14 "read_addr" 0)
          (svex-call 'partsel (list bit 1 "result"))
          '(concat 32 "registered" 0))))

(defund s03-cache-plane-bus-recipe-expressions (prefix)
  (let ((substitutions (pairlis$ *s03-cache-plane-bus-keys*
                                 (s03-cache-plane-bus-input-equations prefix))))
    (with-fast-alist substitutions
      (svexlist-rewrite-top (svexlist-subst (s03-cache-plane-bus-recipe prefix) substitutions)))))

(defund s03-cache-plane-bus-wiring-is-checked-p (prefix)
  (let ((modes (s03-cache-plane-operating-modes prefix)))
    (and (equal (len (s03-cache-plane-bus-input-equations prefix)) (len *s03-cache-plane-bus-keys*))
         (s03-composed-core-term-lists-match-p
          (s260-specialize-expressions (s03-cache-plane-bus-output-equations prefix) modes)
          (s260-specialize-expressions (s03-cache-plane-bus-recipe-expressions prefix) modes)))))

(local (defun s03-all-cache-plane-bus-wiring-is-checked-p (prefixes)
  (if (endp prefixes) t
    (and (s03-cache-plane-bus-wiring-is-checked-p (car prefixes))
         (s03-all-cache-plane-bus-wiring-is-checked-p (cdr prefixes))))))

(local (defthmd s03-all-released-cache-plane-ports-are-wired-as-checked
  (s03-all-cache-plane-bus-wiring-is-checked-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-cache-plane-bus-wiring-is-checked-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-cache-plane-from-the-checked-inventory-has-the-checked-bus-wiring
  (implies (and (member-equal prefix prefixes) (s03-all-cache-plane-bus-wiring-is-checked-p prefixes))
    (s03-cache-plane-bus-wiring-is-checked-p prefix))
  :hints (("Goal"
           :induct (s03-all-cache-plane-bus-wiring-is-checked-p prefixes)
           :in-theory (union-theories '(s03-all-cache-plane-bus-wiring-is-checked-p member-equal endp)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-cache-plane-port-wiring-selects-the-address-half-and-result-bit
  (implies (and (member-equal prefix (s260-cache-planes))
                (s260-binding-agrees-p (s03-cache-plane-operating-modes prefix) env))
    (equal (svexlist-eval (s03-cache-plane-bus-output-equations prefix) env)
           (svexlist-eval (s03-cache-plane-bus-recipe prefix)
             (pairlis$ *s03-cache-plane-bus-keys*
                       (svexlist-eval (s03-cache-plane-bus-input-equations prefix) env)))))
  :hints (("Goal"
           :use (s03-all-released-cache-plane-ports-are-wired-as-checked
                 (:instance s03-a-cache-plane-from-the-checked-inventory-has-the-checked-bus-wiring
                            (prefixes (s260-cache-planes)))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s260-specialize-expressions (s03-cache-plane-bus-output-equations prefix)
                                                             (s03-cache-plane-operating-modes prefix)))
                            (bs (s260-specialize-expressions (s03-cache-plane-bus-recipe-expressions prefix)
                                                             (s03-cache-plane-operating-modes prefix))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-cache-plane-bus-output-equations prefix))
                            (bindings (s03-cache-plane-operating-modes prefix)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-cache-plane-bus-recipe-expressions prefix))
                            (bindings (s03-cache-plane-operating-modes prefix)))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-cache-plane-bus-keys*) (vals (s03-cache-plane-bus-input-equations prefix))))
           :in-theory (union-theories '(s03-cache-plane-bus-wiring-is-checked-p s03-cache-plane-bus-recipe-expressions
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst return-last
                                        (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
