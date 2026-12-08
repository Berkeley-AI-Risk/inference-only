(in-package "SV")
(include-book "source-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s260-scalar-fetch-controls*
  '("token_fetch" "ss_fetch" "den_fetch" "a_fetch" "b_fetch"
    "c_fetch" "e_fetch" "best_fetch" "winner_fetch"))
(defun s260-expanded-fetch-enables (banks controls)
  (if (endp banks) nil
    (append (repeat (cdar banks) (svex-var (car controls)))
            (s260-expanded-fetch-enables (cdr banks) (cdr controls)))))
(defun s260-kv-enable-expression (en address half)
  (svex-call 'bitand
     (list (svex-var en)
           (svex-call '== (list (svex-call 'partsel (list 14 1 (svex-var address)))
                                (svex-quote (4vec-fix half)))))))
(defun s260-plane-pairs (n write read)
  (if (zp n) nil (list* write read (s260-plane-pairs (1- n) write read))))
(defun s260-kv-half-enables (we wa re ra half)
  (s260-plane-pairs 16 (s260-kv-enable-expression we wa half) (s260-kv-enable-expression re ra half)))
(defconst *s260-kv-enables*
  (append (s260-kv-half-enables "kc_we" "kc_wa" "kc_re" "kc_ra" 0)
          (s260-kv-half-enables "kc_we" "kc_wa" "kc_re" "kc_ra" 1)
          (s260-kv-half-enables "vc_we" "vc_wa" "vc_re" "vc_ra" 0)
          (s260-kv-half-enables "vc_we" "vc_wa" "vc_re" "vc_ra" 1)))
(defund s260-gate-locals (group)
  (case group
    (:scalar *s260-scalar-fetch-controls*)
    (:kv '("kc_we" "kc_wa" "kc_re" "kc_ra" "vc_we" "vc_wa" "vc_re" "vc_ra"))
    (otherwise (svexlist-vars *s260-core-control-expressions*))))
(defund s260-gate-paths (group)
  (case group
    (:scalar (s260-all-scalar-fetch-ports *s260-scalar-fetch-banks*))
    (:kv (s260-all-bank-ports '("CEA" "CEB")))
    (otherwise (s260-core-port-paths (append *s260-source-access-controls* *s260-source-leaf-controls*)))))
(defund s260-gate-inputs (group) (s260-core-port-paths (s260-gate-locals group)))
(defund s260-gate-equations (group)
  (case group
    (:scalar (s260-expanded-fetch-enables *s260-scalar-fetch-banks* *s260-scalar-fetch-controls*))
    (:kv *s260-kv-enables*)
    (otherwise *s260-core-control-expressions*)))
(defund s260-gate-group-checked-p (group table)
  (s260-projected-circuit-okp (s260-gate-paths group) (s260-gate-inputs group)
                              (s260-gate-locals group) (s260-gate-equations group) table '(("clk" . 0))))

(defthmd s260-all-gate-cones-checked
  (and (s260-gate-group-checked-p :core (cadr (s260-machine)))
       (s260-gate-group-checked-p :scalar (cadr (s260-machine)))
       (s260-gate-group-checked-p :kv (cadr (s260-machine))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-gate-group-checked-p)
                           (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-core-strobes-and-every-scalar-and-cache-primitive-enable
  (implies (and (member-eq group '(:core :scalar :kv)) (4vec-p (car pins)) (4vec-p (cadr pins)))
    (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
      (equal (s260-port-values (s260-gate-paths group) pre)
             (svexlist-eval (s260-gate-equations group)
                             (pairlis$ (s260-gate-locals group) (s260-port-values (s260-gate-inputs group) pre))))))
  :hints (("Goal" :use (s260-all-gate-cones-checked
                  (:instance s260-clocked-combinational-ports (outputs (s260-gate-paths group))
                     (inputs (s260-gate-inputs group)) (locals (s260-gate-locals group))
                     (exprs (s260-gate-equations group))))
           :in-theory (union-theories '(s260-gate-group-checked-p member-equal (:e atom) (:e car) (:e cdr))
                                     (theory 'minimal-theory))))
  :rule-classes nil)
