(in-package "SV")
(include-book "source-pre-head-engine-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-iterative-core-inputs* '("rst_n" "cancel" "issue" "store" "op" "arg0" "arg1"))
(defconst *s03-iterative-core-input-paths* (s260-child-paths '("core") *s03-iterative-core-inputs*))

(defund s03-iterative-request-port-paths (engine)
  (s260-child-paths (s260-arithmetic-prefix engine)
    (if (eq engine :root)
        '("rst_n" "cancel_i" "request_valid_i" "request_value_i" "response_ready_i")
      '("rst_n" "cancel_i" "request_valid_i" "request_numerator_i" "request_denominator_i" "response_ready_i"))))

(defund s03-iterative-opcode (engine)
  (if (eq engine :root) 11 9))

(defund s03-iterative-request-expressions (engine)
  (let* ((match (svex-call '== (list (svex-call 'concat '(4 "op" 0)) (s03-iterative-opcode engine))))
         (req (svex-call 'bitand (list (svex-call 'concat '(1 "issue" 0)) match)))
         (consume (svex-call 'bitand (list (svex-call 'concat '(1 "store" 0)) match))))
    (append (list '(concat 1 "rst_n" 0) '(concat 1 "cancel" 0) req)
            (if (eq engine :root)
                (list '(concat 45 "arg0" 0) consume)
              (list '(concat 64 "arg0" 0) '(concat 64 "arg1" 0) consume)))))

(local (defthmd s03-the-iterative-request-cuts-reach-the-exact-engine-input-pins
  (implies (member-eq engine '(:root :divider))
    (and (s03-known-measured-paths-p *s03-iterative-core-input-paths* *s03-work-probe-equations*)
         (s03-known-measured-paths-p (s03-iterative-request-port-paths engine) *s03-iterative-probe-equations*)
         (s03-core-probe-miters-pass-p
           (s03-iterative-low-equations (s03-iterative-request-port-paths engine))
           (s03-pre-probe-cut-expressions *s03-iterative-core-inputs* *s03-iterative-core-input-paths*
                                          (s03-iterative-request-expressions engine)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e equal) (:e s03-known-measured-paths-p)
                                        (:e s03-iterative-low-equations) (:e s03-iterative-request-port-paths)
                                        (:e s03-iterative-request-expressions) (:e s03-pre-probe-cut-expressions)
                                        (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-iterative-core-cut-evaluates-in-the-measured-parent-ports
  (equal (svexlist-eval
           (s03-pre-probe-cut-expressions *s03-iterative-core-inputs* *s03-iterative-core-input-paths* exprs) env)
         (svexlist-eval exprs
           (pairlis$ *s03-iterative-core-inputs*
                     (s03-measured-paths *s03-iterative-core-input-paths* (mv-nth 1 (s03-work-edge env))))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-iterative-core-input-paths*))
                 (:instance svex-alist-eval-of-pairlis$ (keys *s03-iterative-core-inputs*)
                            (vals (s03-work-low-equations *s03-iterative-core-input-paths*))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions (:e s03-known-measured-paths-p)
                                        (:e s03-work-low-equations) (:e len) (:e svarlist-p) return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-iterative-requests-consumption-and-operands-come-from-the-measured-core
  (implies (member-eq engine '(:root :divider))
    (equal (s03-iterative-pre (s03-iterative-request-port-paths engine) env)
           (svexlist-eval (s03-iterative-request-expressions engine)
             (pairlis$ *s03-iterative-core-inputs*
               (s03-measured-paths *s03-iterative-core-input-paths* (mv-nth 1 (s03-work-edge env)))))))
  :hints (("Goal"
           :use (s03-the-iterative-request-cuts-reach-the-exact-engine-input-pins
                 (:instance s03-the-iterative-core-cut-evaluates-in-the-measured-parent-ports
                            (exprs (s03-iterative-request-expressions engine)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-iterative-low-equations (s03-iterative-request-port-paths engine)))
                            (ys (s03-pre-probe-cut-expressions *s03-iterative-core-inputs*
                                  *s03-iterative-core-input-paths* (s03-iterative-request-expressions engine)))))
           :in-theory (union-theories '(s03-iterative-pre) (theory 'minimal-theory))))
  :rule-classes nil)
