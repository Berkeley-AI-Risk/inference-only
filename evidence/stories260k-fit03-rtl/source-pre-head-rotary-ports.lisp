(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s03-rotary-decode-inputs* '("pc" "age" "live" "ii" "pos" "rotary_data"))
(defconst *s03-rotary-decode-input-paths* (s260-child-paths '("core") *s03-rotary-decode-inputs*))
(defconst *s03-rotary-control-input-paths* (take 5 *s03-rotary-decode-input-paths*))
(defconst *s03-rotary-port-paths*
  '(("core" "rotary_rom" . "CE") ("core" "rotary_rom" . "AD") ("core" . "cos_q") ("core" . "sin_q")))

(defund s03-rotary-case-match (sites)
  (if (endp sites) 0
    (svex-call 'bitor
               (list (svex-call '=== (list "pc" (car sites))) (s03-rotary-case-match (cdr sites))))))

(defconst *s03-rotary-port-expressions*
  (let* ((sine (s03-rotary-case-match '(23 24 31 32)))
         (cosine (s03-rotary-case-match '(22 25 30 33)))
         (select (svex-call 'bitor (list sine cosine)))
         (fetch (svex-call 'bitand (list '(concat 1 "live" 0) (svex-call '== (list "age" 0)))))
         (enable (svex-call '? (list select fetch 0)))
         (plane (svex-call 'concat (list 1 sine 0)))
         (plane-and-position (svex-call 'concat (list 7 "pos" plane)))
         (word-address (svex-call 'concat (list 2 "ii" plane-and-position)))
         (address (svex-call 'concat (list 4 0 word-address))))
    (list enable address '(concat 16 "rotary_data" 0) '(concat 16 "rotary_data" 0))))

(defconst *s03-rotary-observer-equations* (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*))
(defconst *s03-rotary-port-low-equations*
  (s03-compose-sampler-fields (s03-output-keys *s03-rotary-port-paths*) *s03-rotary-observer-equations* *s03-low-clock*))

(local (defconst *s03-rotary-port-cut-equations*
  (s03-pre-probe-cut-expressions *s03-rotary-decode-inputs* *s03-rotary-decode-input-paths*
                                 *s03-rotary-port-expressions*)))

(local (defun s03-rotary-controls-defined-expression (xs)
  (if (endp xs) -1
    (let* ((reflexive (svex-call '== (list (car xs) (car xs))))
           (defined (svex-call '=== (list reflexive -1))))
      (svex-call 'bitand (list defined (s03-rotary-controls-defined-expression (cdr xs))))))))

(local (defconst *s03-rotary-control-guard*
  (s03-rotary-controls-defined-expression (s03-work-low-equations *s03-rotary-control-input-paths*))))

(local (defund s03-rotary-guarded-equation (expr)
  (svex-call '? (list *s03-rotary-control-guard* expr 0))))

(local (make-event
  (s260-lrat-equality-event '*s03-rotary-enable-proof*
    (s03-rotary-guarded-equation (car *s03-rotary-port-low-equations*))
    (s03-rotary-guarded-equation (car *s03-rotary-port-cut-equations*)))))
(local (make-event
  (s260-lrat-equality-event '*s03-rotary-address-proof*
    (s03-rotary-guarded-equation (cadr *s03-rotary-port-low-equations*))
    (s03-rotary-guarded-equation (cadr *s03-rotary-port-cut-equations*)))))

(local (defthmd s03-the-compiled-rotary-ports-pass-the-four-state-miter
  (and (s03-known-measured-paths-p *s03-rotary-port-paths* *s03-rotary-observer-equations*)
       (s03-known-measured-paths-p *s03-rotary-decode-input-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-rotary-control-input-paths* *s03-work-probe-equations*)
       (s260-checked-equality-p (s03-rotary-guarded-equation (car *s03-rotary-port-low-equations*))
                                (s03-rotary-guarded-equation (car *s03-rotary-port-cut-equations*))
                                *s03-rotary-enable-proof*)
       (s260-checked-equality-p (s03-rotary-guarded-equation (cadr *s03-rotary-port-low-equations*))
                                (s03-rotary-guarded-equation (cadr *s03-rotary-port-cut-equations*))
                                *s03-rotary-address-proof*)
       (s03-core-probe-miters-pass-p (cddr *s03-rotary-port-low-equations*) (cddr *s03-rotary-port-cut-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-core-probe-miters-pass-p)
                                        (:e s260-checked-equality-p) (:e s03-rotary-guarded-equation))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-defined-rotary-words-satisfy-the-symbolic-control-guard
  (implies (integer-listp (svexlist-eval xs env))
    (equal (svex-eval (s03-rotary-controls-defined-expression xs) env) -1))
  :hints (("Goal"
           :induct (s03-rotary-controls-defined-expression xs)
           :in-theory (e/d (s03-rotary-controls-defined-expression integer-listp
                            svexlist-eval svex-eval-of-svex-call svex-eval-of-quoted svex-apply
                            4vec-== 3vec-== 4vec-=== bool->vec 4vec-bitand 3vec-bitand
                            3vec-reduction-and 3vec-bitnot 3vec-bitxor bitops::logxor-of-self
                            4vec->upper 4vec->lower 4vec 4vec-fix 3vec-fix 2vec-p 2vec->val)
                           (svex-eval))))))

(local (defthmd s03-an-asserted-rotary-guard-denotes-the-then-expression
  (implies (equal (svex-eval guard env) -1)
    (equal (svex-eval (svex-call '? (list guard expr 0)) env) (svex-eval expr env)))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svex-apply 4veclist-nth-safe 4veclist-fix nth
                            4vec-? 3vec-?)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-a-checked-rotary-equation-pair-agrees-on-defined-controls
  (implies (and (equal (svex-eval *s03-rotary-control-guard* env) -1)
                (s260-checked-equality-p (s03-rotary-guarded-equation a) (s03-rotary-guarded-equation b) proof))
    (equal (svex-eval a env) (svex-eval b env)))
  :hints (("Goal"
           :use ((:instance s260-lrat-svex-equality
                            (a (s03-rotary-guarded-equation a)) (b (s03-rotary-guarded-equation b)))
                 (:instance s03-an-asserted-rotary-guard-denotes-the-then-expression
                            (guard *s03-rotary-control-guard*) (expr a))
                 (:instance s03-an-asserted-rotary-guard-denotes-the-then-expression
                            (guard *s03-rotary-control-guard*) (expr b)))
           :in-theory (union-theories '(s03-rotary-guarded-equation) (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-rotary-port-cut-denotes-the-exact-compiled-equations
  (implies (integer-listp (svexlist-eval (s03-work-low-equations *s03-rotary-control-input-paths*) env))
    (equal (svexlist-eval *s03-rotary-port-low-equations* env)
           (svexlist-eval *s03-rotary-port-cut-equations* env)))
  :hints (("Goal"
           :use (s03-the-compiled-rotary-ports-pass-the-four-state-miter
                 (:instance s03-defined-rotary-words-satisfy-the-symbolic-control-guard
                            (xs (s03-work-low-equations *s03-rotary-control-input-paths*)))
                 (:instance s03-a-checked-rotary-equation-pair-agrees-on-defined-controls (a (car *s03-rotary-port-low-equations*))
                            (b (car *s03-rotary-port-cut-equations*)) (proof *s03-rotary-enable-proof*))
                 (:instance s03-a-checked-rotary-equation-pair-agrees-on-defined-controls (a (cadr *s03-rotary-port-low-equations*))
                            (b (cadr *s03-rotary-port-cut-equations*)) (proof *s03-rotary-address-proof*))
                 (:instance s03-core-probe-miters-denote (xs (cddr *s03-rotary-port-low-equations*))
                            (ys (cddr *s03-rotary-port-cut-equations*))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons
                                        (:e s03-work-low-equations) (:e s03-rotary-controls-defined-expression))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-composed-rotary-observer-equations-evaluate-with-the-clock-bindings
  (equal (svexlist-eval (s03-compose-sampler-fields keys equations bindings) env)
         (svexlist-eval (s03-lookup-equations keys equations)
                        (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-rotary-low-clock-binding-evaluates-to-the-physical-low-clock
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(defthmd s03-the-low-rotary-equations-observe-the-actual-source-ports
  (equal (svexlist-eval *s03-rotary-port-low-equations* env)
         (s03-measured-paths *s03-rotary-port-paths*
                            (svex-alist-eval *s03-rotary-observer-equations* (acons "clk" 0 env))))
  :hints (("Goal"
           :use (s03-the-compiled-rotary-ports-pass-the-four-state-miter
                 s03-the-rotary-low-clock-binding-evaluates-to-the-physical-low-clock
                 (:instance s03-the-composed-rotary-observer-equations-evaluate-with-the-clock-bindings
                            (keys (s03-output-keys *s03-rotary-port-paths*))
                            (equations *s03-rotary-observer-equations*) (bindings *s03-low-clock*))
                 (:instance s03-measured-paths-denote (paths *s03-rotary-port-paths*)
                            (equations *s03-rotary-observer-equations*) (env (acons "clk" 0 env))))
           :in-theory (union-theories '((:e s03-compose-sampler-fields) (:e s03-output-keys)
                                        acons binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-rotary-port-cut-evaluates-on-the-measured-input-vector
  (equal (svexlist-eval
           (s03-pre-probe-cut-expressions *s03-rotary-decode-inputs* *s03-rotary-decode-input-paths* expressions) env)
         (svexlist-eval expressions
           (pairlis$ *s03-rotary-decode-inputs*
                     (svexlist-eval (s03-work-low-equations *s03-rotary-decode-input-paths*) env))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys *s03-rotary-decode-inputs*)
                            (vals (s03-work-low-equations *s03-rotary-decode-input-paths*))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst (:e s03-work-low-equations)
                                        (:e len) (:e svarlist-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-actual-rotary-enable-address-and-bypass-decode-follow-the-measured-core
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (integer-listp (s03-measured-paths *s03-rotary-control-input-paths* pre))
      (equal (s03-measured-paths *s03-rotary-port-paths*
                                (svex-alist-eval *s03-rotary-observer-equations* (acons "clk" 0 env)))
             (svexlist-eval *s03-rotary-port-expressions*
               (pairlis$ *s03-rotary-decode-inputs* (s03-measured-paths *s03-rotary-decode-input-paths* pre))))))
  :hints (("Goal"
           :use (s03-the-compiled-rotary-ports-pass-the-four-state-miter
                 s03-the-low-rotary-equations-observe-the-actual-source-ports
                 s03-the-checked-rotary-port-cut-denotes-the-exact-compiled-equations
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-rotary-control-input-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-rotary-decode-input-paths*))
                 (:instance s03-the-rotary-port-cut-evaluates-on-the-measured-input-vector
                            (expressions *s03-rotary-port-expressions*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-pre-probe-cut-expressions))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
