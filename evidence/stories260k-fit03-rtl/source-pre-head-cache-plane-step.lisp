(in-package "SV")
(include-book "source-pre-head-cache-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-expression-comparison"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svtv/fsm" :dir :system))

(defund s03-cache-plane-operating-modes (prefix)
  (cdr (s260-plane-context prefix)))

(defund s03-cache-plane-input-equations (prefix)
  (s03-cache-plane-clock-equations nil (s260-child-paths prefix *s260-plane-inputs*)))

(defund s03-cache-plane-output-equations (prefix)
  (s03-cache-plane-clock-equations t (s260-child-paths prefix *s260-cache-output-names*)))

(defund s03-cache-plane-reference-step (prefix)
  (let ((bindings (pairlis$ *s260-plane-inputs* (s03-cache-plane-input-equations prefix))))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-subst (s260-plane-reference) bindings)))))

(defund s03-the-cache-plane-has-its-checked-configured-transition-p (prefix)
  (let ((modes (s03-cache-plane-operating-modes prefix)))
    (s03-composed-core-term-lists-match-p
      (s260-specialize-expressions (s03-cache-plane-output-equations prefix) modes)
      (s260-specialize-expressions (s03-cache-plane-reference-step prefix) modes))))

(defun s03-the-cache-plane-transitions-are-checked-p (prefixes)
  (if (endp prefixes) t
    (and (s03-the-cache-plane-has-its-checked-configured-transition-p (car prefixes))
         (s03-the-cache-plane-transitions-are-checked-p (cdr prefixes)))))

(local (defthmd s03-the-sixty-four-actual-fit03-cache-planes-have-the-checked-transitions
  (s03-the-cache-plane-transitions-are-checked-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-cache-plane-transitions-are-checked-p) (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-cache-plane-in-the-checked-inventory-has-the-reference-transition
  (implies (and (member-equal prefix prefixes) (s03-the-cache-plane-transitions-are-checked-p prefixes))
    (s03-the-cache-plane-has-its-checked-configured-transition-p prefix))
  :hints (("Goal"
           :induct (s03-the-cache-plane-transitions-are-checked-p prefixes)
           :in-theory (union-theories '(s03-the-cache-plane-transitions-are-checked-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthm s03-looking-up-cache-probe-expressions-preserves-vector-length
  (equal (len (s03-lookup-equations keys equations)) (len keys))
  :hints (("Goal" :induct (s03-lookup-equations keys equations)))))

(local (defthm s03-cache-probe-keys-preserve-vector-length
  (equal (len (s03-output-keys paths)) (len paths))
  :hints (("Goal" :induct (s03-output-keys paths)))))

(local (defthmd s03-a-cache-plane-input-vector-has-the-primitive-port-arity
  (equal (len (s03-cache-plane-input-equations prefix)) (len *s260-plane-inputs*))
  :hints (("Goal"
           :in-theory (enable s03-cache-plane-input-equations s03-cache-plane-clock-equations
                              s03-compose-sampler-fields s260-child-paths)
           :do-not-induct t))))

(defthm stories260k-fit03-the-actual-configured-cache-plane-clock-follows-the-reference-read-and-write-equations
  (implies (and (member-equal prefix (s260-cache-planes))
                (s260-binding-agrees-p (s03-cache-plane-operating-modes prefix) env))
    (equal (svexlist-eval (s03-cache-plane-output-equations prefix) env)
           (s260-plane-values (svexlist-eval (s03-cache-plane-input-equations prefix) env))))
  :hints (("Goal"
           :use (s03-the-sixty-four-actual-fit03-cache-planes-have-the-checked-transitions
                 (:instance s03-a-cache-plane-in-the-checked-inventory-has-the-reference-transition
                            (prefixes (s260-cache-planes)))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s260-specialize-expressions (s03-cache-plane-output-equations prefix)
                                                             (s03-cache-plane-operating-modes prefix)))
                            (bs (s260-specialize-expressions (s03-cache-plane-reference-step prefix)
                                                             (s03-cache-plane-operating-modes prefix))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-cache-plane-output-equations prefix))
                            (bindings (s03-cache-plane-operating-modes prefix)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-cache-plane-reference-step prefix))
                            (bindings (s03-cache-plane-operating-modes prefix)))
                 s03-a-cache-plane-input-vector-has-the-primitive-port-arity
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s260-plane-inputs*) (vals (s03-cache-plane-input-equations prefix))))
           :in-theory (union-theories '(s03-the-cache-plane-has-its-checked-configured-transition-p
                                        s03-cache-plane-reference-step s260-plane-values
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst return-last
                                        (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
