(in-package "SV")
(include-book "source-sampled-observed-reset-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-idle-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

; The service can write the tape while the core is parked. Read gating
; and every arithmetic and core-memory enable still belong to the core.
(defconst *s03-parked-core-observed-gate-paths*
  (set-difference-equal *s03-observed-reset-pre-paths*
    '("rst_n" "clear" "seed_write" ("tape_ram" . "CEA"))))

(defconst *s03-parked-observer-busy-expression* (s03-work-low-equations '("core_busy")))
(defconst *s03-parked-observer-busy-key* (car (svexlist-vars *s03-parked-observer-busy-expression*)))

(assert-event
 (and (svar-p *s03-parked-observer-busy-key*)
      (equal (svar->delay *s03-parked-observer-busy-key*) 1)
      (equal (svexlist-vars *s03-parked-observer-busy-expression*) (list *s03-parked-observer-busy-key*))))
(defconst *s03-parked-observer-busy-binding* (list (cons *s03-parked-observer-busy-key* 0)))
(defconst *s03-parked-observer-gate-terms* (s03-work-low-equations *s03-parked-core-observed-gate-paths*))
(defconst *s03-parked-observer-gate-zeroes* (repeat (len *s03-parked-core-observed-gate-paths*) 0))

(local (defthmd s03-the-parked-core-work-gates-specialize-to-literal-zero
  (equal (s260-specialize-expressions *s03-parked-observer-gate-terms* *s03-parked-observer-busy-binding*)
         *s03-parked-observer-gate-zeroes*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-zero-gate-vector-evaluates-to-itself
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal"
           :induct (repeat count 0)
           :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-the-actual-parked-busy-word-agrees-with-the-specialized-binding
  (implies (equal (svex-env-lookup *s03-parked-observer-busy-key* env) 0)
    (s260-binding-agrees-p *s03-parked-observer-busy-binding* env))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p)))))

(local (defthmd s03-evaluating-the-parked-core-enables-produces-only-zeroes
  (implies (equal (svex-env-lookup *s03-parked-observer-busy-key* env) 0)
    (equal (svexlist-eval *s03-parked-observer-gate-terms* env)
           *s03-parked-observer-gate-zeroes*))
  :hints (("Goal"
           :use (s03-the-parked-core-work-gates-specialize-to-literal-zero
                 s03-the-actual-parked-busy-word-agrees-with-the-specialized-binding
                 (:instance s03-the-zero-gate-vector-evaluates-to-itself
                            (count (len *s03-parked-core-observed-gate-paths*)))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-parked-observer-gate-terms*)
                            (bindings *s03-parked-observer-busy-binding*)))
           :in-theory (union-theories '((:e len) (:e repeat)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-all-ordinary-work-enables-are-zero-on-a-physically-parked-core-clock
  (implies (equal (svex-env-lookup *s03-parked-observer-busy-key* env) 0)
    (equal (s03-measured-paths *s03-parked-core-observed-gate-paths* (mv-nth 1 (s03-work-edge env)))
           *s03-parked-observer-gate-zeroes*))
  :hints (("Goal"
           :use (s03-evaluating-the-parked-core-enables-produces-only-zeroes
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-parked-core-observed-gate-paths*)))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
