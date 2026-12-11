(in-package "SV")
(include-book "source-trained-exponential" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-physical-exp-input-paths* (s260-exp-paths *s260-exp-names*))
(defconst *s03-physical-exp-output-paths* (s260-exp-paths *s260-exp-results*))
(defconst *s03-physical-exp-core-paths*
  '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault") ("core" . "exp_range")))
(defconst *s03-exp-probe-paths*
  (remove-duplicates-equal (append *s03-physical-exp-input-paths* *s03-physical-exp-output-paths*)))

(defun s03-compile-exponential-probes (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv source state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" (vl::vl-loadresult->design source)
                                (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil state moddb aliases))
       (name (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal name (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top name) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :compile err constraints) nil state moddb aliases))
       ((mv err probes) (s03-source-probes *s03-exp-probe-paths* (moddb-modname-get-index name moddb) moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observed (hons-copy (with-fast-alist comb (svex-alist-compose probes comb))))
       ((unless (equal (svex-alist-keys observed) (s03-output-keys *s03-exp-probe-paths*)))
        (mv :unexpected-probe-inventory nil state moddb aliases))
       ((mv root table & reversed) (s14-pack-object observed nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal observed (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-exponential-probe-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-compile-exponential-probes state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-exponential-probe-event "Exponential probe preparation failed: ~x0" err)
        (value `(defconst *s03-exponential-probe-equations*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-exponential-probe-event state))

(defund s03-exponential-pre-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-exponential-probe-equations* *s03-low-clock*))

(defund s03-exponential-post-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-exponential-probe-equations*
                             (acons "clk" 1 *s03-service-low-state*)))

(defund s03-physical-exp-input-values (env)
  (svexlist-eval (s03-exponential-pre-equations *s03-physical-exp-input-paths*) env))

(defund s03-exp-response-and-sticky-range (words)
  (list (nth 2 words) (nth 3 words) (nth 4 words) (nth 5 words)))

(local (defund s03-exp-composed-port-equations ()
  (let ((bindings (pairlis$ *s260-exp-names* (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-subst (s260-exp-edge-forms) bindings))))))

(local (defthmd s03-the-active-fit03-exponential-clock-has-the-checked-source-lookup-form
  (s260-exp-equivalent-p (s03-exponential-post-equations *s03-physical-exp-output-paths*)
                         (s03-exp-composed-port-equations))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-exp-equivalent-p) (:e s03-exponential-post-equations)
                                        (:e s03-exp-composed-port-equations))
                                      (theory 'minimal-theory))))))

(local (defun s03-compiled-exponential-output-aliases-agree-p ()
  (s260-rom-equivalent-p 64 t (s03-work-high-equations *s03-physical-exp-core-paths*)
                         (s03-exp-response-and-sticky-range
                           (s03-exponential-post-equations *s03-physical-exp-output-paths*)))))

(local (defthmd s03-the-exponential-output-alias-check-succeeds
  (s03-compiled-exponential-output-aliases-agree-p)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-compiled-exponential-output-aliases-agree-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-module-output-aliases-match-the-compiled-parent
  (s260-rom-equivalent-p 64 t (s03-work-high-equations *s03-physical-exp-core-paths*)
                         (s03-exp-response-and-sticky-range
                           (s03-exponential-post-equations *s03-physical-exp-output-paths*)))
  :hints (("Goal"
           :use s03-the-exponential-output-alias-check-succeeds
           :in-theory (union-theories '(s03-compiled-exponential-output-aliases-agree-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-probe-table-contains-six-clock-output-expressions
  (equal (len (s03-exponential-post-equations *s03-physical-exp-output-paths*)) 6)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-exponential-post-equations) (:e len))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-defined-index-of-an-evaluated-expression-list-is-the-evaluated-indexed-expression
  (implies (and (natp i) (< i (len expressions)))
    (equal (nth i (svexlist-eval expressions env))
           (svex-eval (nth i expressions) env)))
  :hints (("Goal" :induct (nth i expressions)
           :in-theory (enable nth svexlist-eval)))))

(local (defthmd s03-evaluation-commutes-with-projecting-the-four-exponential-response-contacts
  (implies (equal (len expressions) 6)
    (equal (svexlist-eval (s03-exp-response-and-sticky-range expressions) env)
           (s03-exp-response-and-sticky-range (svexlist-eval expressions env))))
  :hints (("Goal"
           :use ((:instance s03-a-defined-index-of-an-evaluated-expression-list-is-the-evaluated-indexed-expression (i 2))
                 (:instance s03-a-defined-index-of-an-evaluated-expression-list-is-the-evaluated-indexed-expression (i 3))
                 (:instance s03-a-defined-index-of-an-evaluated-expression-list-is-the-evaluated-indexed-expression (i 4))
                 (:instance s03-a-defined-index-of-an-evaluated-expression-list-is-the-evaluated-indexed-expression (i 5)))
           :in-theory (union-theories '(s03-exp-response-and-sticky-range svexlist-eval-of-cons svexlist-eval-nil
                                        (:e <) (:e natp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-port-output-probes-are-the-four-core-response-contacts
  (equal (svexlist-eval (s03-work-high-equations *s03-physical-exp-core-paths*) env)
         (s03-exp-response-and-sticky-range
           (svexlist-eval (s03-exponential-post-equations *s03-physical-exp-output-paths*) env)))
  :hints (("Goal"
           :use (s03-the-exponential-module-output-aliases-match-the-compiled-parent
                 s03-the-exponential-probe-table-contains-six-clock-output-expressions
                 (:instance s260-rom-equivalent-denotes (depth 64) (listp t)
                            (a (s03-work-high-equations *s03-physical-exp-core-paths*))
                            (b (s03-exp-response-and-sticky-range
                                 (s03-exponential-post-equations *s03-physical-exp-output-paths*))))
                 (:instance s03-evaluation-commutes-with-projecting-the-four-exponential-response-contacts
                            (expressions (s03-exponential-post-equations *s03-physical-exp-output-paths*))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-exponential-probe-table-contains-eleven-clock-input-expressions
  (equal (len (s03-exponential-pre-equations *s03-physical-exp-input-paths*)) 11)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-exponential-pre-equations) (:e len))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-clock-substitution-evaluates-with-the-measured-physical-inputs
  (equal (svexlist-eval (s03-exp-composed-port-equations) env)
         (svexlist-eval (s260-exp-edge-forms)
                        (pairlis$ *s260-exp-names* (s03-physical-exp-input-values env))))
  :hints (("Goal"
           :use (s03-the-exponential-probe-table-contains-eleven-clock-input-expressions
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s260-exp-names*) (vals (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
           :in-theory (union-theories '(s03-exp-composed-port-equations s03-physical-exp-input-values return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst
                                        (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-exponential-response-observes-the-checked-lookup-at-the-measured-clock-inputs
  (equal (s03-measured-paths *s03-physical-exp-core-paths* (mv-nth 2 (s03-work-edge env)))
         (s03-exp-response-and-sticky-range
           (svexlist-eval (s260-exp-edge-forms)
                          (pairlis$ *s260-exp-names* (s03-physical-exp-input-values env)))))
  :hints (("Goal"
           :use (s03-the-active-fit03-exponential-clock-has-the-checked-source-lookup-form
                 s03-the-exponential-port-output-probes-are-the-four-core-response-contacts
                 s03-the-exponential-clock-substitution-evaluates-with-the-measured-physical-inputs
                 (:instance s260-exp-equivalent-denotes
                            (x (s03-exponential-post-equations *s03-physical-exp-output-paths*))
                            (y (s03-exp-composed-port-equations)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths *s03-physical-exp-core-paths*)))
           :in-theory (union-theories '((:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
