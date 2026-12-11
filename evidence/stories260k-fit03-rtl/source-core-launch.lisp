(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defconst *s03-launch-cursor-fields*
  '(("busy" 1) ("pc" 8) ("age" 7) ("ii" 10) ("jj" 10) ("kk" 10)
    ("pos" 7) ("last_q" 7) ("ell" 3)))

(defun s03-load-core-launch-equations (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv (vl::vl-loadresult source) state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad) (vl::vl-design->sv-design "stories260k_board" source.design (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (er soft 's03-load-core-launch-equations "Could not elaborate the exact sampled RTL: ~x0" err)))
    (value (list 'defconst '*s03-compiled-launch-cursor*
                 (kwote (s14-module-equations *s03-launch-cursor-fields* (s03-core-module board)))))))

(make-event (s03-load-core-launch-equations state))

(defconst *s03-launch-cursor-paths* (s260-child-paths '("core") (strip-cars *s03-launch-cursor-fields*)))

(defconst *s03-launch-cursor-equations*
  (let ((clocks (list (cons "clk" 1) (s14-old-pin "clk" 0))))
    (with-fast-alist clocks
      (svexlist-rewrite-top (svexlist-compose *s03-compiled-launch-cursor* clocks)))))

(defconst *s03-core-launch-keys* (svexlist-vars *s03-launch-cursor-equations*))
(defconst *s03-core-launch-inputs* (s03-head-cursor-input-paths *s03-core-launch-keys*))

(local (defthmd s03-core-launch-extraction-agrees-with-the-physical-clock-and-saved-words
  (and (s03-post-probe-cut-p *s03-core-launch-keys* *s03-core-launch-inputs*
                            *s03-launch-cursor-paths* *s03-launch-cursor-equations*)
       (s03-contact-saved-state-check-p *s03-launch-cursor-paths*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-post-probe-cut-p) (:e s03-contact-saved-state-check-p))
                                            (theory 'minimal-theory))))))

(defconst *s03-idle-core-accepted-launch-values*
  (pairlis$ (s03-delay-keys '("rst_n" "cancel" "bad_issue" "bad_result" "start" "busy")) '(1 0 0 0 1 0)))

(defconst *s03-core-on-accepted-launch-equations*
  (with-fast-alist *s03-idle-core-accepted-launch-values*
    (svexlist-rewrite-top (svexlist-compose *s03-launch-cursor-equations* *s03-idle-core-accepted-launch-values*))))

(defconst *s03-started-core-cursor*
  (append '(1 0 0 0 0 0)
          (list (svex-call 'concat (list 7 (make-svar :name "first_pos" :delay 1) 0))
                (svex-call 'concat (list 7 (make-svar :name "last_pos" :delay 1) 0)) 0)))

(local (defthmd s03-defining-the-launch-selectors-gives-the-started-core-cursor
  (s03-four-state-list-equal-p *s03-core-on-accepted-launch-equations* *s03-started-core-cursor*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-four-state-list-equal-p))
                                            (theory 'minimal-theory))))))

(defund s03-core-launch-cut (pre)
  (pairlis$ *s03-core-launch-keys* (s03-measured-paths *s03-core-launch-inputs* pre)))

(defund s03-idle-core-accepts-the-measured-launch-p (pre)
  (equal (s03-measured-paths (s260-child-paths '("core") '("rst_n" "cancel" "bad_issue" "bad_result" "start" "busy")) pre)
         '(1 0 0 0 1 0)))

(defund s03-physical-core-launch-cursor (saved)
  (svexlist-eval (s03-work-low-equations *s03-launch-cursor-paths*) saved))

(local (defthmd s03-evaluate-started-core-cursor-uses-the-first-and-last-position
  (implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 lastp)
                (equal (svex-env-lookup (make-svar :name "first_pos" :delay 1) env) first)
                (equal (svex-env-lookup (make-svar :name "last_pos" :delay 1) env) lastp))
    (equal (svexlist-eval *s03-started-core-cursor* env) (list 1 0 0 0 0 0 first lastp 0)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-var->name svex-call->args svex-call->fn svex-apply
                            4vec-concat 2vec-p 2vec->val 4vec->upper 4vec->lower)
                           (svex-env-lookup unsigned-byte-p integer-range-p))))))

(local (defthmd s03-core-launch-cut-reads-the-physical-first-and-last-position
  (and (equal (svex-env-lookup (make-svar :name "first_pos" :delay 1) (s03-core-launch-cut pre))
              (svex-env-lookup (make-svar :name '("core" . "first_pos")) pre))
       (equal (svex-env-lookup (make-svar :name "last_pos" :delay 1) (s03-core-launch-cut pre))
              (svex-env-lookup (make-svar :name '("core" . "last_pos")) pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-core-launch-cut s03-measured-paths svex-env-lookup-of-cons-split
                            4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup 4vec-fix))))))

(local (defthmd s03-an-accepted-launch-can-rebind-the-proved-selector-values
  (implies (s03-idle-core-accepts-the-measured-launch-p pre)
    (svex-envs-agree keys (append *s03-idle-core-accepted-launch-values* (s03-core-launch-cut pre)) (s03-core-launch-cut pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-idle-core-accepts-the-measured-launch-p s03-core-launch-cut s03-measured-paths
                            svex-envs-agree-by-witness svex-env-lookup-of-cons-split 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup 4vec-fix))))))

(local (defthmd s03-source-launch-constant-controls-evaluate-to-the-same-constants
  (equal (svex-alist-eval *s03-idle-core-accepted-launch-values* env) *s03-idle-core-accepted-launch-values*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-source-launch-equation-substitution-can-be-evaluated-with-the-overridden-environment
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose expressions overrides)) env)
         (svexlist-eval expressions (append (svex-alist-eval overrides env) env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-core-launch-substitution-denotes-the-saved-edge-under-the-known-contacts
  (implies (s03-idle-core-accepts-the-measured-launch-p pre)
    (equal (svexlist-eval *s03-launch-cursor-equations* (s03-core-launch-cut pre))
           (svexlist-eval *s03-started-core-cursor* (s03-core-launch-cut pre))))
  :hints (("Goal"
           :use (s03-defining-the-launch-selectors-gives-the-started-core-cursor
                 (:instance s03-source-launch-constant-controls-evaluate-to-the-same-constants (env (s03-core-launch-cut pre)))
                 (:instance s03-source-launch-equation-substitution-can-be-evaluated-with-the-overridden-environment
                            (expressions *s03-launch-cursor-equations*) (overrides *s03-idle-core-accepted-launch-values*)
                            (env (s03-core-launch-cut pre)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-core-on-accepted-launch-equations*) (ys *s03-started-core-cursor*)
                            (env (s03-core-launch-cut pre)))
                 (:instance s03-an-accepted-launch-can-rebind-the-proved-selector-values
                            (keys (svexlist-vars *s03-launch-cursor-equations*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-launch-cursor-equations*)
                            (env1 (append *s03-idle-core-accepted-launch-values* (s03-core-launch-cut pre)))
                            (env2 (s03-core-launch-cut pre))))
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-compose) (:e svexlist-vars)
                                        )
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-an-idle-source-core-accepts-a-measured-launch-with-its-first-and-last-tape-positions
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (svex-env-lookup (make-svar :name '("core" . "first_pos")) pre) first)
                  (equal (svex-env-lookup (make-svar :name '("core" . "last_pos")) pre) lastp)
                  (unsigned-byte-p 7 first) (unsigned-byte-p 7 lastp))
      (equal (s03-physical-core-launch-cursor next) (list 1 0 0 0 0 0 first lastp 0))))
  :hints (("Goal"
           :use (s03-core-launch-extraction-agrees-with-the-physical-clock-and-saved-words
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state (paths *s03-launch-cursor-paths*))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-core-launch-keys*) (inputs *s03-core-launch-inputs*)
                            (outputs *s03-launch-cursor-paths*) (expressions *s03-launch-cursor-equations*))
                 (:instance s03-core-launch-cut-reads-the-physical-first-and-last-position
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-core-launch-substitution-denotes-the-saved-edge-under-the-known-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-evaluate-started-core-cursor-uses-the-first-and-last-position
                            (env (s03-core-launch-cut (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-core-launch-cut s03-physical-core-launch-cursor)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
