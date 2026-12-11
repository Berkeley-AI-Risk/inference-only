(in-package "SV")
(include-book "source-pre-head-engine-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-iterative-release* '(("rst_n" . 1)))

(defund s03-iterative-saved-registers (engine)
  (s260-specialize-expressions (s03-iterative-low-equations (s260-engine-all-paths engine))
                               *s03-iterative-release*))

(defund s03-iterative-engine-saved (engine saved)
  (svexlist-eval (s03-iterative-saved-registers engine) saved))

(defund s03-iterative-bound-next (engine)
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top
      (svexlist-subst (s03-iterative-saved-registers engine) *s03-head-composed-state-transition*))))

(defund s03-iterative-release-post (engine)
  (s260-specialize-expressions (s03-iterative-high-equations (s260-engine-all-paths engine))
                               *s03-iterative-release*))

(defund s03-iterative-bound-engine-next (engine)
  (let ((bindings
         (pairlis$ (s260-arithmetic-input-names engine)
                   (s03-iterative-low-equations (s260-engine-input-paths engine)))))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-subst (cdr (s260-arithmetic-eqs engine)) bindings)))))

(defund s03-iterative-ready-cut (engine)
  (let ((bindings
         (pairlis$ (s260-arithmetic-input-names engine)
                   (s03-iterative-low-equations (s260-engine-input-paths engine)))))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-subst (list (car (s260-arithmetic-eqs engine))) bindings)))))

(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(make-event
  (s260-lrat-equality-event '*s03-root-fault-clock-proof*
    (nth 7 (s03-iterative-high-equations (s260-engine-all-paths :root)))
    (nth 7 (s03-iterative-bound-engine-next :root))))

(defund s03-iterative-checked-engine-next (engine)
  (let ((actual (s03-iterative-high-equations (s260-engine-all-paths engine)))
        (expected (s03-iterative-bound-engine-next engine)))
    (if (eq engine :root)
      (and (s03-core-probe-miters-pass-p (take 7 actual) (take 7 expected))
           (s260-checked-equality-p (nth 7 actual) (nth 7 expected) *s03-root-fault-clock-proof*))
      (s03-core-probe-miters-pass-p actual expected))))

(defund s03-iterative-checked-cut (engine)
  (b* ((prior (s03-iterative-saved-registers engine))
       (vars (svexlist-vars prior)))
    (and (s03-known-measured-paths-p (s03-one-engine-probe-paths engine) *s03-iterative-probe-equations*)
         (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))
         (s03-core-probe-miters-pass-p (s03-iterative-release-post engine)
                                       (s260-specialize-expressions (s03-iterative-bound-next engine)
                                                                    *s03-iterative-release*))
         (s03-core-probe-miters-pass-p (s03-iterative-low-equations (s260-engine-ready-path engine))
                                       (s03-iterative-ready-cut engine))
         (s03-iterative-checked-engine-next engine))))

(local (defthmd s03-the-two-iterative-units-use-the-shared-source-equations
  (implies (member-eq engine '(:divider :root)) (s03-iterative-checked-cut engine))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e equal) (:e s03-iterative-checked-cut))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-eval-iterative-clock-one-prefix
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-iterative-low-clock-binding-evaluates-to-zero
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-iterative-clock-one-installs-the-exact-low-state
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-eval-iterative-clock-one-prefix (updates *s03-service-low-state*))
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*))
                 s03-the-iterative-low-clock-binding-evaluates-to-zero)
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose)
                                        acons binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-iterative-next-saved-words-use-the-actual-source-transition
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-iterative-clock-one-installs-the-exact-low-state
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge (:e svex-alist-compose) car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-source-clock-rebinding-preserves-the-iterative-low-saved-words
  (implies (s03-iterative-checked-cut engine)
    (equal (s03-iterative-engine-saved engine (s03-source-edge-environment prior pins common))
           (s03-iterative-engine-saved engine prior)))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (s03-iterative-saved-registers engine))))
           :in-theory (union-theories '(s03-iterative-engine-saved s03-iterative-checked-cut)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-iterative-leaves-have-matching-arity
  (implies (member-eq engine '(:divider :root))
    (and (svarlist-p (s260-arithmetic-input-names engine))
         (equal (len (s260-arithmetic-input-names engine))
                (len (s03-iterative-low-equations (s260-engine-input-paths engine))))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e equal) (:e svarlist-p) (:e len)
                                        (:e s260-arithmetic-input-names) (:e s260-engine-input-paths)
                                        (:e s03-iterative-low-equations))
                                      (theory 'minimal-theory))))))


(local (defthmd s03-the-released-iterative-clock-has-the-reset-input-already-bound
  (implies (equal (car pins) 1)
    (s260-binding-agrees-p *s03-iterative-release* (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment
                              svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-iterative-bound-next-expressions-are-the-saved-words-of-the-actual-next-state
  (equal (svexlist-eval (s03-iterative-bound-next engine) env)
         (s03-iterative-engine-saved engine (mv-nth 0 (s03-work-edge env))))
  :hints (("Goal"
           :use s03-iterative-next-saved-words-use-the-actual-source-transition
           :in-theory (union-theories '(s03-iterative-bound-next s03-iterative-engine-saved
                                        return-last svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-proper-one-word-list-is-reconstructed-from-its-car
  (implies (and (true-listp word-list) (equal (len word-list) 1))
    (equal (list (car word-list)) word-list))
  :hints (("Goal"
           :expand ((len word-list) (true-listp word-list))
           :in-theory (enable len true-listp)))))

(local (defthmd s03-a-proper-eight-word-list-splits-into-seven-words-and-its-last-word
  (implies (and (true-listp xs) (equal (len xs) 8))
    (equal (append (take 7 xs) (list (nth 7 xs))) xs))
  :hints (("Goal"
           :use ((:instance s03-a-proper-one-word-list-is-reconstructed-from-its-car (word-list (nthcdr 7 xs)))
                 (:instance acl2::append-of-take-and-nthcdr (acl2::n 7) (acl2::x xs)))
           :in-theory (e/d (acl2::car-of-nthcdr acl2::len-of-nthcdr acl2::true-listp-of-nthcdr)
                           (nth take nthcdr))))))

(local (defthm s03-reassembling-a-complete-eight-word-response-from-the-first-seven-and-final-word
  (implies (and (true-listp a) (true-listp b) (equal (len a) 8) (equal (len b) 8)
                (equal (take 7 a) (take 7 b)) (equal (nth 7 a) (nth 7 b)))
    (equal a b))
  :hints (("Goal"
           :use ((:instance s03-a-proper-eight-word-list-splits-into-seven-words-and-its-last-word (xs a))
                 (:instance s03-a-proper-eight-word-list-splits-into-seven-words-and-its-last-word (xs b)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil))

(local (defthmd s03-the-exact-root-post-and-local-transition-both-have-eight-expressions
  (and (equal (len (s03-iterative-high-equations (s260-engine-all-paths :root))) 8)
       (equal (len (s03-iterative-bound-engine-next :root)) 8))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-iterative-high-equations) (:e s260-engine-all-paths)
                                        (:e s03-iterative-bound-engine-next) (:e len) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-iterative-evaluation-commutes-with-taking-a-defined-prefix
  (implies (<= (nfix n) (len terms))
    (equal (take n (svexlist-eval terms env))
           (svexlist-eval (take n terms) env)))
  :hints (("Goal" :induct (take n terms) :expand ((svexlist-eval terms env))
           :in-theory (enable take svexlist-eval)))))

(local (defthmd s03-iterative-evaluation-commutes-with-selecting-a-defined-word
  (implies (< (nfix n) (len terms))
    (equal (nth n (svexlist-eval terms env))
           (svex-eval (nth n terms) env)))
  :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))

(local (defthmd s03-a-single-iterative-evaluator-preserves-its-list-projections
  (and (equal (len (svexlist-eval terms env)) (len terms))
       (true-listp (svexlist-eval terms env))
       (implies (<= 7 (len terms))
         (equal (take 7 (svexlist-eval terms env))
                (svexlist-eval (take 7 terms) env)))
       (implies (< 7 (len terms))
         (equal (nth 7 (svexlist-eval terms env))
                (svex-eval (nth 7 terms) env))))
  :hints (("Goal"
           :use ((:instance s03-iterative-evaluation-commutes-with-taking-a-defined-prefix (n 7))
                 (:instance s03-iterative-evaluation-commutes-with-selecting-a-defined-word (n 7)))
           :in-theory (enable len-of-svexlist-eval)))))

(local (defthmd s03-the-two-checked-iterative-next-states-denote-identical-words
  (implies (and (member-eq engine '(:divider :root)) (s03-iterative-checked-engine-next engine))
    (equal (s03-iterative-post (s260-engine-all-paths engine) env)
           (svexlist-eval (s03-iterative-bound-engine-next engine) env)))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use (s03-the-exact-root-post-and-local-transition-both-have-eight-expressions
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-iterative-high-equations (s260-engine-all-paths engine)))
                            (ys (s03-iterative-bound-engine-next engine)))
                 (:instance s03-core-probe-miters-denote
                            (xs (take 7 (s03-iterative-high-equations (s260-engine-all-paths engine))))
                            (ys (take 7 (s03-iterative-bound-engine-next engine))))
                 (:instance s260-lrat-svex-equality
                            (a (nth 7 (s03-iterative-high-equations (s260-engine-all-paths :root))))
                            (b (nth 7 (s03-iterative-bound-engine-next :root)))
                            (proof *s03-root-fault-clock-proof*))
                 (:instance s03-a-single-iterative-evaluator-preserves-its-list-projections
                            (terms (s03-iterative-high-equations (s260-engine-all-paths :root))))
                 (:instance s03-a-single-iterative-evaluator-preserves-its-list-projections
                            (terms (s03-iterative-bound-engine-next :root)))
                 (:instance s03-reassembling-a-complete-eight-word-response-from-the-first-seven-and-final-word
                            (a (svexlist-eval (s03-iterative-high-equations (s260-engine-all-paths :root)) env))
                            (b (svexlist-eval (s03-iterative-bound-engine-next :root) env))))
           :in-theory (union-theories '(s03-iterative-checked-engine-next s03-iterative-post
                                        member-equal (:e equal) (:e eq) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-iterative-input-recipes-evaluate-in-the-observed-port-environment
  (let ((env2 (pairlis$ (s260-arithmetic-input-names engine)
                        (s03-iterative-pre (s260-engine-input-paths engine) env))))
    (implies (member-eq engine '(:divider :root))
      (and (equal (svexlist-eval (s03-iterative-ready-cut engine) env)
                  (svexlist-eval (list (car (s260-arithmetic-eqs engine))) env2))
           (equal (svexlist-eval (s03-iterative-bound-engine-next engine) env)
                  (svexlist-eval (cdr (s260-arithmetic-eqs engine)) env2)))))
  :hints (("Goal"
           :use (s03-the-checked-iterative-leaves-have-matching-arity
                 (:instance svex-alist-eval-of-pairlis$
                            (keys (s260-arithmetic-input-names engine))
                            (vals (s03-iterative-low-equations (s260-engine-input-paths engine)))))
           :in-theory (union-theories '(s03-iterative-ready-cut s03-iterative-bound-engine-next
                                        s03-iterative-pre return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
  (b* ((env (s03-source-edge-environment prior pins common))
       (next (mv-nth 0 (s03-work-edge env)))
       (inputs (pairlis$ (s260-arithmetic-input-names engine)
                         (s03-iterative-pre (s260-engine-input-paths engine) env)))
       (eqs (s260-arithmetic-eqs engine)))
    (implies (and (member-eq engine '(:divider :root)) (equal (car pins) 1))
      (and (equal (s03-iterative-engine-saved engine prior)
                  (s03-iterative-pre (s260-engine-all-paths engine) env))
           (equal (s03-iterative-engine-saved engine next)
                  (s03-iterative-post (s260-engine-all-paths engine) env))
           (equal (s03-iterative-pre (s260-engine-ready-path engine) env)
                  (svexlist-eval (list (car eqs)) inputs))
           (equal (s03-iterative-engine-saved engine next)
                  (svexlist-eval (cdr eqs) inputs)))))
  :hints (("Goal"
           :use (s03-the-two-iterative-units-use-the-shared-source-equations
                 s03-source-clock-rebinding-preserves-the-iterative-low-saved-words
                 s03-the-released-iterative-clock-has-the-reset-input-already-bound
                 (:instance s03-the-iterative-bound-next-expressions-are-the-saved-words-of-the-actual-next-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-two-checked-iterative-next-states-denote-identical-words
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-iterative-input-recipes-evaluate-in-the-observed-port-environment
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-low-equations (s260-engine-all-paths engine)))
                            (bindings *s03-iterative-release*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-high-equations (s260-engine-all-paths engine)))
                            (bindings *s03-iterative-release*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-bound-next engine)) (bindings *s03-iterative-release*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-iterative-release-post engine))
                            (ys (s260-specialize-expressions (s03-iterative-bound-next engine) *s03-iterative-release*))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-iterative-low-equations (s260-engine-ready-path engine)))
                            (ys (s03-iterative-ready-cut engine))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-iterative-engine-saved s03-iterative-saved-registers
                                        s03-iterative-pre s03-iterative-post s03-iterative-release-post
                                        s03-iterative-checked-cut)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
