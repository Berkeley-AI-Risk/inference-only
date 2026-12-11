(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-sampler-storage*
  '(("phase" 4) ("row" 9) ("selected" 9) ("maximum" 40) ("rows" 20480)
    ("row_data" 40) ("difference" 40) ("total" 40) ("prefix" 40) ("target_work" 40)
    ("mass" 31) ("seed_lo" 64) ("seed_hi" 64) ("state_lo" 64) ("state_hi" 64)
    ("sum_words" 64) ("draw_bits" 64) ("bit_index" 6)))

(defun s03-sampler-source-paths (names)
  (if (endp names) nil
    (cons (cons "sampler" (car names)) (s03-sampler-source-paths (cdr names)))))

(defconst *s03-sampler-storage-names* (strip-cars *s03-sampler-storage*))
(defconst *s03-sampler-source-state-keys*
  (s03-delay-keys (s03-sampler-source-paths *s03-sampler-storage-names*)))

(defun s03-sampler-storage-expressions (fields expressions)
  (if (endp fields) nil
    (cons (svex-call 'concat (list (cadar fields) (car expressions) 0))
          (s03-sampler-storage-expressions (cdr fields) (cdr expressions)))))

(defconst *s03-source-sampler-state-expressions*
  (s03-sampler-storage-expressions *s03-sampler-storage* *s03-sampler-source-state-keys*))

(defconst *s03-sampler-control-inputs*
  '("rst_n" "clear" "seed_write" "seed_in" "score_write" "score_index" "score"))
(defconst *s03-sampler-service-paths*
  '("rst_n" "clear" "seed_write" "pending_seed" "score_write" "score_index" "score"))

(defconst *s03-sampler-source-bindings*
  (append (pairlis$ *s03-sampler-control-inputs*
                    (s03-service-low-equations *s03-sampler-service-paths*))
          (acons "exp_rom" *s03-sampler-rom-key*
                 (pairlis$ (s03-delay-keys *s03-sampler-storage-names*)
                           *s03-source-sampler-state-expressions*))))

(defconst *s03-sampler-source-local-next*
  (s03-sampler-storage-expressions *s03-sampler-storage*
     (s03-sampler-rising-equations *s03-sampler-storage-names*)))

(defconst *s03-sampler-source-rising-equations*
  (with-fast-alist *s03-sampler-source-bindings*
    (svexlist-rewrite-top (svexlist-compose *s03-sampler-source-local-next* *s03-sampler-source-bindings*))))

(defconst *s03-sampler-source-widths-next*
  (s03-sampler-storage-expressions *s03-sampler-storage*
    (s03-lookup-equations *s03-sampler-source-state-keys* (car *s03-machine*))))

(defconst *s03-sampler-source-clock-bindings* (acons "clk" 1 *s03-service-low-state*))

(defconst *s03-sampler-source-next-state-equations*
  (with-fast-alist (acons "clk" 1 *s03-service-low-state*)
    (svexlist-rewrite-top
     (svexlist-compose *s03-sampler-source-widths-next* *s03-sampler-source-clock-bindings*))))

(defthm stories260k-fit03-all-eighteen-source-sampler-register-equations-match-the-local-rtl
  (equal *s03-sampler-source-next-state-equations* *s03-sampler-source-rising-equations*)
  :rule-classes nil)

(defund s03-service-sampler-state (source-state)
  (svexlist-eval *s03-source-sampler-state-expressions* source-state))

(local (defthm s03-sampler-storage-expressions-use-only-saved-registers
  (equal (svexlist-subst *s03-source-sampler-state-expressions* (car *s03-machine*))
         *s03-sampler-source-widths-next*)
  :rule-classes nil))

(local (defthmd s03-sampler-readback-of-delay-updates
  (equal (svexlist-eval *s03-sampler-source-widths-next* env)
         (s03-service-sampler-state (svex-alist-eval (car *s03-machine*) env)))
  :hints (("Goal"
           :use (s03-sampler-storage-expressions-use-only-saved-registers
                 (:instance svexlist-eval-of-svexlist-subst
                            (pat *s03-source-sampler-state-expressions*) (al (car *s03-machine*))))
           :in-theory (union-theories '(s03-service-sampler-state (:e svexlist-subst))
                                      (theory 'minimal-theory))))))

(local (defthm s03-evaluate-clock-zero
  (equal (svex-alist-eval '(("clk" . 0)) env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthm s03-evaluate-clock-one-prefix
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluate-source-rising-substitution
  (equal (append (svex-alist-eval (acons "clk" 1 (svex-alist-compose updates *s03-low-clock*)) env) env)
         (acons "clk" 1 (append (svex-alist-eval updates (acons "clk" 0 env)) env)))
  :hints (("Goal"
           :use ((:instance s03-evaluate-clock-one-prefix (updates (svex-alist-compose updates *s03-low-clock*))))
           :in-theory (e/d (s03-evaluate-clock-zero svex-alist-eval-of-svex-compose)
                           (s03-evaluate-clock-one-prefix))))))

(local (defthmd s03-sampler-source-clock-bindings-denote-the-rising-env
  (equal (append (svex-alist-eval *s03-sampler-source-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-evaluate-source-rising-substitution (updates (car *s03-machine*))))
           :in-theory (union-theories '(s03-engine-rising-env (:e acons) (:e svex-alist-compose))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-sampler-evaluate-composed-list
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs bindings)) env)
         (svexlist-eval xs (append (svex-alist-eval bindings env) env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-sampler-source-next-clock-is-the-actual-state-update
  (equal (svexlist-eval *s03-sampler-source-next-state-equations* env)
         (s03-service-sampler-state (mv-nth 0 (s03-source-edge env))))
  :hints (("Goal"
           :use (s03-sampler-source-clock-bindings-denote-the-rising-env
                 (:instance s03-sampler-readback-of-delay-updates
                            (env (s03-engine-rising-env env)))
                 (:instance s03-sampler-evaluate-composed-list
                            (xs *s03-sampler-source-widths-next*) (bindings *s03-sampler-source-clock-bindings*)))
           :in-theory (union-theories '(s03-source-edge mv-nth (:e zp) car-cons cdr-cons
                                       (:e svexlist-compose)
                                       (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthm s03-local-sampler-bindings-cover-every-variable
  (equal *s03-sampler-source-rising-equations*
         (svexlist-rewrite-top
          (svexlist-subst *s03-sampler-source-local-next* *s03-sampler-source-bindings*)))
  :rule-classes nil))

(local (defthmd s03-sampler-evaluate-closed-list
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst xs bindings)) env)
         (svexlist-eval xs (svex-alist-eval bindings env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                             (theory 'minimal-theory))))))

(defthm stories260k-fit03-actual-service-next-state-is-the-local-sampler-state-update
  (equal (s03-service-sampler-state (mv-nth 0 (s03-source-edge env)))
         (svexlist-eval *s03-sampler-source-local-next*
                        (svex-alist-eval *s03-sampler-source-bindings* env)))
  :hints (("Goal"
           :use (s03-sampler-source-next-clock-is-the-actual-state-update
                 stories260k-fit03-all-eighteen-source-sampler-register-equations-match-the-local-rtl
                 s03-local-sampler-bindings-cover-every-variable
                 (:instance s03-sampler-evaluate-closed-list
                            (xs *s03-sampler-source-local-next*) (bindings *s03-sampler-source-bindings*)))
           :in-theory (union-theories '((:e svexlist-subst) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
