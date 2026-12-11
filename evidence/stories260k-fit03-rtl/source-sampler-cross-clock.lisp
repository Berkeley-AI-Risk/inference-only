(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-row-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-cross-input-paths (keys)
  (if (endp keys) nil
    (cons (if (zp (svar->delay (car keys)))
              (svar->name (car keys))
            (cons "sampler" (svar->name (car keys))))
          (s03-cross-input-paths (cdr keys)))))

(defconst *s03-cross-input-keys* (svexlist-vars *s03-cross-equations*))
(defconst *s03-cross-pre-paths* (s03-cross-input-paths *s03-cross-input-keys*))
(defconst *s03-cross-post-paths*
  '(("sampler" . "prefix") ("sampler" . "selected") ("sampler" . "row") ("sampler" . "phase")))

(defconst *s03-cross-source-equations*
  (append (s03-service-low-equations '("winner" "done")) (s03-service-high-equations *s03-cross-post-paths*)))
(defconst *s03-cross-source-bindings*
  (pairlis$ *s03-cross-input-keys* (s03-service-low-equations *s03-cross-pre-paths*)))
(defconst *s03-cross-source-composed*
  (with-fast-alist *s03-cross-source-bindings*
    (svexlist-rewrite-top (svexlist-subst *s03-cross-equations* *s03-cross-source-bindings*))))

(local (defthmd s03-compiled-cdf-is-the-sampler-crossing-expression
  (equal (svexlist-eval *s03-cross-source-equations* env)
         (svexlist-eval *s03-cross-source-composed* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs *s03-cross-source-equations*) (ys *s03-cross-source-composed*)))
           :in-theory (union-theories '((:e s03-four-state-list-equal-p)) (theory 'minimal-theory))))))

(local (defthmd s03-evaluate-crossing-contact-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthmd s03-cdf-on-the-source-edge-uses-the-measured-sampler-registers
  (b* (((mv & pre post) (s03-source-edge env)))
    (equal (append (s03-measured-paths '("winner" "done") pre) (s03-measured-paths *s03-cross-post-paths* post))
           (svexlist-eval *s03-cross-equations*
             (pairlis$ *s03-cross-input-keys* (s03-measured-paths *s03-cross-pre-paths* pre)))))
  :hints (("Goal"
           :use (s03-compiled-cdf-is-the-sampler-crossing-expression
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths '("winner" "done")))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-cross-pre-paths*))
                 (:instance s03-high-equations-denote-the-post-edge-source-probes (paths *s03-cross-post-paths*))
                 (:instance svexlist-eval-of-append
                            (a (s03-service-low-equations '("winner" "done")))
                            (b (s03-service-high-equations *s03-cross-post-paths*)))
                 (:instance s03-evaluate-crossing-contact-substitution
                            (expressions *s03-cross-equations*) (bindings *s03-cross-source-bindings*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-cross-input-keys*) (vals (s03-service-low-equations *s03-cross-pre-paths*))))
           :in-theory (union-theories '((:e s03-service-low-equations) (:e s03-service-high-equations)
                                       (:e s03-known-measured-paths-p) (:e svexlist-rewrite-top) (:e svexlist-subst)
                                       (:e pairlis$) (:e append) (:e len) (:e svarlist-p) (:e zp) mv-nth)
                                      (theory 'minimal-theory)))))

(defconst *s03-cdf-live-inputs* (s03-live-sampler-env 9 nil))
(defconst *s03-cdf-live-equations* (s03-specialize-live-row-equations *s03-cross-equations* 9))

(defun s03-cdf-live-edge-p (env)
  (and (equal (svex-env-lookup "rst_n" env) 1)
       (equal (svex-env-lookup "clear" env) 0)
       (equal (svex-env-lookup "score_write" env) 0)
       (equal (svex-env-lookup (make-svar :name "phase" :delay 1) env) 9)))

(local (defthmd s03-cdf-adds-no-new-values-to-its-live-edge-environment
  (implies (s03-cdf-live-edge-p env)
    (svex-envs-agree (svexlist-vars *s03-cross-equations*) (append *s03-cdf-live-inputs* env) env))
  :hints (("Goal" :in-theory (enable s03-cdf-live-edge-p svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-cdf-live-inputs-evaluate-to-themselves
  (equal (svex-alist-eval *s03-cdf-live-inputs* env) *s03-cdf-live-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluate-the-specialized-cdf-controls
  (equal (svexlist-eval (s03-specialize-live-row-equations expressions phase) env)
         (svexlist-eval expressions (append (svex-alist-eval (s03-live-sampler-env phase nil) env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-live-row-equations return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-cdf-live-substitution-denotes-the-extracted-expression
  (implies (s03-cdf-live-edge-p env)
    (equal (svexlist-eval *s03-cross-equations* env) (svexlist-eval *s03-cdf-live-equations* env)))
  :hints (("Goal"
           :use (s03-cdf-adds-no-new-values-to-its-live-edge-environment s03-cdf-live-inputs-evaluate-to-themselves
                 (:instance s03-evaluate-the-specialized-cdf-controls (expressions *s03-cross-equations*) (phase 9))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-cross-equations*) (env1 (append *s03-cdf-live-inputs* env)) (env2 env)))
           :in-theory (union-theories '((:e svexlist-vars) (:e s03-specialize-live-row-equations) (:e s03-live-sampler-env))
                                      (theory 'minimal-theory))))))

(defun s03-cdf-data-environment (prefix mass target row selected)
  (list (s14-old-pin "prefix" prefix) (s14-old-pin "row_data" mass) (s14-old-pin "target_work" target)
        (s14-old-pin "row" row) (s14-old-pin "selected" selected)))

(local (fgl::def-fgl-thm s03-evaluate-live-cdf-data
  (implies (and (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
    (let ((choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
      (equal (svexlist-eval *s03-cdf-live-equations* (s03-cdf-data-environment prefix mass target row selected))
             (list choice (if (equal row 511) 1 0) (+ prefix mass) choice (loghead 9 (1+ row))
                   (if (equal row 511) 0 8)))))
  :rule-classes nil))

(defund s03-cdf-from-observed-registers (pre)
  (pairlis$ *s03-cross-input-keys* (s03-measured-paths *s03-cross-pre-paths* pre)))

(local (defthmd s03-live-cdf-equations-read-only-the-five-data-words
  (let ((data (s03-cdf-data-environment
               (svex-env-lookup (make-svar :name "prefix" :delay 1) env)
               (svex-env-lookup (make-svar :name "row_data" :delay 1) env)
               (svex-env-lookup (make-svar :name "target_work" :delay 1) env)
               (svex-env-lookup (make-svar :name "row" :delay 1) env)
               (svex-env-lookup (make-svar :name "selected" :delay 1) env))))
    (equal (svexlist-eval *s03-cdf-live-equations* env)
           (svexlist-eval *s03-cdf-live-equations* data)))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-cdf-live-equations*) (env1 env)
                            (env2 (s03-cdf-data-environment
                                   (svex-env-lookup (make-svar :name "prefix" :delay 1) env)
                                   (svex-env-lookup (make-svar :name "row_data" :delay 1) env)
                                   (svex-env-lookup (make-svar :name "target_work" :delay 1) env)
                                   (svex-env-lookup (make-svar :name "row" :delay 1) env)
                                   (svex-env-lookup (make-svar :name "selected" :delay 1) env)))))
           :in-theory (enable s03-cdf-data-environment svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin)))))

(defthm stories260k-fit03-physical-sampler-crossing-updates-the-cdf-and-exposes-the-winner
  (b* (((mv & pre post) (s03-source-edge env))
       (inputs (s03-cdf-from-observed-registers pre))
       (prefix (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs))
       (mass (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs))
       (target (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs))
       (row (svex-env-lookup (make-svar :name "row" :delay 1) inputs))
       (selected (svex-env-lookup (make-svar :name "selected" :delay 1) inputs))
       (choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
    (implies (and (s03-cdf-live-edge-p inputs) (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (equal (append (s03-measured-paths '("winner" "done") pre) (s03-measured-paths *s03-cross-post-paths* post))
             (list choice (if (equal row 511) 1 0) (+ prefix mass) choice (loghead 9 (1+ row))
                   (if (equal row 511) 0 8)))))
  :hints (("Goal"
           :use (s03-cdf-on-the-source-edge-uses-the-measured-sampler-registers
                 (:instance s03-cdf-live-substitution-denotes-the-extracted-expression
                            (env (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                 (:instance s03-live-cdf-equations-read-only-the-five-data-words
                            (env (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                 (:instance s03-evaluate-live-cdf-data
                            (prefix (svex-env-lookup (make-svar :name "prefix" :delay 1)
                                                     (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                            (mass (svex-env-lookup (make-svar :name "row_data" :delay 1)
                                                   (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                            (target (svex-env-lookup (make-svar :name "target_work" :delay 1)
                                                     (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                            (row (svex-env-lookup (make-svar :name "row" :delay 1)
                                                  (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))
                            (selected (svex-env-lookup (make-svar :name "selected" :delay 1)
                                                       (s03-cdf-from-observed-registers (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-cdf-from-observed-registers mv-nth (:e zp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
