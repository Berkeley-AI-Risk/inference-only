(in-package "SV")
(include-book "source-sampler-row-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-score-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-score-capture-equations*
  (let ((next *s03-sampler-source-local-next*))
    (list (car next) (cadr next) (cadddr next) (car (cddddr next)) (nth 7 next))))
(defconst *s03-score-capture-live-bindings*
  (append *s03-physical-score-store-inputs* '(("seed_write" . 0))))
(defconst *s03-live-score-capture-equations*
  (with-fast-alist *s03-score-capture-live-bindings*
    (svexlist-rewrite-top (svexlist-compose *s03-score-capture-equations* *s03-score-capture-live-bindings*))))

(defconst *s03-score-capture-scalar-equations*
  (list (car *s03-live-score-capture-equations*)
        (cadr *s03-live-score-capture-equations*)
        (caddr *s03-live-score-capture-equations*)
        (car (cddddr *s03-live-score-capture-equations*))))

(local (fgl::def-fgl-thm s03-live-score-capture-sets-maximum-and-enters-mass-pass-on-last-score
  (implies (and (unsigned-byte-p 9 index) (unsigned-byte-p 40 score)
                (unsigned-byte-p 40 maximum-upper) (unsigned-byte-p 40 maximum-lower)
                (or (equal index 0) (equal maximum-upper maximum-lower))
                (unsigned-byte-p 9 row-upper) (unsigned-byte-p 9 row-lower)
                (unsigned-byte-p 40 total-upper) (unsigned-byte-p 40 total-lower))
    (let* ((row (4vec row-upper row-lower)) (total (4vec total-upper total-lower))
           (last (equal index 511))
           (maximum (4vec maximum-upper maximum-lower))
           (inputs (list (cons "score_index" index) (cons "score" score) (s14-old-pin "maximum" maximum)
                         (s14-old-pin "row" row) (s14-old-pin "total" total))))
      (equal (svexlist-eval *s03-score-capture-scalar-equations* inputs)
             (list (if last 1 0) (if last 0 row)
                   (if (equal index 0) score (s03-maximum-word score maximum-upper))
                   (if last 0 total)))))
  :rule-classes nil))

(local (defthmd s03-sampler-score-capture-reads-the-five-local-register-equations
  (let ((next (s03-sampler-local-clock saved inputs rom)))
    (equal (list (car next) (cadr next) (cadddr next) (car (cddddr next)) (nth 7 next))
           (svexlist-eval *s03-score-capture-equations* (s03-local-sampler-clock-environment saved inputs rom))))
  :hints (("Goal" :in-theory (union-theories '(s03-sampler-local-clock s03-local-sampler-clock-environment
                                             svexlist-eval-of-cons svexlist-eval-nil nth (:e zp)
                                             car-cons cdr-cons (:e binary-+))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-score-capture-constant-bindings-evaluate-to-themselves
  (equal (svex-alist-eval *s03-score-capture-live-bindings* env) *s03-score-capture-live-bindings*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-score-capture-composition-preserves-evaluation
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose equations bindings)) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-score-capture-specialization-denotes-the-live-clock
  (equal (svexlist-eval *s03-live-score-capture-equations* env)
         (svexlist-eval *s03-score-capture-equations* (append *s03-score-capture-live-bindings* env)))
  :hints (("Goal"
           :use (s03-score-capture-constant-bindings-evaluate-to-themselves
                 (:instance s03-score-capture-composition-preserves-evaluation
                            (equations *s03-score-capture-equations*) (bindings *s03-score-capture-live-bindings*)))
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top)) (theory 'minimal-theory))))))

(local (defthmd s03-active-idle-score-inputs-already-have-the-live-bindings
  (implies (and (equal (len saved) 18) (equal (car saved) 0))
    (let ((env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)))
      (svex-envs-agree (svexlist-vars *s03-score-capture-equations*) (append *s03-score-capture-live-bindings* env) env)))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-score-capture-projection-is-the-specialized-clock
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 1 index score) rom))
        (env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)))
    (implies (and (equal (len saved) 18) (equal (car saved) 0))
      (equal (list (car next) (cadr next) (cadddr next) (car (cddddr next)) (nth 7 next))
             (svexlist-eval *s03-live-score-capture-equations* env))))
  :hints (("Goal"
           :use (s03-active-idle-score-inputs-already-have-the-live-bindings
                 (:instance s03-sampler-score-capture-reads-the-five-local-register-equations
                            (inputs (list 1 0 0 seed 1 index score)))
                 (:instance s03-score-capture-specialization-denotes-the-live-clock
                            (env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-score-capture-equations*)
                            (env1 (append *s03-score-capture-live-bindings*
                                          (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)))
                            (env2 (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom))))
           :in-theory (union-theories '((:e svexlist-vars)) (theory 'minimal-theory))))))

(local (defthmd s03-score-capture-scalar-outputs-use-the-measured-fields
  (let ((env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom))
        (data (list (cons "score_index" index) (cons "score" score) (s14-old-pin "maximum" (cadddr saved))
                    (s14-old-pin "row" (cadr saved)) (s14-old-pin "total" (nth 7 saved)))))
    (svex-envs-agree (svexlist-vars *s03-score-capture-scalar-equations*) env data))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-score-capture-projects-the-four-scalar-outputs
  (let ((next (s03-sampler-local-clock saved (list 1 0 0 seed 1 index score) rom))
        (data (list (cons "score_index" index) (cons "score" score) (s14-old-pin "maximum" (cadddr saved))
                    (s14-old-pin "row" (cadr saved)) (s14-old-pin "total" (nth 7 saved)))))
    (implies (and (equal (len saved) 18) (equal (car saved) 0))
      (equal (list (car next) (cadr next) (cadddr next) (nth 7 next))
             (svexlist-eval *s03-score-capture-scalar-equations* data))))
  :hints (("Goal"
           :use (s03-score-capture-projection-is-the-specialized-clock
                 s03-score-capture-scalar-outputs-use-the-measured-fields
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-score-capture-scalar-equations*)
                            (env1 (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom))
                            (env2 (list (cons "score_index" index) (cons "score" score)
                                        (s14-old-pin "maximum" (cadddr saved)) (s14-old-pin "row" (cadr saved))
                                        (s14-old-pin "total" (nth 7 saved))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil cons-equal car-cons cdr-cons (:e svexlist-vars))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-score-clock-updates-maximum-and-starts-sampling-at-row-511
  (let* ((inputs (list 1 0 0 seed 1 index score))
         (next (s03-sampler-local-clock saved inputs rom))
         (maximum (cadddr saved)) (row (cadr saved)) (total (nth 7 saved))
         (last (equal index 511)))
    (implies (and (equal (len saved) 18) (equal (car saved) 0)
                  (unsigned-byte-p 9 index) (unsigned-byte-p 40 score)
                  (4vec-p maximum) (4vec-p row) (4vec-p total)
                  (unsigned-byte-p 40 (4vec->upper maximum)) (unsigned-byte-p 40 (4vec->lower maximum))
                  (or (equal index 0) (integerp maximum))
                  (unsigned-byte-p 9 (4vec->upper row)) (unsigned-byte-p 9 (4vec->lower row))
                  (unsigned-byte-p 40 (4vec->upper total)) (unsigned-byte-p 40 (4vec->lower total)))
      (equal (list (car next) (cadr next) (cadddr next) (nth 7 next))
             (list (if last 1 0) (if last 0 row)
                   (if (equal index 0) score (s03-maximum-word score maximum)) (if last 0 total)))))
  :hints (("Goal"
           :use (s03-score-capture-projects-the-four-scalar-outputs
                 (:instance 4vec-elim (x (cadddr saved)))
                 (:instance 4vec-elim (x (cadr saved)))
                 (:instance 4vec-elim (x (nth 7 saved)))
                 (:instance s03-live-score-capture-sets-maximum-and-enters-mass-pass-on-last-score
                            (maximum-upper (4vec->upper (cadddr saved))) (maximum-lower (4vec->lower (cadddr saved)))
                            (row-upper (4vec->upper (cadr saved))) (row-lower (4vec->lower (cadr saved)))
                            (total-upper (4vec->upper (nth 7 saved))) (total-lower (4vec->lower (nth 7 saved)))))
           :in-theory (union-theories '(4vec->upper 4vec->lower 2vec-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthm s03-score-capture-memory-is-the-cropped-score-store
  (equal (cadddr *s03-live-score-capture-equations*)
         (car (svexlist-rewrite-top
                (list (svex-call 'concat (list 20480 (car *s03-compiled-score-store*) 0))))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svex-call) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-score-capture-store-has-the-held-memory-and-new-score
  (let ((env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom))
        (data (list (cons "score_index" index) (cons "score" score) (s14-old-pin "rows" (car (cddddr saved))))))
    (svex-envs-agree (svexlist-vars *s03-compiled-score-store*) env data))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment s14-old-pin svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-score-capture-constant-store-controls-evaluate-to-themselves
  (equal (svex-alist-eval *s03-physical-score-store-inputs* env) *s03-physical-score-store-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-compiled-physical-score-store-denotes-the-measured-clock-expression
  (let ((data (list (cons "score_index" index) (cons "score" score) (s14-old-pin "rows" packed))))
    (equal (car (svexlist-eval *s03-compiled-score-store* data)) (s03-physical-score-store index score packed)))
  :hints (("Goal"
           :use ((:instance s03-score-capture-composition-preserves-evaluation
                            (equations *s03-row-write-equations*) (bindings *s03-physical-score-store-inputs*)
                            (env (list (cons "score_index" index) (cons "score" score) (s14-old-pin "rows" packed))))
                 (:instance s03-score-capture-constant-store-controls-evaluate-to-themselves
                            (env (list (cons "score_index" index) (cons "score" score) (s14-old-pin "rows" packed)))))
           :in-theory (union-theories '(s03-physical-score-store (:e svexlist-rewrite-top) (:e svexlist-compose))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-first-of-a-nonempty-set-of-expressions-evaluates-its-first-expression
  (implies (consp terms)
    (equal (car (svexlist-eval terms env)) (svex-eval (car terms) env)))
  :hints (("Goal" :in-theory (enable svexlist-eval)))))

(local (defthmd s03-crop-the-measured-row-store
  (let* ((expr (car *s03-compiled-score-store*))
         (crop (svex-call 'concat (list 20480 expr 0)))
         (result (svexlist-rewrite-top (list crop))))
    (equal (svex-eval (car result) env) (4vec-concat 20480 (svex-eval expr env) 0)))
  :hints (("Goal"
           :use ((:instance svexlist-rewrite-top-correct
                            (x (list (svex-call 'concat (list 20480 (car *s03-compiled-score-store*) 0)))))
                 (:instance s03-first-of-a-nonempty-set-of-expressions-evaluates-its-first-expression
                            (terms (svexlist-rewrite-top
                                    (list (svex-call 'concat (list 20480 (car *s03-compiled-score-store*) 0)))))))
           :in-theory (enable svexlist-eval-of-cons svex-eval svex-apply)))))

(defthm stories260k-fit03-local-score-clock-stores-the-measured-score-in-the-physical-row-bank
  (let* ((inputs (list 1 0 0 seed 1 index score))
         (next (s03-sampler-local-clock saved inputs rom))
         (packed (car (cddddr saved))))
    (implies (and (equal (len saved) 18) (equal (car saved) 0))
      (equal (car (cddddr next)) (4vec-concat 20480 (s03-physical-score-store index score packed) 0))))
  :hints (("Goal"
           :use (s03-score-capture-projection-is-the-specialized-clock
                 s03-score-capture-memory-is-the-cropped-score-store
                 s03-score-capture-store-has-the-held-memory-and-new-score
                 (:instance s03-crop-the-measured-row-store
                            (env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)))
                 (:instance s03-compiled-physical-score-store-denotes-the-measured-clock-expression
                            (packed (car (cddddr saved))))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-compiled-score-store*)
                            (env1 (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom))
                            (env2 (list (cons "score_index" index) (cons "score" score)
                                        (s14-old-pin "rows" (car (cddddr saved)))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil cons-equal car-cons cdr-cons
                                        (:e car) (:e cdr) (:e svexlist-rewrite-top) (:e svex-call))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
