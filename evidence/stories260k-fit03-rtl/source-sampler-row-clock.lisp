(in-package "SV")
(include-book "source-sampler-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-physical-row-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-local-row-clock-fields*
  (list (nth 5 *s03-sampler-source-local-next*) (car *s03-sampler-source-local-next*)))

(defund s03-local-sampler-clock-environment (saved inputs rom)
  (append (pairlis$ *s03-sampler-control-inputs* inputs)
          (acons "exp_rom" rom (pairlis$ (s03-delay-keys *s03-sampler-storage-names*) saved))))

(local (defthmd s03-select-local-sampler-row-clock-fields
  (let ((next (s03-sampler-local-clock saved inputs rom)))
    (equal (list (nth 5 next) (car next))
           (svexlist-eval *s03-local-row-clock-fields* (s03-local-sampler-clock-environment saved inputs rom))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-local-clock s03-local-sampler-clock-environment
                                       nth (:e zp) (:e binary-+) svexlist-eval-of-cons svexlist-eval-nil
                                       car-cons cdr-cons)
                                     (theory 'minimal-theory))))))

(defund s03-specialize-live-row-equations (equations phase)
  (let ((bindings (s03-live-sampler-env phase nil)))
    (with-fast-alist bindings
      (svexlist-rewrite-top (svexlist-compose equations bindings)))))

(local (defthmd s03-sampler-live-row-clock-fields-agree
  (implies (or (equal phase 1) (equal phase 8))
    (equal (s03-specialize-live-row-equations *s03-local-row-clock-fields* phase)
           (s03-specialize-live-row-equations *s03-row-read-equations* phase)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialize-live-row-equations) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluate-constant-input-bindings
  (implies (integerp phase)
    (equal (svex-alist-eval (s03-live-sampler-env phase nil) env)
           (s03-live-sampler-env phase nil)))
  :hints (("Goal" :in-theory (enable s03-live-sampler-env svex-alist-eval svex-alist-eval-aux
                                     svex-eval svex-kind svex-quote->val s14-old-pin 4vec-p-when-integerp)))))

(local (defthmd s03-sampler-row-clock-specialization-denotes-the-live-clock
  (implies (integerp phase)
    (equal (svexlist-eval (s03-specialize-live-row-equations equations phase) env)
           (svexlist-eval equations (append (s03-live-sampler-env phase nil) env))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-of-svexlist-compose
                            (x equations) (a (s03-live-sampler-env phase nil)))
                 s03-evaluate-constant-input-bindings)
           :in-theory (union-theories '(s03-specialize-live-row-equations return-last svexlist-rewrite-top-correct)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-live-physical-row-clock-equals-the-specialized-read
  (implies (integerp phase)
    (equal (s03-physical-read-row-clock phase row rows)
           (svexlist-eval (s03-specialize-live-row-equations *s03-row-read-equations* phase)
                          (list (s14-old-pin "rows" rows) (s14-old-pin "row" row)))))
  :hints (("Goal"
           :use ((:instance s03-sampler-row-clock-specialization-denotes-the-live-clock
                            (equations *s03-row-read-equations*)
                            (env (list (s14-old-pin "rows" rows) (s14-old-pin "row" row)))))
           :in-theory (enable s03-physical-read-row-clock s03-live-sampler-env)))))

(local (defthmd s03-live-local-environment-already-contains-the-phase-controls
  (implies (equal (len saved) 18)
    (let ((env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom)))
      (svex-envs-agree (svexlist-vars *s03-local-row-clock-fields*)
                      (append (s03-live-sampler-env (car saved) nil) env) env)))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment s03-live-sampler-env
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin)))))

(local (defthmd s03-live-local-read-environment-supplies-both-physical-row-inputs
  (implies (and (equal (len saved) 18) (or (equal (car saved) 1) (equal (car saved) 8)))
    (svex-envs-agree (svexlist-vars (s03-specialize-live-row-equations *s03-row-read-equations* (car saved)))
                    (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom)
                    (list (s14-old-pin "rows" (car (cddddr saved))) (s14-old-pin "row" (nth 1 saved)))))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment svex-envs-agree s03-specialize-live-row-equations
                              svex-env-lookup svex-env-fix s14-old-pin)))))

(local (defthmd s03-live-local-row-clock-runs-the-physical-row-read
  (implies (and (equal (len saved) 18) (or (equal (car saved) 1) (equal (car saved) 8)))
    (equal (svexlist-eval *s03-local-row-clock-fields*
                         (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom))
           (s03-physical-read-row-clock (car saved) (nth 1 saved) (car (cddddr saved)))))
  :hints (("Goal"
           :use (s03-live-local-environment-already-contains-the-phase-controls
                 s03-live-local-read-environment-supplies-both-physical-row-inputs
                 (:instance s03-sampler-live-row-clock-fields-agree (phase (car saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-row-clock-fields*)
                            (env1 (append (s03-live-sampler-env (car saved) nil)
                                          (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom)))
                            (env2 (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom)))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-specialize-live-row-equations *s03-row-read-equations* (car saved)))
                            (env1 (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom))
                            (env2 (list (s14-old-pin "rows" (car (cddddr saved))) (s14-old-pin "row" (nth 1 saved)))))
                 (:instance s03-sampler-row-clock-specialization-denotes-the-live-clock
                            (equations *s03-local-row-clock-fields*)
                            (phase (car saved))
                            (env (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom)))
                 (:instance s03-live-physical-row-clock-equals-the-specialized-read
                            (phase (car saved)) (row (nth 1 saved)) (rows (car (cddddr saved)))))
           :in-theory (union-theories '(integerp (:e integerp)) (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-sampler-clock-reads-the-selected-physical-row
  (let* ((phase (car saved)) (row (nth 1 saved)) (rows (car (cddddr saved)))
         (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
    (implies (and (equal (len saved) 18) (or (equal phase 1) (equal phase 8))
                  (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p rows))
      (equal (list (nth 5 next) (car next))
             (list (s03-read-physical-sampler-row row rows) (if (equal phase 1) 2 9)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-read-score-and-read-mass-clock-exactly-the-selected-row
                            (phase (car saved)) (index (nth 1 saved)) (packed (car (cddddr saved))))
                 s03-live-local-row-clock-runs-the-physical-row-read
                 (:instance s03-select-local-sampler-row-clock-fields (inputs (list 1 0 0 seed 0 index score))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(local (defthmd s03-measured-sampler-row-memory-has-the-declared-width
  (let ((saved (s03-service-sampler-state env)))
    (and (equal (len saved) 18) (s03-sampler-packed-rows-fit-p (car (cddddr saved)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-saved-sampler-word-fits-its-declared-width-in-four-state-logic
                            (prior env)))
           :in-theory (e/d (s03-four-state-words-fit-the-declared-widths-p s03-sampler-packed-rows-fit-p)
                           (unsigned-byte-p integer-range-p 4vec->upper 4vec->lower 4vec-p))))))

(defthm stories260k-fit03-configured-source-clock-reads-the-selected-physical-sampler-row
  (let* ((saved (s03-service-sampler-state env))
         (phase (car saved)) (row (nth 1 saved))
         (edge (s03-source-edge env))
         (measured (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 edge)))
         (next (s03-service-sampler-state (mv-nth 0 edge))))
    (implies (and (or (equal phase 1) (equal phase 8)) (unsigned-byte-p 9 row)
                  (equal measured (list 1 0 0 seed 0 index score)))
      (equal (list (nth 5 next) (car next))
             (list (s03-read-physical-sampler-row row (car (cddddr saved))) (if (equal phase 1) 2 9)))))
  :hints (("Goal"
           :use (s03-measured-sampler-row-memory-has-the-declared-width
                 stories260k-fit03-service-sampler-clock-uses-observed-inputs-and-saved-data
                 (:instance stories260k-fit03-local-sampler-clock-reads-the-selected-physical-row
                            (saved (s03-service-sampler-state env))
                            (rom (svex-env-lookup *s03-sampler-rom-key* env))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
