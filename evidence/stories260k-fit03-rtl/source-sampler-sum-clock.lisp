(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-physical-mass-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-local-mass-sum-outputs* (s03-direct-sampler-phase-written-equations 4))
(defconst *s03-local-mass-sum-without-memory*
  (list (car *s03-local-mass-sum-outputs*) (cadr *s03-local-mass-sum-outputs*) (cadddr *s03-local-mass-sum-outputs*)))
(defconst *s03-local-mass-store-output* (caddr *s03-local-mass-sum-outputs*))

(defun s03-local-mass-sum-data (row mass total packed)
  (list (s14-old-pin "row" row) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed) (s14-old-pin "total" total)))

(local (fgl::def-fgl-thm s03-local-sum-clock-advances-the-row-and-running-total
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
    (equal (svexlist-eval *s03-local-mass-sum-without-memory* (s03-local-mass-sum-data row mass total packed))
           (list (if (equal row 511) 5 1) (loghead 9 (1+ row)) (+ total mass))))
  :rule-classes nil))

(local (defthm s03-local-sum-memory-equation-is-the-specialized-mass-store
  (equal *s03-local-mass-store-output*
         (car (s03-specialize-live-row-equations *s03-row-write-equations* 4)))
  :hints (("Goal" :in-theory (union-theories '((:e s03-specialize-live-row-equations) (:e car))
                                            (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-local-sum-clock-controls-are-constant-expressions
  (equal (svex-alist-eval *s03-physical-mass-store-inputs* env) *s03-physical-mass-store-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluate-the-extracted-mass-store-with-its-controls
  (let ((data (list (s14-old-pin "row" row) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed))))
    (equal (svexlist-eval (s03-specialize-live-row-equations *s03-row-write-equations* 4) data)
           (svexlist-eval *s03-row-write-equations* (append *s03-physical-mass-store-inputs* data))))
  :hints (("Goal"
           :use ((:instance s03-local-sum-clock-controls-are-constant-expressions
                            (env (list (s14-old-pin "row" row) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed)))))
           :in-theory (union-theories '(s03-specialize-live-row-equations (:e s03-live-sampler-env) return-last
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-mass-sum-clock-memory-does-not-read-the-total
  (equal (svex-eval *s03-local-mass-store-output* (s03-local-mass-sum-data row mass total packed))
         (svex-eval *s03-local-mass-store-output*
                    (list (s14-old-pin "row" row) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed))))
  :hints (("Goal"
           :use ((:instance svex-eval-when-envs-agree
                            (x *s03-local-mass-store-output*) (env1 (s03-local-mass-sum-data row mass total packed))
                            (env2 (list (s14-old-pin "row" row) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed)))))
           :in-theory (enable s03-local-mass-sum-data s14-old-pin svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-local-mass-sum-memory-word-is-the-physical-mass-store
  (equal (svex-eval *s03-local-mass-store-output* (s03-local-mass-sum-data row mass total packed))
         (s03-physical-mass-store row mass packed))
  :hints (("Goal"
           :use (s03-mass-sum-clock-memory-does-not-read-the-total s03-local-sum-memory-equation-is-the-specialized-mass-store
                 s03-evaluate-the-extracted-mass-store-with-its-controls)
           :in-theory (union-theories '(s03-physical-mass-store (:e s03-specialize-live-row-equations)
                                       car-cons svexlist-eval-of-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-sum-clock-specialized-environment-has-the-saved-row-mass-and-total
  (svex-envs-agree (svexlist-vars *s03-local-mass-sum-outputs*)
    (s03-live-local-clock-environment saved seed index score rom)
    (s03-local-mass-sum-data (nth 1 saved) (nth 10 saved) (nth 7 saved) (nth 4 saved)))
  :hints (("Goal"
           :in-theory (enable s03-local-mass-sum-data s03-live-local-clock-environment
                              s03-local-sampler-clock-environment s14-old-pin nth
                              svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-local-sum-and-mass-store-are-the-selected-output-values
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
    (equal (svexlist-eval *s03-local-mass-sum-outputs* (s03-local-mass-sum-data row mass total packed))
           (list (if (equal row 511) 5 1) (loghead 9 (1+ row)) (s03-physical-mass-store row mass packed) (+ total mass))))
  :hints (("Goal"
           :use (s03-local-mass-sum-memory-word-is-the-physical-mass-store s03-local-sum-clock-advances-the-row-and-running-total)
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil cons-equal) (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-sampler-clock-stores-the-mass-and-advances-the-total
  (let* ((next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
         (row (nth 1 saved)) (packed (nth 4 saved)) (total (nth 7 saved)) (mass (nth 10 saved)))
    (implies (and (equal (len saved) 18) (equal (car saved) 4)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
      (equal (s03-select-sampler-field-expressions '("phase" "row" "rows" "total") *s03-sampler-storage-names* next)
             (list (if (equal row 511) 5 1) (loghead 9 (1+ row)) (s03-physical-mass-store row mass packed) (+ total mass)))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
                 s03-sum-clock-specialized-environment-has-the-saved-row-mass-and-total
                 (:instance s03-local-sum-and-mass-store-are-the-selected-output-values
                            (row (nth 1 saved)) (mass (nth 10 saved)) (total (nth 7 saved)) (packed (nth 4 saved)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-mass-sum-outputs*)
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (s03-local-mass-sum-data (nth 1 saved) (nth 10 saved) (nth 7 saved) (nth 4 saved)))))
           :in-theory (union-theories '((:e s03-live-sampler-written-fields) (:e s03-direct-sampler-phase-written-equations)
                                       (:e svexlist-vars) member-equal (:e equal) (:e consp) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
