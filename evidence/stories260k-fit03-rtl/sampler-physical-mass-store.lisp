(in-package "SV")
(include-book "sampler-physical-score-load"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-physical-mass-store-inputs* (s03-live-sampler-env 4 nil))

(defund s03-physical-mass-store (index mass packed)
  (car (svexlist-eval *s03-row-write-equations*
          (append *s03-physical-mass-store-inputs*
                  (list (s14-old-pin "row" index) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed))))))

(local (defthmd s03-eval-mass-update-compose
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose equations bindings)) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-eval-of-svexlist-compose svexlist-rewrite-top-correct)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-mass-input-constants-evaluate-to-themselves
  (equal (svex-alist-eval *s03-physical-mass-store-inputs* env) *s03-physical-mass-store-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-specialized-mass-store-is-the-executed-row-write
  (equal (svexlist-eval *s03-compiled-mass-store* env)
         (svexlist-eval *s03-row-write-equations* (append *s03-physical-mass-store-inputs* env)))
  :hints (("Goal"
           :use ((:instance s03-eval-mass-update-compose
                            (equations *s03-row-write-equations*) (bindings *s03-physical-mass-store-inputs*))
                 s03-mass-input-constants-evaluate-to-themselves)
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defconst *s03-mass-store-index* (make-svar :name "row" :delay 1))
(defconst *s03-mass-store-word* (svex-call 'concat (list 31 (make-svar :name "mass" :delay 1) 0)))

(local (defthmd s03-source-mass-row-equation-is-the-executed-update
  (let ((env (list (s14-old-pin "row" index) (s14-old-pin "mass" mass) (s14-old-pin "rows" packed))))
    (equal (s03-physical-mass-store index mass packed)
           (s03-evaluate-sampler-row-store *s03-mass-store-index* *s03-mass-store-word* env)))
  :hints (("Goal"
           :use (stories260k-fit03-source-sampler-stores-replace-the-selected-forty-bit-row
                 (:instance s03-specialized-mass-store-is-the-executed-row-write
                            (env (list (s14-old-pin "row" index) (s14-old-pin "mass" mass)
                                       (s14-old-pin "rows" packed)))))
           :in-theory (union-theories '(s03-physical-mass-store s03-evaluate-sampler-row-store
                                       (:e s03-sampler-row-store-expression) (:e s14-old-pin)
                                       svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-known-mass-word-needs-no-crop
  (implies (unsigned-byte-p 31 mass)
    (and (equal (4vec-concat 31 mass 0) mass) (equal (4vec-concat 40 mass 0) mass)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-fix 4vec->upper 4vec->lower)))))

(local (defthmd s03-fix-keeps-mass-arguments
  (implies (integerp integer) (equal (4vec-fix integer) integer))
  :hints (("Goal" :in-theory (enable 4vec-fix)))))

(defthm stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
  (implies (and (unsigned-byte-p 9 index) (unsigned-byte-p 9 probe) (unsigned-byte-p 31 mass))
    (equal (s03-read-physical-sampler-row probe (s03-physical-mass-store index mass packed))
           (if (equal probe index) mass (s03-read-physical-sampler-row probe packed))))
  :hints (("Goal"
           :use (s03-source-mass-row-equation-is-the-executed-update
                 (:instance stories260k-fit03-compiled-row-update-returns-the-new-row-and-holds-all-others
                            (index *s03-mass-store-index*) (word *s03-mass-store-word*) (query probe)
                            (env (list (s14-old-pin "row" index) (s14-old-pin "mass" mass)
                                       (s14-old-pin "rows" packed)))))
           :in-theory (e/d (s03-read-physical-sampler-row svex-eval svex-kind svex-var->name
                            svex-call->fn svex-call->args svex-apply svex-env-lookup s14-old-pin
                            s03-known-mass-word-needs-no-crop s03-fix-keeps-mass-arguments)
                           (s03-sampler-row-lsb s03-evaluate-sampler-row-store 4vec-part-select 4vec-concat
                            4vec-equal unsigned-byte-p integer-range-p))))
  :rule-classes nil)
