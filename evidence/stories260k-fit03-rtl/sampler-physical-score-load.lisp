(in-package "SV")
(include-book "sampler-row-stores"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-physical-score-store-inputs*
  (acons "score_write" 1 (remove-assoc-equal "score_write" (s03-live-sampler-env 0 nil))))

(defund s03-physical-score-store (index word packed)
  (car (svexlist-eval *s03-row-write-equations*
          (append *s03-physical-score-store-inputs*
                  (list (cons "score_index" index) (cons "score" word) (s14-old-pin "rows" packed))))))

(defund s03-read-physical-sampler-row (index packed)
  (4vec-part-select (s03-sampler-row-lsb index) 40 packed))

(local (defthmd s03-eval-row-update-compose
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose equations bindings)) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-eval-of-svexlist-compose svexlist-rewrite-top-correct)
                                             (theory 'minimal-theory))))))

(local (defthmd s03-score-input-constants-evaluate-to-themselves
  (equal (svex-alist-eval *s03-physical-score-store-inputs* env) *s03-physical-score-store-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-specialized-score-store-is-the-executed-row-write
  (equal (svexlist-eval *s03-compiled-score-store* env)
         (svexlist-eval *s03-row-write-equations* (append *s03-physical-score-store-inputs* env)))
  :hints (("Goal"
           :use ((:instance s03-eval-row-update-compose
                            (equations *s03-row-write-equations*) (bindings *s03-physical-score-store-inputs*))
                 s03-score-input-constants-evaluate-to-themselves)
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-source-score-row-equation-is-the-executed-update
  (let ((env (list (cons "score_index" index) (cons "score" score) (s14-old-pin "rows" packed))))
    (equal (s03-physical-score-store index score packed)
           (s03-evaluate-sampler-row-store "score_index" "score" env)))
  :hints (("Goal"
           :use (stories260k-fit03-source-sampler-stores-replace-the-selected-forty-bit-row
                 (:instance s03-specialized-score-store-is-the-executed-row-write
                            (env (list (cons "score_index" index) (cons "score" score)
                                       (s14-old-pin "rows" packed)))))
           :in-theory (union-theories '(s03-physical-score-store s03-evaluate-sampler-row-store
                                       (:e s03-sampler-row-store-expression) (:e s14-old-pin)
                                       svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-known-forty-bit-score-needs-no-crop
  (implies (unsigned-byte-p 40 score) (equal (4vec-concat 40 score 0) score))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-fix 4vec->upper 4vec->lower)))))

(local (defthmd s03-fix-keeps-binary-svex-arguments
  (implies (integerp integer) (equal (4vec-fix integer) integer))
  :hints (("Goal" :in-theory (enable 4vec-fix)))))

(defthm stories260k-fit03-source-score-store-writes-the-packed-row-and-preserves-all-others
  (implies (and (unsigned-byte-p 9 index) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 score))
    (equal (s03-read-physical-sampler-row probe (s03-physical-score-store index score packed))
           (if (equal probe index) score (s03-read-physical-sampler-row probe packed))))
  :hints (("Goal"
           :use (s03-source-score-row-equation-is-the-executed-update
                 (:instance stories260k-fit03-compiled-row-update-returns-the-new-row-and-holds-all-others
                            (index "score_index") (word "score") (query probe)
                            (env (list (cons "score_index" index) (cons "score" score)
                                       (s14-old-pin "rows" packed)))))
           :in-theory (e/d (s03-read-physical-sampler-row svex-eval svex-kind svex-var->name
                            svex-env-lookup s14-old-pin s03-known-forty-bit-score-needs-no-crop
                            s03-fix-keeps-binary-svex-arguments)
                           (s03-sampler-row-lsb s03-evaluate-sampler-row-store 4vec-part-select
                            4vec-concat 4vec-equal unsigned-byte-p integer-range-p))))
  :rule-classes nil)

(defun s03-source-load-score-rows (scores index packed)
  (if (endp scores) packed
    (s03-source-load-score-rows (cdr scores) (1+ (nfix index))
                                (s03-physical-score-store index (car scores) packed))))

(defun s03-score-words-p (scores)
  (if (endp scores) t (and (unsigned-byte-p 40 (car scores)) (s03-score-words-p (cdr scores)))))

(local (defthmd s03-source-score-load-covers-the-written-range
  (implies (and (natp index) (unsigned-byte-p 9 probe) (s03-score-words-p scores)
                (<= (+ index (len scores)) 512))
    (equal (s03-read-physical-sampler-row probe (s03-source-load-score-rows scores index packed))
           (if (and (<= index probe) (< probe (+ index (len scores))))
               (nth (- probe index) scores)
             (s03-read-physical-sampler-row probe packed))))
  :hints (("Goal" :induct (s03-source-load-score-rows scores index packed)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-read-physical-sampler-row s03-physical-score-store)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-source-score-store-writes-the-packed-row-and-preserves-all-others
                            (score (car scores))))))))

(defthm stories260k-fit03-loading-all-source-score-rows-defines-the-entire-four-state-memory
  (implies (and (equal (len scores) 512) (s03-score-words-p scores) (unsigned-byte-p 9 probe))
    (equal (s03-read-physical-sampler-row probe (s03-source-load-score-rows scores 0 packed))
           (nth probe scores)))
  :hints (("Goal" :use ((:instance s03-source-score-load-covers-the-written-range (index 0)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-read-physical-sampler-row s03-source-load-score-rows))))
  :rule-classes nil)
