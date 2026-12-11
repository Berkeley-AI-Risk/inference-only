(in-package "SV")
(include-book "source-sampler-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-four-state-words-fit-the-declared-widths-p (fields values)
  (if (endp fields) (endp values)
    (and (consp values) (4vec-p (car values))
         (unsigned-byte-p (cadar fields) (4vec->upper (car values)))
         (unsigned-byte-p (cadar fields) (4vec->lower (car values)))
         (s03-four-state-words-fit-the-declared-widths-p (cdr fields) (cdr values)))))

(defun s03-positive-width-declarations-p (fields)
  (if (endp fields) t
    (and (posp (cadar fields)) (s03-positive-width-declarations-p (cdr fields)))))

(local (defthmd s03-cropping-a-four-state-word-fits-both-components
  (implies (posp width)
    (let ((word (4vec-concat width before 0)))
      (and (4vec-p word)
           (unsigned-byte-p width (4vec->upper word))
           (unsigned-byte-p width (4vec->lower word)))))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec-p 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-sampler-width-crops-establish-the-declared-widths
  (implies (s03-positive-width-declarations-p fields)
    (s03-four-state-words-fit-the-declared-widths-p fields
      (svexlist-eval (s03-sampler-storage-expressions fields expressions) env)))
  :hints (("Goal" :induct (s03-sampler-storage-expressions fields expressions)
           :in-theory (e/d (svex-eval svex-kind svex-quote->val svex-call->fn svex-call->args svex-apply
                            svexlist-eval s03-cropping-a-four-state-word-fits-both-components)
                           (4vec-concat 4vec->upper 4vec->lower unsigned-byte-p integer-range-p))))))

(defthm stories260k-fit03-every-saved-sampler-word-fits-its-declared-width-in-four-state-logic
  (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* (s03-service-sampler-state prior))
  :hints (("Goal"
           :use ((:instance s03-sampler-width-crops-establish-the-declared-widths
                            (fields *s03-sampler-storage*) (expressions *s03-sampler-source-state-keys*) (env prior)))
           :in-theory (union-theories '(s03-service-sampler-state (:e s03-sampler-storage-expressions)
                                       (:e s03-positive-width-declarations-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-local-source-sampler-clock-restores-all-declared-four-state-widths
  (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage*
                                                  (s03-sampler-local-clock saved inputs rom))
  :hints (("Goal"
           :use ((:instance s03-sampler-width-crops-establish-the-declared-widths
                            (fields *s03-sampler-storage*)
                            (expressions (s03-sampler-rising-equations *s03-sampler-storage-names*))
                            (env (append (pairlis$ *s03-sampler-control-inputs* inputs)
                                         (acons "exp_rom" rom
                                           (pairlis$ (s03-delay-keys *s03-sampler-storage-names*) saved))))))
           :in-theory (union-theories '(s03-sampler-local-clock (:e s03-sampler-storage-expressions)
                                       (:e s03-sampler-rising-equations) (:e s03-delay-keys)
                                       (:e s03-positive-width-declarations-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
