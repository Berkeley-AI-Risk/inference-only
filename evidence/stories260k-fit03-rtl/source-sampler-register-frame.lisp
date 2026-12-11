(in-package "SV")
(include-book "source-sampler-live-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-sampler-crop-is-identity-on-the-declared-four-state-width
  (implies (and (posp width) (4vec-p word)
                (unsigned-byte-p width (4vec->upper word)) (unsigned-byte-p width (4vec->lower word)))
    (equal (4vec-concat width word 0) word))
  :hints (("Goal"
           :use ((:instance 4vec-elim (x word)))
           :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)
                           (4vec-equal loghead))))))

(defconst *s03-local-saved-sampler-expressions*
  (s03-sampler-storage-expressions *s03-sampler-storage* (s03-delay-keys *s03-sampler-storage-names*)))

(local (defthmd s03-clock-environment-returns-the-width-correct-saved-registers
  (implies (and (true-listp saved) (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved))
    (equal (svexlist-eval *s03-local-saved-sampler-expressions*
                          (s03-live-local-clock-environment saved seed index score rom))
           saved))
  :hints (("Goal"
           :in-theory (e/d (s03-four-state-words-fit-the-declared-widths-p
                            s03-live-local-clock-environment s03-local-sampler-clock-environment
                            svexlist-eval svex-eval svex-kind svex-var->name svex-quote->val svex-call->fn
                            svex-call->args svex-env-lookup svex-env-fix svex-apply
                            s03-sampler-crop-is-identity-on-the-declared-four-state-width)
                           (4vec-concat 4vec->upper 4vec->lower 4vec-p unsigned-byte-p integer-range-p))))))

(local (defthmd s03-picking-sampler-fields-evaluates-just-the-picked-expressions
  (implies (equal (len names) (len expressions))
    (equal (svexlist-eval (s03-select-sampler-field-expressions keep names expressions) env)
           (s03-select-sampler-field-expressions keep names (svexlist-eval expressions env))))
  :hints (("Goal" :induct (s03-select-sampler-field-expressions keep names expressions)
           :in-theory (enable s03-select-sampler-field-expressions svexlist-eval)))))

(local (defthmd s03-phase-crop-binding-does-not-change-the-saved-values
  (let* ((env (s03-live-local-clock-environment saved seed index score rom))
         (binding (list (s14-old-pin "phase" (car saved)))))
    (implies (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
      (svex-envs-agree (svexlist-vars *s03-local-saved-sampler-expressions*) (append binding env) env)))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin)))))

(local (defthmd s03-evaluate-retained-sampler-variables-before-clock
  (implies (and (true-listp saved) (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
                (integerp (car saved)))
    (let* ((phase (car saved)) (env (s03-live-local-clock-environment saved seed index score rom)))
      (equal (svexlist-eval (s03-sampler-phase-before-fields phase) env)
             (s03-select-sampler-field-expressions (s03-sampler-phase-retained-fields phase)
                                                  *s03-sampler-storage-names* saved))))
  :hints (("Goal"
           :use (s03-clock-environment-returns-the-width-correct-saved-registers
                 s03-phase-crop-binding-does-not-change-the-saved-values
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-saved-sampler-expressions*)
                            (env1 (append (list (s14-old-pin "phase" (car saved)))
                                          (s03-live-local-clock-environment saved seed index score rom)))
                            (env2 (s03-live-local-clock-environment saved seed index score rom)))
                 (:instance s03-picking-sampler-fields-evaluates-just-the-picked-expressions
                            (names *s03-sampler-storage-names*) (expressions *s03-local-saved-sampler-expressions*)
                            (keep (s03-sampler-phase-retained-fields (car saved)))
                            (env (append (list (s14-old-pin "phase" (car saved)))
                                         (s03-live-local-clock-environment saved seed index score rom)))))
           :in-theory (e/d (s03-sampler-phase-before-fields svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                            svex-alist-eval svex-alist-eval-aux svex-eval svex-kind svex-quote->val s14-old-pin
                            4vec-p-when-integerp)
                           (s03-four-state-words-fit-the-declared-widths-p s03-select-sampler-field-expressions
                            svexlist-eval s03-live-local-clock-environment s03-sampler-phase-retained-fields))))))

(defthm stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
  (implies (and (true-listp saved) (equal (len saved) 18)
                (s03-four-state-words-fit-the-declared-widths-p *s03-sampler-storage* saved)
                (member-equal (car saved) '(0 1 2 3 4 5 6 7 8 9)))
    (let* ((keep (s03-sampler-phase-retained-fields (car saved)))
           (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
      (equal (s03-select-sampler-field-expressions keep *s03-sampler-storage-names* next)
             (s03-select-sampler-field-expressions keep *s03-sampler-storage-names* saved))))
  :hints (("Goal"
           :use (stories260k-fit03-local-sampler-clock-preserves-the-unwritten-phase-registers
                 s03-evaluate-retained-sampler-variables-before-clock)
           :in-theory (union-theories '(member-equal (:e equal) (:e integerp)) (theory 'minimal-theory))))
  :rule-classes nil)
