(in-package "SV")
(include-book "source-core-physical-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-scratch-delay-variable (name)
  (make-svar :name (str::cat name "_mem") :delay 1))

(defund s03-scratch-packed-word-expression (name width depth)
  (svex-call 'concat (list (* width depth) (svex-var (s260-array-memory-key name)) 0)))

(defund s03-a-shared-scratch-bank-has-the-same-physical-word-binding-p (description)
  (b* (((list name width depth &) description)
       (key (s03-scratch-delay-variable name))
       (term (s03-scratch-packed-word-expression name width depth)))
    (and (member-equal (svar-fix key) (svarlist-fix (s03-standalone-core-state-keys)))
         (equal (svex-lookup key (nth 4 (s03-closed-core-overlay t))) term)
         (equal (svex-lookup key (nth 4 (s03-closed-core-overlay nil))) term))))

(defun s03-all-scratch-bank-bindings-checked-p (descriptions)
  (if (endp descriptions) t
    (and (s03-a-shared-scratch-bank-has-the-same-physical-word-binding-p (car descriptions))
         (s03-all-scratch-bank-bindings-checked-p (cdr descriptions)))))

(local (defthmd s03-the-checked-scratch-bank-bindings-are-closed-over-both-actual-source-cores
  (s03-all-scratch-bank-bindings-checked-p *s260-local-arrays*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-scratch-bank-bindings-checked-p)) (theory 'minimal-theory))))))

(local (defthmd s03-every-catalogued-scratch-bank-has-its-checked-binding
  (implies (and (member-equal description descriptions)
                (s03-all-scratch-bank-bindings-checked-p descriptions))
    (s03-a-shared-scratch-bank-has-the-same-physical-word-binding-p description))
  :hints (("Goal"
           :induct (s03-all-scratch-bank-bindings-checked-p descriptions)
           :in-theory (union-theories '(s03-all-scratch-bank-bindings-checked-p member-equal endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-checked-scratch-binding-crops-the-actual-packed-bank
  (implies (natp (* width depth))
    (equal (svex-eval (s03-scratch-packed-word-expression name width depth) state0)
           (4vec-concat (* width depth) (svex-env-lookup (s260-array-memory-key name) state0) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-scratch-packed-word-expression svex-eval svexlist-eval
                            svex-kind svex-call->fn svex-call->args svex-var->name svex-quote->val
                            svex-apply)
                           (4vec-concat s260-array-memory-key svex-env-lookup))))))

(local (defthmd s03-a-scratch-bank-expression-is-present-and-has-natural-packed-width
  (implies (and (posp width) (posp depth))
    (and (s03-scratch-packed-word-expression name width depth)
         (natp (* width depth))))
  :hints (("Goal"
           :in-theory (enable s03-scratch-packed-word-expression svex-call posp natp)))))

(defthm stories260k-fit03-matching-shared-core-saved-words-match-every-physical-scratch-bank-word
  (b* (((list name width depth &) description)
       (key (s260-array-memory-key name)))
    (implies (and (member-equal description *s260-local-arrays*) (posp width) (posp depth)
                  (natp address) (< address depth)
                  (equal (s03-closed-core-states-for-variant t sampled)
                         (s03-closed-core-states-for-variant nil greedy)))
      (equal (s260-memory-word width depth address (svex-env-lookup key sampled))
             (s260-memory-word width depth address (svex-env-lookup key greedy)))))
  :hints (("Goal"
           :use (s03-the-checked-scratch-bank-bindings-are-closed-over-both-actual-source-cores
                 (:instance s03-every-catalogued-scratch-bank-has-its-checked-binding
                            (descriptions *s260-local-arrays*))
                 (:instance s03-matching-physical-saved-state-words-imply-the-standalone-saved-input-agreement
                            (sampled-high sampled) (greedy-high greedy))
                 (:instance lookup-when-svex-envs-agree
                            (v (s03-scratch-delay-variable (car description)))
                            (vars (s03-standalone-core-state-keys))
                            (x (s03-standalone-core-entering-environment t sampled))
                            (y (s03-standalone-core-entering-environment nil greedy)))
                 (:instance s03-a-scratch-bank-expression-is-present-and-has-natural-packed-width
                            (name (car description)) (width (cadr description)) (depth (caddr description)))
                 (:instance s03-evaluating-the-checked-scratch-binding-crops-the-actual-packed-bank
                            (name (car description)) (width (cadr description)) (depth (caddr description)) (state0 sampled))
                 (:instance s03-evaluating-the-checked-scratch-binding-crops-the-actual-packed-bank
                            (name (car description)) (width (cadr description)) (depth (caddr description)) (state0 greedy))
                 (:instance s260-array-word-with-high-extension
                            (w (cadr description)) (depth (caddr description)) (i address) (high 0)
                            (mem (svex-env-lookup (s260-array-memory-key (car description)) sampled)))
                 (:instance s260-array-word-with-high-extension
                            (w (cadr description)) (depth (caddr description)) (i address) (high 0)
                            (mem (svex-env-lookup (s260-array-memory-key (car description)) greedy))))
           :in-theory (union-theories '(s03-a-shared-scratch-bank-has-the-same-physical-word-binding-p
                                        s03-standalone-core-entering-environment svex-env-lookup-of-svex-alist-eval
                                        nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
