(in-package "SV")
(include-book "source-core-closed-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-entry-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "source-scratch-memory"
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all))

(defun s03-crop-standalone-core-state-terms (widths expressions)
  (if (endp widths) nil
    (cons (svex-call 'concat (list (car widths) (car expressions) 0))
          (s03-crop-standalone-core-state-terms (cdr widths) (cdr expressions)))))

(defun s03-widths-of-cropped-core-terms (expressions)
  (if (endp expressions) nil
    (cons (svex-quote->val (car (svex-call->args (car expressions))))
          (s03-widths-of-cropped-core-terms (cdr expressions)))))

(defund s03-checked-core-saved-word-widths ()
  (s03-widths-of-cropped-core-terms (nth 3 (s03-closed-core-overlay t))))

(defund s03-core-width-crops-match-p (sampled)
  (b* ((widths (s03-checked-core-saved-word-widths))
       (words (s03-closed-standalone-next-words sampled)))
    (and (nat-listp widths)
         (equal (len widths) (len words))
         (equal (nth 3 (s03-closed-core-overlay sampled))
                (s03-crop-standalone-core-state-terms widths words)))))

(local (defthmd s03-both-physical-core-overlays-crop-the-same-standalone-register-words
  (and (s03-core-width-crops-match-p t) (s03-core-width-crops-match-p nil))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-width-crops-match-p))
                                            (theory 'minimal-theory))))))

(defun s03-crop-core-evaluated-words (widths words)
  (if (endp widths) nil
    (cons (4vec-concat (car widths) (car words) 0)
          (s03-crop-core-evaluated-words (cdr widths) (cdr words)))))

(local (defthmd s03-natural-core-widths-evaluate-to-their-literal-values
  (implies (natp width) (equal (svex-eval width env) width))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix)))))

(local (defthmd s03-core-register-crops-evaluate-as-crops-of-the-standalone-values
  (implies (and (nat-listp widths) (equal (len widths) (len expressions)))
    (equal (svexlist-eval (s03-crop-standalone-core-state-terms widths expressions) env)
           (s03-crop-core-evaluated-words widths (svexlist-eval expressions env))))
  :hints (("Goal" :induct (s03-crop-standalone-core-state-terms widths expressions)
           :in-theory (union-theories '(s03-crop-standalone-core-state-terms s03-crop-core-evaluated-words
                                        s03-natural-core-widths-evaluate-to-their-literal-values
                                        svexlist-eval-of-cons svexlist-eval-nil s260-evaluate-array-concat
                                        nat-listp len endp atom (:e endp) (:e len) (:e nat-listp) (:e consp)
                                        acl2::len-when-atom acl2::|(equal 0 (len x))| car-cons cdr-cons
                                        (:type-prescription len) (:e natp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((consp expressions))
           :expand ((svexlist-eval expressions env)
                    (s03-crop-core-evaluated-words widths (svexlist-eval expressions env)))))))

(defthm stories260k-fit03-both-physical-service-cores-take-the-same-pre-head-step-when-their-bound-core-inputs-match
  (b* ((sampled (s03-standalone-core-entering-environment t sampled-high))
       (greedy (s03-standalone-core-entering-environment nil greedy-high))
       (pc (svex-env-lookup *s03-old-core-pc-key* sampled)))
    (implies (and (natp pc) (< pc 99)
                  (svex-envs-agree (s03-standalone-core-state-keys) sampled greedy)
                  (svex-envs-agree *s03-standalone-core-live-input-keys* sampled greedy)
                  (svex-envs-agree (s03-standalone-core-fixed-memory-keys) sampled greedy))
      (equal (s03-closed-core-states-for-variant t (svex-alist-eval (s03-closed-core-transition t) sampled-high))
             (s03-closed-core-states-for-variant nil (svex-alist-eval (s03-closed-core-transition nil) greedy-high)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-actual-service-step-evaluates-the-bound-closed-core-for-either-source-variant
                            (sampled t) (env sampled-high))
                 (:instance stories260k-fit03-the-actual-service-step-evaluates-the-bound-closed-core-for-either-source-variant
                            (sampled nil) (env greedy-high))
                 (:instance stories260k-fit03-matching-saved-core-words-and-live-and-fixed-inputs-give-the-same-pre-head-state-transition
                            (sampled (s03-standalone-core-entering-environment t sampled-high))
                            (greedy (s03-standalone-core-entering-environment nil greedy-high)))
                 s03-both-physical-core-overlays-crop-the-same-standalone-register-words
                 (:instance s03-core-register-crops-evaluate-as-crops-of-the-standalone-values
                            (widths (s03-checked-core-saved-word-widths)) (expressions (s03-closed-standalone-next-words t))
                            (env (s03-standalone-core-entering-environment t sampled-high)))
                 (:instance s03-core-register-crops-evaluate-as-crops-of-the-standalone-values
                            (widths (s03-checked-core-saved-word-widths)) (expressions (s03-closed-standalone-next-words nil))
                            (env (s03-standalone-core-entering-environment nil greedy-high))))
           :in-theory (union-theories '(s03-core-width-crops-match-p) (theory 'minimal-theory))))
  :rule-classes nil)
