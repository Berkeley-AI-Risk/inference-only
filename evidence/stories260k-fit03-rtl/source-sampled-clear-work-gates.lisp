(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s03-cleared-observed-work-paths*
  (append '("seed_write" "score_write" "done" ("tape_ram" . "CEA"))
          *s03-parked-core-observed-gate-paths*))

; The bad condition is true if the measured CLEAR is exactly one and
; any observed work signal differs from the defined zero word.
(local (defun s03-all-zero-expression (expressions)
  (if (endp expressions) -1
    (svex-call 'bitand
      (list (svex-call '=== (list (car expressions) 0))
            (s03-all-zero-expression (cdr expressions)))))))

(local (defun s03-work-active-despite-clear-expression (clear expressions)
  (svex-call 'bitand
    (list (svex-call '=== (list clear 1))
          (svex-call 'bitnot (list (s03-all-zero-expression expressions)))))))

(local (defconst *s03-clear-guard-expression* (car (s03-work-low-equations '("clear")))))
(local (defconst *s03-clear-work-expressions* (s03-work-low-equations *s03-cleared-observed-work-paths*)))
(local (defconst *s03-clear-engine-expressions* (s03-iterative-high-equations *s03-core-issue-busy-paths*)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-conflicting-work-certificate*
    (s03-work-active-despite-clear-expression *s03-clear-guard-expression* *s03-clear-work-expressions*) 0)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-conflicting-engine-certificate*
    (s03-work-active-despite-clear-expression *s03-clear-guard-expression* *s03-clear-engine-expressions*) 0)))

(local (defthmd s03-the-all-zero-expression-decides-whether-every-four-state-value-is-zero
  (equal (svex-eval (s03-all-zero-expression expressions) env)
         (if (equal (svexlist-eval expressions env) (repeat (len expressions) 0)) -1 0))
  :hints (("Goal" :induct (len expressions)
           :in-theory (e/d (s03-all-zero-expression svex-eval-of-svex-call svex-apply
                            svexlist-eval svex-eval-of-quoted len repeat 4vec-===
                            bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))))))

(local (defthmd s03-an-unsatisfiable-clear-conflict-leaves-only-zero-words
  (implies (and (equal (svex-eval clear env) 1)
                (equal (svex-eval (s03-work-active-despite-clear-expression clear expressions) env) 0))
    (equal (svexlist-eval expressions env) (repeat (len expressions) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-work-active-despite-clear-expression svex-eval-of-svex-call
                            svex-apply svexlist-eval svex-eval-of-quoted 4vec-bitnot
                            s03-the-all-zero-expression-decides-whether-every-four-state-value-is-zero)
                           (svex-eval))))))

(local (defthmd s03-checked-clear-conflicts-are-unsatisfiable-in-the-compiled-source
  (and (s03-known-measured-paths-p *s03-cleared-observed-work-paths* *s03-work-probe-equations*)
       (equal (len *s03-clear-work-expressions*) (len *s03-cleared-observed-work-paths*))
       (equal (len *s03-clear-engine-expressions*) 2)
       (s260-checked-equality-p
        (s03-work-active-despite-clear-expression *s03-clear-guard-expression* *s03-clear-work-expressions*)
        0 *s03-clear-conflicting-work-certificate*)
       (s260-checked-equality-p
        (s03-work-active-despite-clear-expression *s03-clear-guard-expression* *s03-clear-engine-expressions*)
        0 *s03-clear-conflicting-engine-certificate*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s03-work-active-despite-clear-expression) (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-probe-is-the-value-of-the-checked-guard
  (equal (s260-pin "clear" (mv-nth 1 (s03-work-edge env)))
         (svex-eval *s03-clear-guard-expression* env))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("clear"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-observed-clear-clock-suppresses-all-measured-work-and-tape-writes
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s260-pin "clear" pre) 1)
      (and (equal (s03-measured-paths *s03-cleared-observed-work-paths* pre)
                  (repeat (len *s03-cleared-observed-work-paths*) 0))
           (equal (s03-iterative-post *s03-core-issue-busy-paths* env) '(0 0)))))
  :hints (("Goal"
           :use (s03-checked-clear-conflicts-are-unsatisfiable-in-the-compiled-source
                 s03-the-clear-probe-is-the-value-of-the-checked-guard
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-cleared-observed-work-paths*))
                 (:instance s03-an-unsatisfiable-clear-conflict-leaves-only-zero-words
                            (clear *s03-clear-guard-expression*) (expressions *s03-clear-work-expressions*))
                 (:instance s03-an-unsatisfiable-clear-conflict-leaves-only-zero-words
                            (clear *s03-clear-guard-expression*) (expressions *s03-clear-engine-expressions*))
                 (:instance s260-lrat-svex-equality
                            (a (s03-work-active-despite-clear-expression
                                 *s03-clear-guard-expression* *s03-clear-work-expressions*))
                            (b 0) (proof *s03-clear-conflicting-work-certificate*))
                 (:instance s260-lrat-svex-equality
                            (a (s03-work-active-despite-clear-expression
                                 *s03-clear-guard-expression* *s03-clear-engine-expressions*))
                            (b 0) (proof *s03-clear-conflicting-engine-certificate*)))
           :in-theory (union-theories '(s03-iterative-post svex-eval-of-quoted
                                        (:e s03-work-low-equations) (:e s03-iterative-high-equations)
                                        (:e svex-kind) (:e svex-quote->val) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
