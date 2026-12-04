(in-package "SV")
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-cursor-health-eval-of-a-case-comparison
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval
              svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-cursor-false-trigger-does-not-check-its-engine
   (implies (equal (svex-eval condition env) 0)
     (equal (svex-eval (m5d-vg-imp condition ready) env) 1))
   :hints (("Goal" :in-theory (enable m5d-vg-imp svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))

(local
 (defthmd s14-cursor-quiet-clock-short-circuits-the-engine-trigger
   (implies (or (equal (svex-eval a env) 0) (equal (svex-eval b env) 0))
     (equal (svex-eval (svex-call 'bitand (list a b)) env) 0))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand
                                      3vec-bitand 4vec->upper 4vec->lower 4vec)))))

(local
 (defthmd s14-cursor-all-proved-status-clauses-hold
   (implies (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1))
     (equal (svex-eval (svex-call 'bitand (list a b)) env) 1))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand)))))

(local
 (defthmd s14-cursor-age-reads-the-original-delayed-register
   (equal (svex-eval (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env)
          (nth 3 (m5d-vg-cursor-view env)))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields nth
                  (:e m5d-vg-prior-terms) (:e s14-public-previous-term)
                  (:e zp) (:e binary-+) (:e endp) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-all-arithmetic-requirements-are-vacuous-at-an-interior-age
   (implies (and (not (equal (nth 3 (m5d-vg-cursor-view env)) 2))
                 (not (equal (nth 3 (m5d-vg-cursor-view env)) 127)))
     (equal (svex-eval (m5d-vg-arithmetic-healthy) env) 1))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-arithmetic-healthy m5d-vg-all
             s14-cursor-age-reads-the-original-delayed-register
             s14-cursor-health-eval-of-a-case-comparison
             s14-cursor-false-trigger-does-not-check-its-engine
             s14-cursor-quiet-clock-short-circuits-the-engine-trigger
             s14-cursor-all-proved-status-clauses-hold
             svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
             (:e endp) (:e equal) car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-fitted-cursor-is-arithmetically-healthy-away-from-issue-and-slow-retirement
  (let ((age (nth 3 (m5d-vg-cursor-view prior))))
    (implies (and (not (equal age 2)) (not (equal age 127)))
      (m5d-vg-healthy-contacts prior rx)))
  :hints (("Goal"
     :use ((:instance s14-all-arithmetic-requirements-are-vacuous-at-an-interior-age
             (env (s14-public-native-base 1 rx prior)))
           (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1)))
     :in-theory (union-theories '(m5d-vg-healthy-contacts) (theory 'minimal-theory))
     :do-not-induct t)))
