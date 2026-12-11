(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-logit-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "std/lists/repeat" :dir :system)
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

;; Clocks 3 through 6 hold a pre-head result without retiring it. Use
;; the full physical inventory, including all three ROM enables.

(local (defconst *s03-hold-enable-expressions*
  (s03-work-low-equations *s03-parked-core-observed-gate-paths*)))
(defconst *s03-hold-age-paths* '(("core" . "age")))
(local (defconst *s03-hold-age-expressions* (s03-work-low-equations *s03-hold-age-paths*)))
(local (defconst *s03-hold-age-source-key* (make-svar :name '("core" . "age") :delay 1)))
(local (defconst *s03-hold-evaluated-age-binding*
  (list (cons *s03-hold-age-source-key* (car *s03-hold-age-expressions*)))))


(local (defthmd s03-all-observed-hold-enables-use-the-cropped-age
  (s03-core-probe-miters-pass-p
   *s03-hold-enable-expressions*
   (s03-specialize-logit-operands *s03-hold-enable-expressions* *s03-hold-evaluated-age-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-enables-are-all-zero-at-every-fast-hold-age
  (implies (member-equal age '(3 4 5 6))
    (s03-four-state-list-equal-p
     (s260-specialize-expressions *s03-hold-enable-expressions*
                                  (list (cons *s03-hold-age-source-key* age)))
     *s03-parked-observer-gate-zeroes*))
  :hints (("Goal" :cases ((equal age 3) (equal age 4) (equal age 5))
           :in-theory (union-theories '(member-equal car-cons cdr-cons
                                        (:e s03-four-state-list-equal-p) (:e s260-specialize-expressions)
                                        (:e equal) (:e endp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-observed-hold-age-binds-the-specialized-environment
  (implies (and (integerp age)
                (equal (svexlist-eval *s03-hold-age-expressions* env) (list age)))
    (s260-binding-agrees-p (list (cons *s03-hold-age-source-key* age))
      (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        4vec-fix 4vec-p (:e svex-kind) (:e svar-p) (:e svar-fix) car-cons cdr-cons cons-equal
                                        binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-specializing-hold-enables-to-the-checked-age-projection-denotes-the-rebound-clock
  (equal (svexlist-eval (s03-specialize-logit-operands xs binds) env)
         (svexlist-eval xs (append (svex-alist-eval binds env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-hold-zero-enable-list-returns-that-list
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0)
           :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-every-fast-hold-age-is-an-integer
  (implies (member-equal age '(3 4 5 6)) (integerp age))))

(defthmd s03-the-measured-fast-hold-clock-keeps-every-core-work-enable-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal age '(3 4 5 6))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (equal (s03-measured-paths *s03-parked-core-observed-gate-paths* pre)
             *s03-parked-observer-gate-zeroes*)))
  :hints (("Goal"
           :use (s03-all-observed-hold-enables-use-the-cropped-age
                 s03-the-compiled-enables-are-all-zero-at-every-fast-hold-age
                 s03-an-observed-hold-age-binds-the-specialized-environment
                 s03-every-fast-hold-age-is-an-integer
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-hold-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-parked-core-observed-gate-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-hold-enable-expressions*)
                            (ys (s03-specialize-logit-operands *s03-hold-enable-expressions*
                                  *s03-hold-evaluated-age-binding*)))
                 (:instance s03-specializing-hold-enables-to-the-checked-age-projection-denotes-the-rebound-clock
                            (xs *s03-hold-enable-expressions*) (binds *s03-hold-evaluated-age-binding*))
                 (:instance s260-specialized-expressions-denote (xs *s03-hold-enable-expressions*)
                            (bindings (list (cons *s03-hold-age-source-key* age)))
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-hold-enable-expressions*
                                  (list (cons *s03-hold-age-source-key* age))))
                            (ys *s03-parked-observer-gate-zeroes*)
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env)))
                 (:instance s03-evaluating-the-hold-zero-enable-list-returns-that-list
                            (count (len *s03-parked-core-observed-gate-paths*))
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

;; An operation can issue at age two. Its memory ports still have no
;; observed access. The service tape write retains its separate guard.
(defconst *s03-issue-memory-enable-paths*
  (remove-equal '("core" . "issue") *s03-parked-core-observed-gate-paths*))
(defconst *s03-issue-disabled-memory-enables* (repeat (len *s03-issue-memory-enable-paths*) 0))
(local (defconst *s03-issue-memory-enable-expressions*
  (s03-work-low-equations *s03-issue-memory-enable-paths*)))

(local (defthmd s03-issue-memory-enables-use-the-cropped-age
  (s03-core-probe-miters-pass-p
   *s03-issue-memory-enable-expressions*
   (s03-specialize-logit-operands *s03-issue-memory-enable-expressions* *s03-hold-evaluated-age-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-memory-enables-are-all-zero-at-issue
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-issue-memory-enable-expressions*
                                (list (cons *s03-hold-age-source-key* 2)))
   *s03-issue-disabled-memory-enables*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-measured-issue-clock-keeps-every-core-memory-enable-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-measured-paths *s03-hold-age-paths* pre) '(2))
      (equal (s03-measured-paths *s03-issue-memory-enable-paths* pre)
             *s03-issue-disabled-memory-enables*)))
  :hints (("Goal"
           :use (s03-issue-memory-enables-use-the-cropped-age
                 s03-the-compiled-memory-enables-are-all-zero-at-issue
                 (:instance s03-an-observed-hold-age-binds-the-specialized-environment (age 2))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-hold-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-issue-memory-enable-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-issue-memory-enable-expressions*)
                            (ys (s03-specialize-logit-operands *s03-issue-memory-enable-expressions*
                                  *s03-hold-evaluated-age-binding*)))
                 (:instance s03-specializing-hold-enables-to-the-checked-age-projection-denotes-the-rebound-clock
                            (xs *s03-issue-memory-enable-expressions*) (binds *s03-hold-evaluated-age-binding*))
                 (:instance s260-specialized-expressions-denote (xs *s03-issue-memory-enable-expressions*)
                            (bindings (list (cons *s03-hold-age-source-key* 2)))
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-issue-memory-enable-expressions*
                                  (list (cons *s03-hold-age-source-key* 2))))
                            (ys *s03-issue-disabled-memory-enables*)
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env)))
                 (:instance s03-evaluating-the-hold-zero-enable-list-returns-that-list
                            (count (len *s03-issue-memory-enable-paths*))
                            (env (append (svex-alist-eval *s03-hold-evaluated-age-binding* env) env))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
