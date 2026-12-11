(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-logit-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "std/lists/repeat" :dir :system)
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

;; A wait clock can read an indexed weight or exponential lookup. The tape
;; write belongs to the service. Check every other observed work enable.
(defconst *s03-wait-ordinary-enable-paths*
  (set-difference-equal *s03-parked-core-observed-gate-paths*
                        '(("core" . "weight_read")
                          ("core" "exponential" . "request_valid_i"))))

(local (defconst *s03-wait-ordinary-enable-expressions*
  (s03-work-low-equations *s03-wait-ordinary-enable-paths*)))
(defconst *s03-wait-age-paths* '(("core" . "age")))
(local (defconst *s03-wait-age-expressions* (s03-work-low-equations *s03-wait-age-paths*)))
(local (defconst *s03-wait-age-source-key* (make-svar :name '("core" . "age") :delay 1)))
(local (defconst *s03-wait-evaluated-age-binding*
  (list (cons *s03-wait-age-source-key* (car *s03-wait-age-expressions*)))))
(local (defconst *s03-wait-constant-age-binding* (list (cons *s03-wait-age-source-key* 1))))
(defconst *s03-wait-disabled-enables* (repeat (len *s03-wait-ordinary-enable-paths*) 0))

(local (defthmd s03-all-observed-wait-ordinary-enables-use-the-cropped-age
  (s03-core-probe-miters-pass-p
   *s03-wait-ordinary-enable-expressions*
   (s03-specialize-logit-operands *s03-wait-ordinary-enable-expressions* *s03-wait-evaluated-age-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-ordinary-enables-are-all-zero-at-the-wait-age
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-wait-ordinary-enable-expressions* *s03-wait-constant-age-binding*)
   *s03-wait-disabled-enables*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-observed-wait-age-binds-the-specialized-environment
  (implies (equal (svexlist-eval *s03-wait-age-expressions* env) '(1))
    (s260-binding-agrees-p *s03-wait-constant-age-binding*
      (append (svex-alist-eval *s03-wait-evaluated-age-binding* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        (:e svex-kind) (:e svar-p) (:e svar-fix) (:e 4vec-fix) car-cons cdr-cons cons-equal
                                        binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-specializing-work-enables-to-the-checked-age-projection-denotes-the-rebound-clock
  (equal (svexlist-eval (s03-specialize-logit-operands xs binds) env)
         (svexlist-eval xs (append (svex-alist-eval binds env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-a-zero-enable-list-returns-that-list
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0)
           :in-theory (enable repeat svexlist-eval)))))

(defthmd s03-the-measured-age-one-clock-keeps-every-ordinary-work-enable-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-measured-paths *s03-wait-age-paths* pre) '(1))
      (equal (s03-measured-paths *s03-wait-ordinary-enable-paths* pre)
             *s03-wait-disabled-enables*)))
  :hints (("Goal"
           :use (s03-all-observed-wait-ordinary-enables-use-the-cropped-age
                 s03-the-compiled-ordinary-enables-are-all-zero-at-the-wait-age
                 s03-an-observed-wait-age-binds-the-specialized-environment
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-wait-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-wait-ordinary-enable-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-wait-ordinary-enable-expressions*)
                            (ys (s03-specialize-logit-operands *s03-wait-ordinary-enable-expressions*
                                  *s03-wait-evaluated-age-binding*)))
                 (:instance s03-specializing-work-enables-to-the-checked-age-projection-denotes-the-rebound-clock
                            (xs *s03-wait-ordinary-enable-expressions*) (binds *s03-wait-evaluated-age-binding*))
                 (:instance s260-specialized-expressions-denote (xs *s03-wait-ordinary-enable-expressions*)
                            (bindings *s03-wait-constant-age-binding*)
                            (env (append (svex-alist-eval *s03-wait-evaluated-age-binding* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-wait-ordinary-enable-expressions*
                                  *s03-wait-constant-age-binding*))
                            (ys *s03-wait-disabled-enables*)
                            (env (append (svex-alist-eval *s03-wait-evaluated-age-binding* env) env)))
                 (:instance s03-evaluating-a-zero-enable-list-returns-that-list
                            (count (len *s03-wait-ordinary-enable-paths*))
                            (env (append (svex-alist-eval *s03-wait-evaluated-age-binding* env) env))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
