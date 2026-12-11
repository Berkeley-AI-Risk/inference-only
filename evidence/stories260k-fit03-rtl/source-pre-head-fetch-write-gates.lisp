(in-package "SV")
(include-book "source-pre-head-hold-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(defun s03-local-bank-write-enable-paths (banks)
  (if (endp banks) nil
    (b* (((list bank & write stored &) (car banks))
         (rest (s03-local-bank-write-enable-paths (cdr banks))))
      (cond ((member-eq bank '(:kc :vc)) rest)
            (stored (cons '("core" . "store") rest))
            (t (cons (cons "core" write) rest))))))

; Every core write uses a local strobe or one of the four packed K/V halves.
; The service tape has a distinct write port.
(defconst *s03-direct-fetch-write-paths*
  (remove-duplicates-equal
   (append (s03-local-bank-write-enable-paths *s14-model-banks*)
           (s260-all-bank-ports '("CEA")))))

(local (defconst *s03-direct-fetch-age-equations* (s03-work-low-equations *s03-hold-age-paths*)))
(local (defconst *s03-direct-fetch-age-key* (make-svar :name '("core" . "age") :delay 1)))
(local (defconst *s03-direct-fetch-age-projection*
  (list (cons *s03-direct-fetch-age-key* (car *s03-direct-fetch-age-equations*)))))
(local (defconst *s03-direct-fetch-zero-age* (list (cons *s03-direct-fetch-age-key* 0))))
(local (defconst *s03-direct-fetch-write-equations* (s03-work-low-equations *s03-direct-fetch-write-paths*)))
(local (defconst *s03-direct-fetch-write-zeroes* (repeat (len *s03-direct-fetch-write-paths*) 0)))

(local (defthmd s03-the-physical-write-equations-use-the-observed-cropped-fetch-age
  (s03-core-probe-miters-pass-p *s03-direct-fetch-write-equations*
    (s03-specialize-logit-operands *s03-direct-fetch-write-equations* *s03-direct-fetch-age-projection*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-at-zero-age-the-compiled-write-gates-specialize-to-zero
  (s03-four-state-list-equal-p
   (s260-specialize-expressions *s03-direct-fetch-write-equations* *s03-direct-fetch-zero-age*)
   *s03-direct-fetch-write-zeroes*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-zero-measured-fetch-age-binds-the-rebound-write-environment
  (implies (equal (svexlist-eval *s03-direct-fetch-age-equations* env) '(0))
    (s260-binding-agrees-p *s03-direct-fetch-zero-age*
      (append (svex-alist-eval *s03-direct-fetch-age-projection* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        4vec-fix 4vec-p (:e svex-kind) (:e svar-p) (:e svar-fix)
                                        car-cons cdr-cons cons-equal binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-fetch-write-equation-substitution-denotes-the-extended-environment
  (equal (svexlist-eval (s03-specialize-logit-operands equations bindings) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-fetch-write-zero-vector-preserves-it
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0) :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-the-measured-fetch-clock-keeps-the-core-write-ports-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-measured-paths *s03-hold-age-paths* pre) '(0))
      (equal (s03-measured-paths *s03-direct-fetch-write-paths* pre) *s03-direct-fetch-write-zeroes*)))
  :hints (("Goal"
           :use (s03-the-physical-write-equations-use-the-observed-cropped-fetch-age
                 s03-at-zero-age-the-compiled-write-gates-specialize-to-zero
                 s03-a-zero-measured-fetch-age-binds-the-rebound-write-environment
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-hold-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-direct-fetch-write-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-direct-fetch-write-equations*)
                            (ys (s03-specialize-logit-operands *s03-direct-fetch-write-equations*
                                                              *s03-direct-fetch-age-projection*)))
                 (:instance s03-the-fetch-write-equation-substitution-denotes-the-extended-environment
                            (equations *s03-direct-fetch-write-equations*) (bindings *s03-direct-fetch-age-projection*))
                 (:instance s260-specialized-expressions-denote (xs *s03-direct-fetch-write-equations*)
                            (bindings *s03-direct-fetch-zero-age*)
                            (env (append (svex-alist-eval *s03-direct-fetch-age-projection* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-direct-fetch-write-equations* *s03-direct-fetch-zero-age*))
                            (ys *s03-direct-fetch-write-zeroes*)
                            (env (append (svex-alist-eval *s03-direct-fetch-age-projection* env) env)))
                 (:instance s03-evaluating-the-fetch-write-zero-vector-preserves-it
                            (count (len *s03-direct-fetch-write-paths*))
                            (env (append (svex-alist-eval *s03-direct-fetch-age-projection* env) env))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-core-observer-extension-preserves-an-unshadowed-write-projection
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-no-extra-observer-equation-shadows-a-direct-fetch-write-gate
  (not (intersectp-equal (s03-output-keys *s03-direct-fetch-write-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-direct-fetch-observer-has-zero-core-memory-write-enables
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s03-measured-paths *s03-hold-age-paths* pre) '(0))
      (s03-all-observed-pins-zero-p *s03-direct-fetch-write-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-measured-fetch-clock-keeps-the-core-write-ports-low
                 s03-no-extra-observer-equation-shadows-a-direct-fetch-write-gate
                 (:instance s03-core-observer-extension-preserves-an-unshadowed-write-projection
                            (paths *s03-direct-fetch-write-paths*) (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-direct-fetch-write-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
