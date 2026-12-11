(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-logit-operand-register-paths*
  '(("core" . "pc") ("core" . "logit_q") ("core" . "weight_q") ("core" . "n_q")))
(defconst *s03-logit-arg-paths*
  '(("core" . "arg0") ("core" . "arg1") ("core" . "arg2")))

(defconst *s03-logit-operands-low*
  (s03-work-low-equations *s03-logit-operand-register-paths*))
(defconst *s03-logit-args-low*
  (s03-work-low-equations *s03-logit-arg-paths*))
(defconst *s03-expected-logit-arg-words*
  '((concat 64 (signx 40 "logit_q") 0)
    (concat 64 (signx 10 "weight_q") 0)
    (concat 64 (signx 16 "n_q") 0)))
(defconst *s03-expected-logit-arg-equations*
  (s03-pre-probe-cut-expressions
   '("pc" "logit_q" "weight_q" "n_q") *s03-logit-operand-register-paths* *s03-expected-logit-arg-words*))

(defconst *s03-core-saved-pc-key* (make-svar :name '("core" . "pc") :delay 1))
(defconst *s03-output-core-pc-is-cropped* (car *s03-logit-operands-low*))
(defconst *s03-crop-core-arg-pc-binding*
  (list (cons *s03-core-saved-pc-key* *s03-output-core-pc-is-cropped*)))
(defconst *s03-known-head-arg-pc-binding* (list (cons *s03-core-saved-pc-key* 99)))

(defun s03-specialize-logit-operands (equations bindings)
  (with-fast-alist bindings
    (svexlist-rewrite-top (svexlist-compose equations bindings))))

(local (defthmd s03-arguments-use-only-the-declared-bits-of-the-saved-program-counter
  (s03-core-probe-miters-pass-p *s03-logit-args-low*
    (s03-specialize-logit-operands *s03-logit-args-low* *s03-crop-core-arg-pc-binding*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s03-core-probe-miters-pass-p))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-specialized-source-logit-mac-arguments-agree-with-the-saved-data
  (s03-core-probe-miters-pass-p
    (s03-specialize-logit-operands *s03-logit-args-low* *s03-known-head-arg-pc-binding*)
    *s03-expected-logit-arg-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s03-core-probe-miters-pass-p))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-logit-mac-specialization-denotes-its-source-substitution
  (equal (svexlist-eval (s03-specialize-logit-operands equations bindings) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-known-pc-bindings-agree-when-the-cropped-program-counter-is-99
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 99)
    (equal (svex-alist-eval *s03-crop-core-arg-pc-binding* env)
           (svex-alist-eval *s03-known-head-arg-pc-binding* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                       (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-source-logit-mac-operand-equations-match-under-the-measured-pc
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 99)
    (equal (svexlist-eval *s03-logit-args-low* env)
           (svexlist-eval *s03-expected-logit-arg-equations* env)))
  :hints (("Goal"
           :use (s03-arguments-use-only-the-declared-bits-of-the-saved-program-counter
                 s03-the-specialized-source-logit-mac-arguments-agree-with-the-saved-data
                 s03-known-pc-bindings-agree-when-the-cropped-program-counter-is-99
                 (:instance s03-core-probe-miters-denote
                            (xs *s03-logit-args-low*)
                            (ys (s03-specialize-logit-operands *s03-logit-args-low* *s03-crop-core-arg-pc-binding*)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-specialize-logit-operands *s03-logit-args-low* *s03-known-head-arg-pc-binding*))
                            (ys *s03-expected-logit-arg-equations*))
                 (:instance s03-logit-mac-specialization-denotes-its-source-substitution
                            (equations *s03-logit-args-low*) (bindings *s03-crop-core-arg-pc-binding*))
                 (:instance s03-logit-mac-specialization-denotes-its-source-substitution
                            (equations *s03-logit-args-low*) (bindings *s03-known-head-arg-pc-binding*)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-logit-operand-cut-denotes-its-substitution
  (implies (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations paths))))
    (equal (svexlist-eval (s03-pre-probe-cut-expressions locals paths xs) env)
           (svexlist-eval xs (pairlis$ locals (svexlist-eval (s03-work-low-equations paths) env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys locals) (vals (s03-work-low-equations paths))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-logit-mac-reads-its-saved-dot-coefficient-and-activation
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (regs (s03-measured-paths *s03-logit-operand-register-paths* pre)))
    (implies (equal (car regs) 99)
      (equal (s03-measured-paths *s03-logit-arg-paths* pre)
             (svexlist-eval *s03-expected-logit-arg-words*
                            (pairlis$ '("pc" "logit_q" "weight_q" "n_q") regs)))))
  :hints (("Goal"
           :use (s03-source-logit-mac-operand-equations-match-under-the-measured-pc
                 (:instance s03-logit-operand-cut-denotes-its-substitution
                            (locals '("pc" "logit_q" "weight_q" "n_q"))
                            (paths *s03-logit-operand-register-paths*) (xs *s03-expected-logit-arg-words*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-logit-operand-register-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-logit-arg-paths*)))
           :in-theory (union-theories '((:e car) (:e len) (:e svarlist-p)
                                       (:e s03-work-low-equations) (:e s03-pre-probe-cut-expressions)
                                       (:e s03-known-measured-paths-p) svexlist-eval-of-cons car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
