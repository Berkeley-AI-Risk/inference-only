(in-package "SV")
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-logit-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-weight-address-control-inputs* '("pc" "age" "ii" "jj" "ell" "live" "token_operand"))
(defconst *s03-weight-address-control-input-paths* (s260-child-paths '("core") *s03-weight-address-control-inputs*))
(defconst *s03-weight-address-control-paths* '(("core" . "weight_read") ("core" . "weight_addr")))

(defun s03-extract-head-weight-address-control-terms (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers & state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       (outputs '("weight_addr" "weight_read"))
       (addresses '("weight_base" "weight_row" "weight_col"))
       (zero-extended-coordinates '("weight_ii" "weight_jj"))
       ((unless (subsetp-equal (append outputs addresses zero-extended-coordinates) (svex-alist-keys drivers)))
        (mv :missing-weight-address-component nil state moddb aliases))
       ((with-fast drivers))
       (address-drivers (svex-alist-extract addresses drivers))
       (coordinate-drivers (svex-alist-extract zero-extended-coordinates drivers))
       ((with-fast address-drivers))
       ((with-fast coordinate-drivers))
       (terms (svexlist-rewrite-top
               (svexlist-compose
                (svexlist-compose
                 (strip-cdrs (svex-alist-extract '("weight_read" "weight_addr") drivers))
                 address-drivers)
                coordinate-drivers)))
       ((unless (subsetp-equal (svexlist-vars terms) *s03-weight-address-control-inputs*))
        (mv (list :unexpected-weight-address-inputs (svexlist-vars terms)) nil state moddb aliases)))
    (mv nil terms state moddb aliases)))

(defun s03-head-weight-address-control-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err terms state moddb)
      (with-local-stobj aliases
        (mv-let (err terms state moddb aliases)
          (s03-extract-head-weight-address-control-terms state moddb aliases)
          (mv err terms state moddb)))
      (if err (er soft 's03-head-weight-address-control-event "Could not prepare the trained weight address: ~x0" err)
        (value (list 'defconst '*s03-weight-address-control-equations* (kwote terms)))))))

(make-event (s03-head-weight-address-control-event state))

(defconst *s03-weight-address-controls-low*
  (s03-work-low-equations *s03-weight-address-control-paths*))
(defconst *s03-weight-address-head-input-probes*
  (s03-work-low-equations *s03-weight-address-control-input-paths*))
(defconst *s03-tied-weight-address-local-terms*
  (s03-specialize-logit-operands *s03-weight-address-control-equations* '(("pc" . 99))))
(defconst *s03-tied-weight-address-physical-terms*
  (s03-pre-probe-cut-expressions *s03-weight-address-control-inputs* *s03-weight-address-control-input-paths*
                                 *s03-tied-weight-address-local-terms*))

(local (defthmd s03-actual-weight-address-uses-only-declared-program-counter-bits
  (s03-core-probe-miters-pass-p *s03-weight-address-controls-low*
    (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-crop-core-arg-pc-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-pc99-weight-clock-reads-the-extracted-measured-address
  (s03-core-probe-miters-pass-p
    (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-known-head-arg-pc-binding*)
    *s03-tied-weight-address-physical-terms*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(fgl::def-fgl-thm s03-tied-weight-fetch-index-is-64-times-vocabulary-row-plus-column
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (bitp live))
    (equal (svexlist-eval *s03-tied-weight-address-local-terms*
                         (pairlis$ *s03-weight-address-control-inputs* (list 99 age row column len-layer live token)))
           (list (if (and (equal live 1) (equal age 0)) 1 0) (+ (* 64 row) column))))
  :rule-classes nil)

(local (defthmd s03-source-weight-program-counter-substitution-denotes-its-bindings
  (equal (svexlist-eval (s03-specialize-logit-operands equations bindings) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-cropped-weight-pc-and-explicit-tied-logit-pc-evaluate-the-same
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 99)
    (equal (svex-alist-eval *s03-crop-core-arg-pc-binding* env)
           (svex-alist-eval *s03-known-head-arg-pc-binding* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                       (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-pc99-source-weight-terms-are-the-bound-local-address
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 99)
    (equal (svexlist-eval *s03-weight-address-controls-low* env)
           (svexlist-eval *s03-tied-weight-address-physical-terms* env)))
  :hints (("Goal"
           :use (s03-actual-weight-address-uses-only-declared-program-counter-bits
                 s03-pc99-weight-clock-reads-the-extracted-measured-address
                 s03-cropped-weight-pc-and-explicit-tied-logit-pc-evaluate-the-same
                 (:instance s03-core-probe-miters-denote
                            (xs *s03-weight-address-controls-low*)
                            (ys (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-crop-core-arg-pc-binding*)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-known-head-arg-pc-binding*))
                            (ys *s03-tied-weight-address-physical-terms*))
                 (:instance s03-source-weight-program-counter-substitution-denotes-its-bindings
                            (equations *s03-weight-address-controls-low*) (bindings *s03-crop-core-arg-pc-binding*))
                 (:instance s03-source-weight-program-counter-substitution-denotes-its-bindings
                            (equations *s03-weight-address-controls-low*) (bindings *s03-known-head-arg-pc-binding*)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-tied-weight-address-cut-evaluates-with-measured-inputs
  (implies (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations paths))))
    (equal (svexlist-eval (s03-pre-probe-cut-expressions locals paths xs) env)
           (svexlist-eval xs (pairlis$ locals (svexlist-eval (s03-work-low-equations paths) env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys locals) (vals (s03-work-low-equations paths))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-measured-tied-logit-weight-fetch-uses-the-vocabulary-row-and-activation-column
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (bitp live)
                  (equal (s03-measured-paths *s03-weight-address-control-input-paths* pre)
                         (list 99 age row column len-layer live token)))
      (equal (s03-measured-paths *s03-weight-address-control-paths* pre)
             (list (if (and (equal live 1) (equal age 0)) 1 0) (+ (* 64 row) column)))))
  :hints (("Goal"
           :use (s03-the-pc99-source-weight-terms-are-the-bound-local-address
                 s03-tied-weight-fetch-index-is-64-times-vocabulary-row-plus-column
                 (:instance s03-the-tied-weight-address-cut-evaluates-with-measured-inputs
                            (locals *s03-weight-address-control-inputs*) (paths *s03-weight-address-control-input-paths*)
                            (xs *s03-tied-weight-address-local-terms*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-weight-address-control-input-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-weight-address-control-paths*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-pre-probe-cut-expressions)
                                       (:e s03-known-measured-paths-p) (:e len) (:e svarlist-p)
                                       svexlist-eval-of-cons car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
