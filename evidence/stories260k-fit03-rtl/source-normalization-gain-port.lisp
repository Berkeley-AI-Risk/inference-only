(in-package "SV")
(include-book "source-head-weight-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-gain-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-gain-fetch-pc-binding* (list (cons *s03-core-saved-pc-key* 94)))
(defconst *s03-gain-fetch-local-terms*
  (s03-specialize-logit-operands *s03-weight-address-control-equations* '(("pc" . 94))))
(defconst *s03-gain-fetch-bound-terms*
  (s03-pre-probe-cut-expressions *s03-weight-address-control-inputs* *s03-weight-address-control-input-paths*
                                 *s03-gain-fetch-local-terms*))

(local (defthmd s03-physical-gain-fetch-wiring-matches-the-decoder-at-pc-94
  (and (s03-core-probe-miters-pass-p *s03-weight-address-controls-low*
         (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-crop-core-arg-pc-binding*))
       (s03-core-probe-miters-pass-p
         (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-gain-fetch-pc-binding*)
         *s03-gain-fetch-bound-terms*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-specialized-gain-fetch-expression-evaluates-in-the-overridden-environment
  (equal (svexlist-eval (s03-specialize-logit-operands equations bindings) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-pc-94-has-the-same-cropped-and-specialized-binding
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 94)
    (equal (svex-alist-eval *s03-crop-core-arg-pc-binding* env)
           (svex-alist-eval *s03-gain-fetch-pc-binding* env)))
  :hints (("Goal"
           :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-gain-fetch-address-is-physically-bound-at-the-measured-pc-94
  (implies (equal (svex-eval *s03-output-core-pc-is-cropped* env) 94)
    (equal (svexlist-eval *s03-weight-address-controls-low* env)
           (svexlist-eval *s03-gain-fetch-bound-terms* env)))
  :hints (("Goal"
           :use (s03-physical-gain-fetch-wiring-matches-the-decoder-at-pc-94
                 s03-a-measured-pc-94-has-the-same-cropped-and-specialized-binding
                 (:instance s03-core-probe-miters-denote
                            (xs *s03-weight-address-controls-low*)
                            (ys (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-crop-core-arg-pc-binding*)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-specialize-logit-operands *s03-weight-address-controls-low* *s03-gain-fetch-pc-binding*))
                            (ys *s03-gain-fetch-bound-terms*))
                 (:instance s03-a-specialized-gain-fetch-expression-evaluates-in-the-overridden-environment
                            (equations *s03-weight-address-controls-low*) (bindings *s03-crop-core-arg-pc-binding*))
                 (:instance s03-a-specialized-gain-fetch-expression-evaluates-in-the-overridden-environment
                            (equations *s03-weight-address-controls-low*) (bindings *s03-gain-fetch-pc-binding*)))
           :in-theory (theory 'minimal-theory)))))

(local (fgl::def-fgl-thm s03-the-final-region-weight-decoder-reads-the-gain-at-the-current-lane
  (implies (unsigned-byte-p 6 lane)
    (equal (svexlist-eval *s03-gain-fetch-local-terms*
                         (pairlis$ *s03-weight-address-control-inputs* (list 94 0 lane column 0 1 token)))
           (list 1 (+ 259968 lane))))
  :rule-classes nil))

(local (defthmd s03-the-gain-address-cut-evaluates-with-the-measured-inputs
  (implies (and (svarlist-p locals) (equal (len locals) (len (s03-work-low-equations paths))))
    (equal (svexlist-eval (s03-pre-probe-cut-expressions locals paths expressions) env)
           (svexlist-eval expressions (pairlis$ locals (svexlist-eval (s03-work-low-equations paths) env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys locals) (vals (s03-work-low-equations paths))))
           :in-theory (union-theories '(s03-pre-probe-cut-expressions return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-final-region-weight-fetch-selects-the-archived-lane-address
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths *s03-weight-address-control-input-paths* pre)
                         (list 94 0 lane column 0 1 token)))
      (equal (s03-measured-paths *s03-weight-address-control-paths* pre) (list 1 (+ 259968 lane)))))
  :hints (("Goal"
           :use (s03-the-gain-fetch-address-is-physically-bound-at-the-measured-pc-94
                 s03-the-final-region-weight-decoder-reads-the-gain-at-the-current-lane
                 (:instance s03-the-gain-address-cut-evaluates-with-the-measured-inputs
                            (locals *s03-weight-address-control-inputs*) (paths *s03-weight-address-control-input-paths*)
                            (expressions *s03-gain-fetch-local-terms*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-weight-address-control-input-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-weight-address-control-paths*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-pre-probe-cut-expressions)
                                        (:e s03-known-measured-paths-p) (:e len) (:e svarlist-p)
                                        svexlist-eval-of-cons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-configured-final-normalization-gain-fetch-latches-the-trained-reference-coefficient
  (b* (((mv & pre post) (s03-trained-work-edge prior pins)))
    (implies (and (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths *s03-weight-address-control-input-paths* pre)
                         (list 94 0 lane column 0 1 token)))
      (equal (s03-measured-paths '(("core" . "weight_q")) post)
             (list (loghead 10 (acl2::tp-read (list :rom :final 0 0 lane) ram (acl2::stories260k-fixed-rom) tape))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-configured-weight-port-clocks-the-trained-coefficient-from-every-legal-address
                 stories260k-fit03-every-released-final-normalization-gain-word-matches-the-trained-reference-lane
                 (:instance s03-a-measured-final-region-weight-fetch-selects-the-archived-lane-address
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-measured-paths unsigned-byte-p integer-range-p natp
                                        (:e expt) (:e svar) (:e <) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
