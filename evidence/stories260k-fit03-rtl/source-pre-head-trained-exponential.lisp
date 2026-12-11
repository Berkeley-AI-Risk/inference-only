(in-package "SV")
(include-book "source-pre-head-exponential-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-exponential-control-child-paths*
  '(("core" "exponential" . "index_i") ("core" "exponential" . "rst_n") ("core" "exponential" . "clear_i")))
(defconst *s03-exponential-control-parent-paths*
  '(("core" . "exp_index") ("core" . "rst_n") ("core" . "cancel")))
(defconst *s03-exponential-fixed-paths*
  '(("core" "exponential" . "value_mem") ("core" "exponential" . "endpoint_value")))
(defconst *s03-exponential-fixed-keys* (s03-output-keys *s03-exponential-fixed-paths*))

(local (defun s03-project-exponential-control-words (words)
  (list (nth 1 words) (nth 2 words) (nth 3 words))))

(local (defthmd s03-the-compiled-exponential-child-control-aliases-agree-with-the-physical-parent
  (s260-rom-equivalent-p 64 t (s03-exponential-pre-equations *s03-exponential-control-child-paths*)
                         (s03-work-low-equations *s03-exponential-control-parent-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-rom-equivalent-p) (:e s03-exponential-pre-equations)
                                        (:e s03-work-low-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-child-control-formulas-are-the-selected-input-rows
  (s260-rom-equivalent-p 64 t (s03-exponential-pre-equations *s03-exponential-control-child-paths*)
                         (s03-project-exponential-control-words (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-exponential-pre-equations) (:e s03-project-exponential-control-words)
                                        (:e s260-rom-equivalent-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-measured-clock-has-its-full-input-vector
  (equal (len (s03-exponential-pre-equations *s03-physical-exp-input-paths*)) 11)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-exponential-pre-equations) (:e len)) (theory 'minimal-theory))))))

(local (defthmd s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
  (implies (and (natp i) (< i (len forms)))
    (equal (nth i (svexlist-eval forms env)) (svex-eval (nth i forms) env)))
  :hints (("Goal" :induct (nth i forms) :in-theory (enable svexlist-eval nth)))))

(local (defthmd s03-the-observed-exponential-index-release-and-clear-are-the-measured-core-contacts
  (b* ((words (s03-physical-exp-input-values env))
       (pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-project-exponential-control-words words)
           (s03-measured-paths *s03-exponential-control-parent-paths* pre)))
  :hints (("Goal"
           :use (s03-the-compiled-exponential-child-control-aliases-agree-with-the-physical-parent
                 s03-the-exponential-child-control-formulas-are-the-selected-input-rows
                 s03-the-exponential-measured-clock-has-its-full-input-vector
                 (:instance s260-rom-equivalent-denotes (depth 64) (listp t)
                            (a (s03-exponential-pre-equations *s03-exponential-control-child-paths*))
                            (b (s03-work-low-equations *s03-exponential-control-parent-paths*)))
                 (:instance s260-rom-equivalent-denotes (depth 64) (listp t)
                            (a (s03-exponential-pre-equations *s03-exponential-control-child-paths*))
                            (b (s03-project-exponential-control-words
                                 (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-exponential-control-parent-paths*))
                 (:instance s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*)) (i 1))
                 (:instance s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*)) (i 2))
                 (:instance s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*)) (i 3)))
           :in-theory (union-theories '(s03-physical-exp-input-values s03-project-exponential-control-words
                                        (:e s03-known-measured-paths-p) (:e <) (:e natp)
                                        svexlist-eval-of-cons svexlist-eval-nil)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defund s03-fixed-exponential-input-expressions ()
  (s03-exponential-pre-equations *s03-exponential-fixed-paths*)))

(local (defthmd s03-the-compiled-exponential-fixed-input-probes-have-only-the-two-rom-bindings
  (and (equal (s03-fixed-exponential-input-expressions)
              (list (nth 4 (s03-exponential-pre-equations *s03-physical-exp-input-paths*))
                    (nth 5 (s03-exponential-pre-equations *s03-physical-exp-input-paths*))))
       (subsetp-equal (svarlist-fix (svexlist-vars (s03-fixed-exponential-input-expressions)))
                      (svarlist-fix *s03-exponential-fixed-keys*))
       (subsetp-equal *s03-exponential-fixed-keys* *s03-common-config-keys*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-fixed-exponential-input-expressions) (:e s03-exponential-pre-equations)
                                        (:e svarlist-fix) (:e svexlist-vars) (:e cons) (:e nth) (:e subsetp-equal) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defund s03-configured-exponential-word-environment ()
  (svex-env-extract *s03-exponential-fixed-keys* (s260-source-configuration))))

(local (defthmd s03-evaluating-the-physical-rom-probes-on-the-pinned-configuration-selects-both-trained-images
  (equal (svexlist-eval (s03-fixed-exponential-input-expressions) (s03-configured-exponential-word-environment))
         (list (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration))
               (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svexlist-eval) (:e s03-fixed-exponential-input-expressions)
                                        (:e s03-configured-exponential-word-environment) (:e s260-source-configuration)
                                        (:e s260-pin) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-trained-exponential-clock-environment-owes-its-rom-bindings-to-the-pinned-configuration
  (let ((env (s03-source-edge-environment prior pins (s260-source-configuration))))
    (svex-envs-agree *s03-exponential-fixed-keys* env (s03-configured-exponential-word-environment)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-edge-environment s03-source-config
                                        s03-configured-exponential-word-environment
                                        svex-envs-agree svex-env-lookup-of-append svex-env-boundp-of-append
                                        svex-env-lookup-of-cons-split svex-env-lookup-of-svex-env-extract
                                        svex-env-boundp-of-svex-env-extract acons car-cons cdr-cons binary-append
                                        (:e svar-fix) (:e svarlist-fix) (:e member-equal) (:e equal) (:e atom))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-trained-exponential-lookup-receives-the-two-pinned-rom-values
  (let* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
         (inputs (s03-physical-exp-input-values env)))
    (and (equal (nth 4 inputs) (s260-pin '("core" "exponential" . "value_mem") (s260-source-configuration)))
         (equal (nth 5 inputs) (s260-pin '("core" "exponential" . "endpoint_value") (s260-source-configuration)))))
  :hints (("Goal"
           :use (s03-the-exponential-measured-clock-has-its-full-input-vector
                 s03-the-compiled-exponential-fixed-input-probes-have-only-the-two-rom-bindings
                 s03-the-trained-exponential-clock-environment-owes-its-rom-bindings-to-the-pinned-configuration
                 s03-evaluating-the-physical-rom-probes-on-the-pinned-configuration-selects-both-trained-images
                 (:instance svex-envs-agree-when-subset (vars *s03-exponential-fixed-keys*)
                            (vars2 (svexlist-vars (s03-fixed-exponential-input-expressions)))
                            (x (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (y (s03-configured-exponential-word-environment)))
                 (:instance svexlist-eval-when-envs-agree (x (s03-fixed-exponential-input-expressions))
                            (env1 (s03-source-edge-environment prior pins (s260-source-configuration)))
                            (env2 (s03-configured-exponential-word-environment)))
                 (:instance s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))) (i 4))
                 (:instance s03-a-selected-exponential-input-is-the-evaluation-of-the-selected-probe
                            (forms (s03-exponential-pre-equations *s03-physical-exp-input-paths*))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))) (i 5)))
           :in-theory (union-theories '(s03-physical-exp-input-values (:e svarlist-fix)
                                        svexlist-eval-of-cons svexlist-eval-nil cons-equal (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-exponential-input-bindings-use-only-the-eleven-measured-words
  (equal (pairlis$ *s260-exp-names* words)
         (pairlis$ *s260-exp-names*
                   (list (nth 0 words) (nth 1 words) (nth 2 words) (nth 3 words)
                         (nth 4 words) (nth 5 words) (nth 6 words) (nth 7 words)
                         (nth 8 words) (nth 9 words) (nth 10 words))))
  :hints (("Goal" :in-theory (enable pairlis$ nth)))))

(defthm stories260k-fit03-an-enabled-released-exponential-clock-returns-the-trained-value-at-the-clamped-operand
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (words (s03-physical-exp-input-values env))
       (operand (s03-head-contact "arg0" pre)))
    (implies (and (equal (nth 0 words) 1) (unsigned-byte-p 64 operand)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) post)
             (list 1 (nth (s03-exp-index-of-signed-word operand) (s260-trained-rom-words :exp)) 0))))
  :hints (("Goal"
           :use (s03-the-measured-trained-exponential-lookup-receives-the-two-pinned-rom-values
                 (:instance s03-the-observed-exponential-index-release-and-clear-are-the-measured-core-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-the-physical-exponential-index-is-the-fitted-clamp-of-the-measured-signed-operand
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-the-physical-exponential-response-observes-the-checked-lookup-at-the-measured-clock-inputs
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-exponential-input-bindings-use-only-the-eleven-measured-words
                            (words (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))
                 (:instance s260-enabled-exp-equations-return-the-trained-value
                            (idx (s03-exp-index-of-signed-word (s03-head-contact "arg0"
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (oldend (nth 6 (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (valid (nth 7 (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (index-fault (nth 8 (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (sticky (nth 9 (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (low (nth 10 (s03-physical-exp-input-values (s03-source-edge-environment prior pins (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-project-exponential-control-words s03-exp-response-and-sticky-range
                                        s260-exp-response s260-exp-enabled-env s03-measured-paths s03-head-contact
                                        unsigned-byte-p integer-range-p natp
                                        (:e svar) (:e expt) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
