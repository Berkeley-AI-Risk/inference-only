(in-package "SV")
(include-book "source-head-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-scratch-memory-vars*
  (list (svex-var (s260-array-memory-key "logit"))
        (svex-var (s260-array-memory-key "n"))))

(local (defthmd s03-head-scratch-memories-are-declared-service-state-keys
  (b* ((vars (svexlist-vars *s03-head-scratch-memory-vars*)))
    (and (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))))
  :hints (("Goal" :in-theory (union-theories '((:e svexlist-vars) (:e svarlist-fix) (:e subsetp-equal)
                                              (:e svex-alist-keys) (:e intersectp-equal) (:e cons))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-two-scratch-variable-expressions-read-the-two-saved-arrays
  (equal (svexlist-eval *s03-head-scratch-memory-vars* env)
         (list (svex-env-lookup (s260-array-memory-key "logit") env)
               (svex-env-lookup (s260-array-memory-key "n") env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-kind svex-var->name
                                  (:e s260-array-memory-key))
                                 (svex-env-lookup))))))

(defthmd s03-head-logit-and-normalization-words-use-the-saved-arrays-in-each-configured-edge
  (let ((env (s03-source-edge-environment prior pins common)))
    (and (equal (s03-physical-logit-row row env) (s03-physical-logit-row row prior))
         (equal (s03-physical-final-normalization-word col env) (s03-physical-final-normalization-word col prior))))
  :hints (("Goal"
           :use (s03-head-scratch-memories-are-declared-service-state-keys
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-head-scratch-memory-vars*)))
           :in-theory (union-theories '(s03-the-two-scratch-variable-expressions-read-the-two-saved-arrays
                                        s03-physical-logit-row s03-physical-final-normalization-word cons-equal)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-released-head-state-p pre pc age row column)
                  (or (equal pc 98) (equal pc 99))
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (equal pc 99) (equal column 0))
                  (unsigned-byte-p 9 probe) (unsigned-byte-p 6 norm-col))
      (and (equal (s03-physical-final-normalization-word norm-col next)
                  (s03-physical-final-normalization-word norm-col prior))
           (equal (s03-physical-logit-row probe next)
                  (if (and (equal age 7) (equal probe row))
                      (4vec-zero-ext 40 (s03-head-contact "result" pre))
                    (s03-physical-logit-row probe prior))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-head-clock-updates-only-the-selected-dot-row-and-reads-its-saved-dot-and-activation
                            (env (s03-source-edge-environment prior pins common)) (logit-probe probe) (norm-probe norm-col))
                 (:instance s03-head-logit-and-normalization-words-use-the-saved-arrays-in-each-configured-edge
                            (row probe) (col norm-col)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
