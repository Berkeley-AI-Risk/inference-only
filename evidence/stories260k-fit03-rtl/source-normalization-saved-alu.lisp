(in-package "SV")
(include-book "source-normalization-saturation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-saved-simple-alu-word (saved)
  (car (svexlist-eval (s03-work-low-equations '(("core" . "simple_value"))) saved)))

(local (defthmd s03-simple-alu-probe-measures-the-actual-saved-register-at-each-end
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "simple_value" pre) (s03-saved-simple-alu-word prior))
         (equal (s03-head-contact "simple_value" post) (s03-saved-simple-alu-word next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "simple_value")))))
           :in-theory (union-theories '(s03-saved-simple-alu-word s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar)
                                        car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-simple-alu-input-words-are-the-ten-physical-port-values
  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
               (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
               (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
  :hints (("Goal"
           :in-theory (enable s03-head-contact s03-measured-paths s260-pipeline-inputs s260-pipeline-input-fields
                              s260-pipeline-output-fields s260-child-paths)))))

(local (defthmd s03-the-normalization-result-mux-inputs-are-the-five-physical-port-values
  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
         (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
               (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
               (s03-head-contact "simple_value" pre)))
  :hints (("Goal"
           :in-theory (enable s03-head-contact s03-measured-paths s260-pipeline-inputs s260-pipeline-input-fields
                              s260-pipeline-output-fields s260-child-paths)))))

(defthm stories260k-fit03-an-observed-saturation-issue-saves-the-signed-reference-normalization-value
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (quotient (s03-head-contact "arg0" pre)))
    (implies (and (equal (s03-head-contact "issue" pre) 1)
                  (equal (s03-head-contact "multiply" pre) 0)
                  (equal (s03-head-contact "op" pre) 10) (unsigned-byte-p 64 quotient))
      (equal (s03-saved-simple-alu-word next)
             (loghead 64 (acl2::tp-value :sat (list (list :a (logext 64 quotient))))))))
  :hints (("Goal"
           :use (s03-simple-alu-probe-measures-the-actual-saved-register-at-each-end
                 (:instance s03-simple-alu-input-words-are-the-ten-physical-port-values
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-alu-saturation-issue-computes-the-reference-normalization-word
                            (env (s03-source-edge-environment prior pins common))
                            (quotient (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (arg1 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (arg2 (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (arg3 (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (weight (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exponential (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (old (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-pipeline-outputs)
                                        (:e svar) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-physical-normalization-retirement-writes-the-saved-simple-alu-word-to-its-lane
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (word (s03-saved-simple-alu-word prior)))
    (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (unsigned-byte-p 64 word) (equal (s03-head-contact "op" pre) 10)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list 97 7 lane 0 1 1)))
      (equal (s03-physical-final-normalization-word probe next)
             (if (equal probe lane) (4vec-zero-ext 16 word)
               (s03-physical-final-normalization-word probe env)))))
  :hints (("Goal"
           :use (s03-simple-alu-probe-measures-the-actual-saved-register-at-each-end
                 (:instance s03-the-normalization-result-mux-inputs-are-the-five-physical-port-values
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-final-normalization-store-writes-just-the-retiring-lane
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-the-measured-simple-alu-preserves-the-saturated-word-until-it-is-selected
                            (env (s03-source-edge-environment prior pins common))
                            (word (s03-saved-simple-alu-word prior))
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-pipeline-outputs)
                                        (:e svar) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
