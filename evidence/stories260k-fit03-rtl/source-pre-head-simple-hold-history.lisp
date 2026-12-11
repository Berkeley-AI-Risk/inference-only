(in-package "SV")
(include-book "source-pre-head-simple-alu"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-physical-work-and-configured-clocks-have-the-same-saved-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))
         (mv-nth 0 (s03-configured-source-edge prior pins common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge))))

(local (defthmd s03-the-simple-input-port-vector-is-indexed-by-the-observed-contact-names
  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre)
               (s03-head-contact "arg1" pre) (s03-head-contact "arg2" pre)
               (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs
                                     s260-pipeline-input-fields s260-pipeline-output-fields s260-child-paths)))))

(defthmd s03-the-pre-edge-simple-port-is-the-actual-saved-word
  (equal (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
         (s03-saved-simple-alu-word prior))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "simple_value")))))
           :in-theory (union-theories '(s03-saved-simple-alu-word s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s03-the-configured-clock-with-no-measured-issue-preserves-the-defined-simple-residue
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (unsigned-byte-p 64 (s03-saved-simple-alu-word prior))
                  (equal (s03-head-contact "issue" pre) 0))
      (equal (s03-saved-simple-alu-word (mv-nth 0 (s03-configured-source-edge prior pins common)))
             (s03-saved-simple-alu-word prior))))
  :hints (("Goal"
           :use (s03-the-pre-edge-simple-port-is-the-actual-saved-word
                 s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                 (:instance s03-the-simple-input-port-vector-is-indexed-by-the-observed-contact-names
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-no-issue-clock-preserves-the-measured-simple-alu-word
                            (mul (s03-head-contact "multiply" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (code (s03-head-contact "op" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (theory 'minimal-theory))))

(defun s03-no-simple-issue-through-work-pins-p (pins prior common)
  (if (endp pins) t
    (b* ((pin (car pins))
         ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
         ((mv next & &) (s03-configured-source-edge prior pin common)))
      (and (equal (s03-head-contact "issue" pre) 0)
           (s03-no-simple-issue-through-work-pins-p (cdr pins) next common)))))

(defthm stories260k-fit03-a-prefix-without-another-measured-issue-preserves-the-saved-simple-result
  (implies (and (unsigned-byte-p 64 (s03-saved-simple-alu-word prior))
                (s03-no-simple-issue-through-work-pins-p pins prior common))
    (equal (s03-saved-simple-alu-word (s03-service-state-after-pins pins prior common))
           (s03-saved-simple-alu-word prior)))
  :hints (("Goal" :induct (s03-no-simple-issue-through-work-pins-p pins prior common)
           :in-theory (union-theories '(s03-no-simple-issue-through-work-pins-p s03-service-state-after-pins
                                        s03-the-configured-clock-with-no-measured-issue-preserves-the-defined-simple-residue)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
