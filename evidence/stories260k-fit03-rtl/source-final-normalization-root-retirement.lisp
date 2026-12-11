(in-package "SV")
(include-book "source-pre-head-iterative-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-third-root-digit-word-is-the-current-root
  (equal (nth 2 words) (caddr words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-a-fitted-nonnegative-radicand-produces-a-23-bit-result-that-fits-the-den-register
  (let ((reference (acl2::tp-value :isqrt (list (list :immediate rad)))))
    (implies (unsigned-byte-p 45 rad)
      (and (unsigned-byte-p 23 reference) (equal (4vec-concat 48 reference 0) reference))))
  :hints (("Goal"
           :use ((:instance s14-root-invariant-at-every-digit (i 23))
                 s14-23-digits-equal-the-pilot-reference)
           :in-theory (e/d (s14-root-invariant s03-the-third-root-digit-word-is-the-current-root
                            4vec-concat 4vec->upper 4vec->lower 4vec
                            2vec-p 2vec->val bitops::loghead-identity)
                           (s14-root-digits acl2::tp-value))))))

(local (defthmd s03-the-root-retirement-probes-project-the-response-and-the-result-mux
  (and (equal (s03-measured-paths (s03-core-iterative-return-paths :root) pre)
              (list (s03-head-contact "root_ready" pre) (s03-head-contact "root_valid" pre)
                    (s03-head-contact "root_value" pre) (s03-head-contact "root_fault" pre)))
       (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
              (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
                    (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
                    (s03-head-contact "simple_value" pre)))
       (equal (s03-measured-paths (s260-pipeline-outputs :result) pre)
              (list (s03-head-contact "result" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s03-core-iterative-return-paths)
                            (:e s260-pipeline-inputs) (:e s260-pipeline-outputs)) (svex-env-lookup))))))

(local (defthmd s03-the-root-idle-type-assumptions-include-a-fitted-45-bit-radicand
  (implies (s14-root-idle-inputsp iter shift remn root value fault rad) (unsigned-byte-p 45 rad))
  :hints (("Goal" :in-theory (enable s14-root-idle-inputsp)))))

(defthm stories260k-fit03-the-final-root-retirement-writes-the-exact-reference-integer-root-to-the-physical-den-register
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-root-cold iter shift remn root value fault))
       (reference (acl2::tp-value :isqrt (list (list :immediate rad)))))
    (implies (and (equal (car pins) 1)
                  (equal (s03-head-contact "pc" pre) 93) (equal (s03-head-contact "op" pre) 11)
                  (equal (s03-head-contact "store" pre) 1)
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state 127 rad cold)))
      (and (equal (s03-head-contact "result" pre) reference)
           (equal (nth 1 (s03-normalization-scalars t next)) reference))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-root-retirement-exposes-the-fresh-integer-root-and-no-fault
                 stories260k-fit03-the-final-normalization-scalar-stores-write-the-measured-result-and-frame-other-words
                 s03-the-root-idle-type-assumptions-include-a-fitted-45-bit-radicand
                 s03-a-fitted-nonnegative-radicand-produces-a-23-bit-result-that-fits-the-den-register
                 (:instance s03-the-root-retirement-probes-project-the-response-and-the-result-mux
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-result-bus-selects-the-live-divider-or-root-response
                            (env (s03-source-edge-environment prior pins common)) (op 11)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (acl2::tp-value :isqrt (list (list :immediate rad))))))
           :in-theory (union-theories '(member-equal (:e equal) (:e bitp) nth car-cons cdr-cons
                                         cons-equal (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
