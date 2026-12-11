(in-package "SV")
(include-book "source-pre-head-iterative-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-third-emitted-root-digit-word-is-the-current-root
  (equal (nth 2 words) (caddr words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-layer-root-reference-result-fits-the-physical-denominator
  (let ((reference (acl2::tp-value :isqrt (list (list :immediate rad)))))
    (implies (s14-root-idle-inputsp iter shift remn root value fault rad)
      (and (unsigned-byte-p 23 reference) (equal (4vec-concat 48 reference 0) reference))))
  :hints (("Goal"
           :use ((:instance s14-root-invariant-at-every-digit (i 23))
                 s14-23-digits-equal-the-pilot-reference)
           :in-theory (e/d (s14-root-idle-inputsp s14-root-invariant s03-the-third-emitted-root-digit-word-is-the-current-root
                            4vec-concat 4vec->upper 4vec->lower 4vec
                            2vec-p 2vec->val bitops::loghead-identity)
                           (s14-root-digits acl2::tp-value))))))

(local (defthmd s03-the-layer-root-value-and-alu-result-are-the-measured-engine-and-mux-contacts
  (and (equal (caddr (s03-measured-paths (s03-core-iterative-return-paths :root) pre))
              (s03-head-contact "root_value" pre))
       (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
              (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
                    (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
                    (s03-head-contact "simple_value" pre)))
       (equal (s03-measured-paths (s260-pipeline-outputs :result) pre)
              (list (s03-head-contact "result" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s03-core-iterative-return-paths)
                            (:e s260-pipeline-inputs) (:e s260-pipeline-outputs)) (svex-env-lookup))))))

(defthm stories260k-fit03-a-released-layer-root-retirement-writes-the-reference-integer-root-to-the-physical-denominator
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-root-cold iter shift remn root value fault))
       (reference (acl2::tp-value :isqrt (list (list :immediate rad)))))
    (implies (and (equal (car pins) 1)
                  (member-equal (s03-head-contact "pc" pre) '(5 62))
                  (equal (s03-head-contact "op" pre) 11) (equal (s03-head-contact "store" pre) 1)
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state 127 rad cold)))
      (and (equal (s03-head-contact "result" pre) reference)
           (unsigned-byte-p 23 reference)
           (equal (nth 1 (s03-normalization-scalars t next)) reference))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-root-retirement-exposes-the-fresh-integer-root-and-no-fault
                 stories260k-fit03-layer-normalization-retirement-writes-only-the-decoded-physical-scalar
                 s03-the-layer-root-reference-result-fits-the-physical-denominator
                 (:instance s03-the-layer-root-value-and-alu-result-are-the-measured-engine-and-mux-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-result-bus-selects-the-live-divider-or-root-response
                            (env (s03-source-edge-environment prior pins common)) (op 11)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (acl2::tp-value :isqrt (list (list :immediate rad))))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons cons-equal (:e zp) (:e binary-+) (:e bitp) (:e equal))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
