(in-package "SV")
(include-book "source-pre-head-iterative-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-selecting-the-third-root-digit-word-returns-the-root
  (equal (nth 2 words) (caddr words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-physical-reference-root-result-fits-its-23-bit-word
  (implies (unsigned-byte-p 45 rad)
    (unsigned-byte-p 23 (acl2::tp-value :isqrt (list (list :immediate rad)))))
  :hints (("Goal"
           :use ((:instance s14-root-invariant-at-every-digit (i 23))
                 s14-23-digits-equal-the-pilot-reference)
           :in-theory (e/d (s14-root-invariant s03-selecting-the-third-root-digit-word-returns-the-root)
                           (s14-root-digits acl2::tp-value))
           :do-not-induct t))))

(local (defthmd s03-the-pre-head-result-mux-contacts-project-the-measured-root-and-alu-output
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

(defthmd s03-the-selected-root-retirement-result-bus-carries-the-zero-extended-reference-root
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cold (s14-root-cold iter shift remn root value fault))
       (reference (acl2::tp-value :isqrt (list (list :immediate rad)))))
    (implies (and (equal (car pins) 1) (equal (s03-head-contact "op" pre) 11)
                  (s14-root-idle-inputsp iter shift remn root value fault rad)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state 127 rad cold)))
      (and (unsigned-byte-p 23 reference)
           (equal (s03-head-contact "result" pre) reference))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-root-retirement-exposes-the-fresh-integer-root-and-no-fault
                 s03-the-physical-reference-root-result-fits-its-23-bit-word
                 (:instance s03-the-pre-head-result-mux-contacts-project-the-measured-root-and-alu-output
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-result-bus-selects-the-live-divider-or-root-response
                            (env (s03-source-edge-environment prior pins common)) (op 11)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (acl2::tp-value :isqrt (list (list :immediate rad))))))
           :in-theory (union-theories '(s14-root-idle-inputsp car-cons cdr-cons cons-equal
                                        (:e equal) (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
