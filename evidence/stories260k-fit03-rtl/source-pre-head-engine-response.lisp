(in-package "SV")
(include-book "source-pre-head-engine-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fast-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-iterative-response-port-paths (engine)
  (s260-child-paths (s260-arithmetic-prefix engine)
    '("request_ready_o" "response_valid_o" "response_result_o" "response_fault_o")))

(defund s03-core-iterative-return-paths (engine)
  (s260-child-paths '("core")
    (if (eq engine :root) '("root_ready" "root_valid" "root_value" "root_fault")
      '("div_ready" "div_valid" "quotient" "div_fault"))))

(local (defthmd s03-the-two-child-response-paths-drive-the-measured-parent-core-contacts
  (implies (member-eq engine '(:root :divider))
    (and (s03-known-measured-paths-p (s03-core-iterative-return-paths engine) *s03-work-probe-equations*)
         (s03-known-measured-paths-p (s03-iterative-response-port-paths engine) *s03-iterative-probe-equations*)
         (s03-core-probe-miters-pass-p (s03-work-low-equations (s03-core-iterative-return-paths engine))
                                       (s03-iterative-low-equations (s03-iterative-response-port-paths engine)))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e equal)
                                        (:e s03-core-iterative-return-paths) (:e s03-iterative-response-port-paths)
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s03-iterative-low-equations) (:e s03-core-probe-miters-pass-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-core-divider-and-root-responses-are-the-actual-child-engine-outputs
  (implies (member-eq engine '(:root :divider))
    (equal (s03-measured-paths (s03-core-iterative-return-paths engine) (mv-nth 1 (s03-work-edge env)))
           (s03-iterative-pre (s03-iterative-response-port-paths engine) env)))
  :hints (("Goal"
           :use (s03-the-two-child-response-paths-drive-the-measured-parent-core-contacts
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (s03-core-iterative-return-paths engine)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations (s03-core-iterative-return-paths engine)))
                            (ys (s03-iterative-low-equations (s03-iterative-response-port-paths engine)))))
           :in-theory (union-theories '(s03-iterative-pre) (theory 'minimal-theory))))
  :rule-classes nil)

(local (fgl::def-fgl-thm s03-the-divider-result-selects-the-saved-quotient
  (implies (unsigned-byte-p 64 quotient)
    (equal (s260-pipeline-values :result (list 9 mac quotient root simple)) (list quotient)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-root-result-selects-the-saved-integer-root
  (implies (unsigned-byte-p 23 root)
    (equal (s260-pipeline-values :result (list 11 mac quotient root simple)) (list root)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-result-bus-selects-the-live-divider-or-root-response
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal op '(9 11))
                  (if (equal op 9) (unsigned-byte-p 64 quotient) (unsigned-byte-p 23 root))
                  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                         (list op mac quotient root simple)))
      (equal (s03-measured-paths (s260-pipeline-outputs :result) pre)
             (list (if (equal op 9) quotient root)))))
  :hints (("Goal"
           :use (s03-the-divider-result-selects-the-saved-quotient
                 s03-the-root-result-selects-the-saved-integer-root
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :result)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
