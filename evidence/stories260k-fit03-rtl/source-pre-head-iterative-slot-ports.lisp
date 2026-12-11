(in-package "SV")
(include-book "source-pre-head-engine-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-iterative-input-equations-are-request-ports-followed-by-the-registers
  (implies (member-eq engine '(:root :divider))
    (equal (s03-iterative-low-equations (s260-engine-input-paths engine))
           (append (s03-iterative-low-equations (s03-iterative-request-port-paths engine))
                   (s03-iterative-low-equations (s260-engine-all-paths engine)))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(member-equal (:e equal) (:e s03-iterative-low-equations)
                                        (:e s260-engine-input-paths) (:e s260-engine-all-paths)
                                        (:e s03-iterative-request-port-paths) (:e binary-append))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-physical-iterative-inputs-append-the-child-ports-and-released-saved-registers
  (let ((env (s03-source-edge-environment prior pins common)))
    (implies (and (member-eq engine '(:root :divider)) (equal (car pins) 1))
      (equal (s03-iterative-pre (s260-engine-input-paths engine) env)
             (append (s03-iterative-pre (s03-iterative-request-port-paths engine) env)
                     (s03-iterative-engine-saved engine prior)))))
  :hints (("Goal"
           :use (s03-iterative-input-equations-are-request-ports-followed-by-the-registers
                 stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition)
           :in-theory (union-theories '(s03-iterative-pre svexlist-eval-of-append member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-root-request-and-consume-are-selected-by-their-binary-phase-bits
  (implies (and (bitp issue) (bitp store))
    (equal (svexlist-eval (s03-iterative-request-expressions :root)
                        (pairlis$ *s03-iterative-core-inputs* (list 1 0 issue store 11 arg0 arg1)))
           (list 1 0 issue (4vec-concat 45 arg0 0) store)))
  :hints (("Goal" :cases ((equal issue 0) (equal store 0))
           :in-theory (enable bitp svexlist-eval svex-eval svex-env-lookup
                              svex-apply (:e s03-iterative-request-expressions))))))

(local (defthmd s03-the-divider-request-and-consume-are-selected-by-their-binary-phase-bits
  (implies (and (bitp issue) (bitp store))
    (equal (svexlist-eval (s03-iterative-request-expressions :divider)
                        (pairlis$ *s03-iterative-core-inputs* (list 1 0 issue store 9 arg0 arg1)))
           (list 1 0 issue (4vec-concat 64 arg0 0) (4vec-concat 64 arg1 0) store)))
  :hints (("Goal" :cases ((equal issue 0) (equal store 0))
           :in-theory (enable bitp svexlist-eval svex-eval svex-env-lookup
                              svex-apply (:e s03-iterative-request-expressions))))))

(defthmd s03-the-selected-iterative-unit-receives-the-measured-live-issue-and-retirement-phases
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 7 age)
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre)
                         (list age (s03-iterative-opcode engine)))
                  (equal (s03-head-contact "arg0" pre) arg0) (equal (s03-head-contact "arg1" pre) arg1))
      (equal (s03-iterative-pre (s03-iterative-request-port-paths engine) env)
             (if (equal engine :root)
                 (list 1 0 (if (equal age 2) 1 0) (4vec-concat 45 arg0 0) (if (equal age 127) 1 0))
               (list 1 0 (if (equal age 2) 1 0) (4vec-concat 64 arg0 0) (4vec-concat 64 arg1 0)
                     (if (equal age 127) 1 0))))))
  :hints (("Goal" :cases ((equal engine :root))
           :use (stories260k-fit03-the-physical-iterative-requests-consumption-and-operands-come-from-the-measured-core
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (op (s03-iterative-opcode engine)))
                 (:instance stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
                            (op (s03-iterative-opcode engine)))
                 (:instance stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit
                            (op (s03-iterative-opcode engine)))
                 (:instance s03-the-root-request-and-consume-are-selected-by-their-binary-phase-bits
                            (issue (if (equal age 2) 1 0)) (store (if (equal age 127) 1 0)))
                 (:instance s03-the-divider-request-and-consume-are-selected-by-their-binary-phase-bits
                            (issue (if (equal age 2) 1 0)) (store (if (equal age 127) 1 0))))
           :in-theory (union-theories '(s03-iterative-opcode s03-head-contact s03-measured-paths
                                        (:e s260-child-paths) (:e svar) member-equal (:e equal)
                                        (:e unsigned-byte-p) (:e bitp) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))
