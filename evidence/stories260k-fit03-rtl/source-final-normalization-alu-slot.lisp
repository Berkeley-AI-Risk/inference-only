(in-package "SV")
(include-book "source-final-normalization-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-defined-simple-alu-word-is-cropped-to-its-low-sixteen-bits
  (implies (integerp word)
    (equal (4vec-zero-ext 16 word) (loghead 16 word)))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec
                                     2vec-p 2vec->val)))))

(local (defthmd s03-a-signed-64-bit-operand-is-recovered-from-its-fitted-port-encoding
  (implies (signed-byte-p 64 operand)
    (and (unsigned-byte-p 64 (loghead 64 operand))
         (equal (logext 64 (loghead 64 operand)) operand)))
  :hints (("Goal" :in-theory (enable bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(local (defthmd s03-the-reference-saturation-value-depends-only-on-the-number-in-the-argument-pair
  (equal (acl2::tp-value :sat (list (list :a operand)))
         (acl2::tp-value :sat (list (list '(:a) operand))))
  :hints (("Goal" :in-theory (enable acl2::tp-value)))))

(local (defthmd s03-a-physical-saturation-issue-saves-the-encoded-signed-saturation-of-the-reference-argument
  (let* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
         (word (loghead 64 (acl2::tp-value :sat (list (list '(:a) operand))))))
    (implies (and (signed-byte-p 64 operand) (equal (s03-head-contact "arg0" pre) (loghead 64 operand))
                  (equal (s03-head-contact "issue" pre) 1) (equal (s03-head-contact "multiply" pre) 0)
                  (equal (s03-head-contact "op" pre) 10))
      (and (unsigned-byte-p 64 word)
           (equal (s03-saved-simple-alu-word (mv-nth 0 (s03-configured-source-edge prior pins common))) word))))
  :hints (("Goal"
           :use (s03-a-signed-64-bit-operand-is-recovered-from-its-fitted-port-encoding
                 s03-the-reference-saturation-value-depends-only-on-the-number-in-the-argument-pair
                 s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                 stories260k-fit03-an-observed-saturation-issue-saves-the-signed-reference-normalization-value)
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e natp) (:e integerp) (:e nfix) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-released-opcode-ten-result-is-the-saved-simple-alu-word
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (unsigned-byte-p 64 (s03-saved-simple-alu-word prior))
                  (equal (s03-head-contact "op" pre) 10))
      (equal (s03-head-contact "result" pre) (s03-saved-simple-alu-word prior))))
  :hints (("Goal"
           :use (s03-the-pre-edge-simple-port-is-the-actual-saved-word
                 (:instance stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
                            (code 10)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-pipeline-outputs)
                                        (:e s260-pipeline-inputs) (:e svar) (:e unsigned-byte-p) (:e member-equal)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-low-port-word-of-the-encoded-saturation-is-the-reference-lane-value
  (let* ((operand (acl2::s03-reference-final-normalization-divided-word lane rom tape))
         (word (loghead 64 (acl2::tp-value :sat (list (list '(:a) operand)))))
         (tx (acl2::s03-reference-final-normalization-retirement lane rom tape)))
    (implies (natp lane)
      (equal (4vec-zero-ext 16 word) (loghead 16 (nth 3 tx)))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-saturation-transaction-applies-signed-saturation-to-the-divided-reference-scalar
                            (acl2::lane lane) (acl2::tape tape) (acl2::rom rom))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size1 64) (bitops::size 64)
                            (bitops::i (acl2::tp-value :sat
                                         (list (list '(:a) (acl2::s03-reference-final-normalization-divided-word lane rom tape))))))
                 (:instance s03-a-defined-simple-alu-word-is-cropped-to-its-low-sixteen-bits
                            (word (loghead 64 (acl2::tp-value :sat
                                               (list (list '(:a) (acl2::s03-reference-final-normalization-divided-word lane rom tape))))))))
           :in-theory (union-theories '(bitops::loghead-of-loghead-1 (:e nfix) (:e <) (:e integerp)
                                        unsigned-byte-p integer-range-p (:e expt)
                                        (:e zp) (:e binary-+) nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-final-saturation-slot-with-the-reference-divided-operand-writes-the-fresh-normalized-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (operand (acl2::s03-reference-final-normalization-divided-word lane rom tape))
       (issue-pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior issue-pin common))))
       (after-issue (mv-nth 0 (s03-configured-source-edge prior issue-pin common)))
       (before-retire (s03-service-state-after-pins hold-pins after-issue common))
       ((mv after-retire retire-pre &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (normalized (s03-completed-final-normalization tape)))
    (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 10 column) (consp tape)
                  (signed-byte-p 64 operand) (equal (s03-head-contact "arg0" issue-pre) (loghead 64 operand))
                  (equal (s03-head-contact "issue" issue-pre) 1) (equal (s03-head-contact "multiply" issue-pre) 0)
                  (equal (s03-head-contact "op" issue-pre) 10)
                  (equal (len hold-pins) 4) (s03-no-simple-issue-through-work-pins-p hold-pins after-issue common)
                  (equal (s03-head-contact "op" retire-pre) 10)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* retire-pre)
                         (list 97 7 lane column 1 1))
                  (s03-normalization-prefix-matches-p lane before-retire normalized tape))
      (s03-normalization-prefix-matches-p (1+ lane) after-retire normalized tape)))
  :hints (("Goal"
           :use ((:instance s03-the-low-port-word-of-the-encoded-saturation-is-the-reference-lane-value
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-physical-saturation-issue-saves-the-encoded-signed-saturation-of-the-reference-argument
                            (pins issue-pin)
                            (operand (acl2::s03-reference-final-normalization-divided-word lane (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-a-prefix-without-another-measured-issue-preserves-the-saved-simple-result
                            (pins hold-pins) (prior (mv-nth 0 (s03-configured-source-edge prior issue-pin common))))
                 (:instance s03-a-released-opcode-ten-result-is-the-saved-simple-alu-word
                            (pins retire-pin)
                            (prior (s03-service-state-after-pins hold-pins (mv-nth 0 (s03-configured-source-edge prior issue-pin common)) common)))
                 (:instance stories260k-fit03-a-correctly-retiring-final-saturation-extends-the-physical-bank-by-one-fresh-lane
                            (pins retire-pin)
                            (prior (s03-service-state-after-pins hold-pins (mv-nth 0 (s03-configured-source-edge prior issue-pin common)) common))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
