(in-package "SV")
(include-book "reference-final-normalization-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-completed-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-completed-final-normalization (tape)
  (let ((rom (acl2::stories260k-fixed-rom)))
    (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 (1- (len tape)))
                       (acl2::s03-fresh-model-before-final-normalization rom tape) rom tape)))

(defthm stories260k-fit03-a-correctly-retiring-final-saturation-extends-the-physical-bank-by-one-fresh-lane
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (normalized (s03-completed-final-normalization tape))
       (transaction (acl2::s03-reference-final-normalization-retirement lane (acl2::stories260k-fixed-rom) tape)))
    (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 10 column) (consp tape)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list 97 7 lane column 1 1))
                  (s03-normalization-prefix-matches-p lane prior normalized tape)
                  (equal (4vec-zero-ext 16 (s03-head-contact "result" pre))
                         (loghead 16 (nth 3 transaction))))
      (s03-normalization-prefix-matches-p (1+ lane) next normalized tape)))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-reference-pc97-retirement-value-is-the-corresponding-completed-final-normalization-word
                            (acl2::lane lane) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
                 (:instance stories260k-fit03-a-final-normalization-clock-preserves-or-extends-the-completed-reference-lane-prefix
                            (pc 97) (age 7) (count lane) (normalized (s03-completed-final-normalization tape))))
           :in-theory (union-theories '(s03-completed-final-normalization unsigned-byte-p integer-range-p
                                        natp (:e expt) (:e <) (:e equal) (:e member-equal)
                                        (:e binary-+) (:e unary--) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
