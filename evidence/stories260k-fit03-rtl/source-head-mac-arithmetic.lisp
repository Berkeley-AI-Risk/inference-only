(in-package "SV")
(include-book "source-fast-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-active-trained-mac-captures-operands
  (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
    (let ((next (s260-pipeline-values :multiply-inputs (list 1 1 1 6 a b c act coeff x y acc))))
      (equal (list (nth 0 next) (nth 1 next) (nth 4 next))
             (list (loghead 16 c) (loghead 10 b) a))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-active-trained-product-is-the-sign-extended-lane-word
  (implies (unsigned-byte-p 26 narrow)
    (equal (s260-pipeline-values :product (list 1 3 1 1 narrow x y old))
           (list (loghead 64 (logext 26 narrow)))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-active-trained-mac-adds-the-product
  (implies (and (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product))
    (equal (s260-pipeline-values :accumulate (list 1 4 1 6 acc product old))
           (list (loghead 64 (+ acc product)))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-active-trained-mac-result-is-the-saved-mac-word
  (implies (unsigned-byte-p 64 mac)
    (equal (s260-pipeline-values :result (list 6 mac quotient root simple)) (list mac)))
  :rule-classes nil))

(defthm stories260k-fit03-measured-trained-mac-issue-captures-the-three-operands
  (b* (((mv & pre post) (s03-work-edge env))
       (out (s03-measured-paths (s260-pipeline-outputs :multiply-inputs) post)))
    (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c)
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 1 1 1 6 a b c act coeff x y acc)))
      (equal (list (nth 0 out) (nth 1 out) (nth 4 out))
             (list (loghead 16 c) (loghead 10 b) a))))
  :hints (("Goal"
           :use (s03-active-trained-mac-captures-operands
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :multiply-inputs)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-measured-trained-multiply-clock-registers-the-lane-product
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 26 narrow)
                  (equal (s03-measured-paths (s260-pipeline-inputs :product) pre)
                         (list 1 3 1 1 narrow x y old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :product) post)
             (list (loghead 64 (logext 26 narrow))))))
  :hints (("Goal"
           :use (s03-active-trained-product-is-the-sign-extended-lane-word
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :product)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-measured-trained-mac-adds-its-saved-accumulator-and-product
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product)
                  (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
                         (list 1 4 1 6 acc product old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :accumulate) post)
             (list (loghead 64 (+ acc product))))))
  :hints (("Goal"
           :use (s03-active-trained-mac-adds-the-product
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :accumulate)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-measured-mac-result-is-the-saved-mac-word
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 64 mac)
                  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                         (list 6 mac quotient root simple)))
      (equal (s03-measured-paths (s260-pipeline-outputs :result) pre) (list mac))))
  :hints (("Goal"
           :use (s03-active-trained-mac-result-is-the-saved-mac-word
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :result)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
