(in-package "SV")
(include-book "source-fast-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Use source cone specialization to reason about the signed product arithmetically.
; The unselected weight lane and the old register value may still be four-state.
(local (defthmd s03-wide-product-specialization
 (equal (s260-specialize-expressions (s260-pipeline-eqs :product) '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0))) '((concat 64 (* (signx 47 "mul_a") (signx 33 "mul_b")) 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory))))))

(local (defthmd s03-wide-product-active-control
 (s260-binding-agrees-p '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old)))
 :hints (("Goal" :in-theory (enable s260-binding-agrees-p svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-wide-product-specialized-value
 (implies (and (integerp x) (integerp y)) (equal (svexlist-eval '((concat 64 (* (signx 47 "mul_a") (signx 33 "mul_b")) 0)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old))) (list (loghead 64 (* (logext 47 x) (logext 33 y))))))
 :hints (("Goal" :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup 4vec-times 4vec-concat 4vec-sign-ext
       4vec->lower 4vec->upper 4vec 2vec-p 2vec->val 2vec) ((tau-system)))))))

(local (defthmd s03-wide-product-with-arbitrary-inactive-inputs
 (implies (and (integerp x) (integerp y)) (equal (s260-pipeline-values :product (list 1 3 1 0 narrow x y old)) (list (loghead 64 (* (logext 47 x) (logext 33 y))))))
 :hints (("Goal" :use (s03-wide-product-active-control s03-wide-product-specialized-value
      (:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :product)) (bindings '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0))) (env (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old)))))
     :in-theory (union-theories '(s03-wide-product-specialization s260-pipeline-values) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-wide-operand-capture-5-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 5 a b c act coeff x y acc))))
    (and (equal (nth 4 new) 0) (equal (nth 2 new) (loghead 47 a)) (equal (nth 3 new) (loghead 33 b))))) :rule-classes nil))

(local (fgl::def-fgl-thm s03-wide-operand-capture-6-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 6 a b c act coeff x y acc))))
    (and (equal (nth 4 new) a) (equal (nth 2 new) (loghead 47 b)) (equal (nth 3 new) (loghead 33 c))))) :rule-classes nil))

(local (fgl::def-fgl-thm s03-wide-operand-capture-7-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 7 a b c act coeff x y acc))))
    (and (equal (nth 4 new) a) (equal (nth 2 new) (loghead 47 b)) (equal (nth 3 new) (loghead 33 c))))) :rule-classes nil))

(local (fgl::def-fgl-thm s03-product-accumulation-value
 (implies (and (member-equal op '(5 6 7)) (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product))
    (equal (s260-pipeline-values :accumulate (list 1 4 1 op acc product old))
           (list (loghead 64 (if (equal op 7) (- acc product) (+ acc product)))))) :rule-classes nil))

(local (fgl::def-fgl-thm s03-product-result-value
 (implies (and (member-equal op '(5 6 7)) (unsigned-byte-p 64 mac))
   (equal (s260-pipeline-values :result (list op mac quotient root simple)) (list mac))) :rule-classes nil)
)

(local (fgl::def-fgl-thm s03-held-accumulator-value
 (implies (unsigned-byte-p 64 acc)
    (equal (nth 4 (s260-pipeline-values :multiply-inputs (list 0 1 trained op a b c act coeff x y acc))) acc)) :rule-classes nil))

(local (fgl::def-fgl-thm s03-held-product-result-value
 (implies (and (member-equal age '(5 6)) (unsigned-byte-p 64 old))
   (equal (s260-pipeline-values :accumulate (list 1 age 1 op acc product old)) (list old))) :rule-classes nil))

(defthm stories260k-fit03-a-measured-wide-multiply-issue-saves-its-operands-and-zero-accumulator
  (b* (((mv & pre post) (s03-work-edge env))
       (out (s03-measured-paths (s260-pipeline-outputs :multiply-inputs) post)))
    (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b)
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 1 1 0 5 a b c act coeff x y acc)))
      (and (equal (nth 2 out) (loghead 47 a))
           (equal (nth 3 out) (loghead 33 b))
           (equal (nth 4 out) 0))))
  :hints (("Goal"
           :use (s03-wide-operand-capture-5-0
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :multiply-inputs)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-wide-mac-or-msub-issue-saves-the-three-operands
  (b* (((mv & pre post) (s03-work-edge env))
       (out (s03-measured-paths (s260-pipeline-outputs :multiply-inputs) post)))
    (implies (and (member-equal op '(6 7)) (unsigned-byte-p 64 a)
                  (unsigned-byte-p 64 b) (unsigned-byte-p 64 c)
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 1 1 0 op a b c act coeff x y acc)))
      (and (equal (nth 2 out) (loghead 47 b))
           (equal (nth 3 out) (loghead 33 c))
           (equal (nth 4 out) a))))
  :hints (("Goal"
           :use (s03-wide-operand-capture-6-0 s03-wide-operand-capture-7-0
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :multiply-inputs)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-measured-wide-product-clock-computes-the-signed-47-by-33-product
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (integerp x) (integerp y)
                  (equal (s03-measured-paths (s260-pipeline-inputs :product) pre)
                         (list 1 3 1 0 narrow x y old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :product) post)
             (list (loghead 64 (* (logext 47 x) (logext 33 y)))))))
  :hints (("Goal"
           :use (s03-wide-product-with-arbitrary-inactive-inputs
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :product)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-product-clock-without-issue-holds-the-known-accumulator
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 64 acc)
                  (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
                         (list 0 1 trained op a b c act coeff x y acc)))
      (equal (nth 4 (s03-measured-paths (s260-pipeline-outputs :multiply-inputs) post))
             acc)))
  :hints (("Goal"
           :use (s03-held-accumulator-value
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :multiply-inputs)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-measured-accumulate-clock-adds-or-subtracts-the-saved-product
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (member-equal op '(5 6 7))
                  (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product)
                  (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
                         (list 1 4 1 op acc product old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :accumulate) post)
             (list (loghead 64 (if (equal op 7) (- acc product) (+ acc product)))))))
  :hints (("Goal"
           :use (s03-product-accumulation-value
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :accumulate)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-product-hold-clock-preserves-the-known-result
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (member-equal age '(5 6)) (unsigned-byte-p 64 old)
                  (equal (s03-measured-paths (s260-pipeline-inputs :accumulate) pre)
                         (list 1 age 1 op acc product old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :accumulate) post) (list old))))
  :hints (("Goal"
           :use (s03-held-product-result-value
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :accumulate)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-product-result-selects-the-known-saved-word
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal op '(5 6 7)) (unsigned-byte-p 64 mac)
                  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                         (list op mac quotient root simple)))
      (equal (s03-measured-paths (s260-pipeline-outputs :result) pre) (list mac))))
  :hints (("Goal"
           :use (s03-product-result-value
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :result)))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
