(in-package "SV")
(include-book "source-pre-head-product-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-wide-product-saved-paths*
  (s260-child-paths '("core") '("mul_a" "mul_b" "accumulator" "product" "mac_value")))

(defund s03-wide-product-saved (saved)
  (svexlist-eval (s03-work-low-equations *s03-wide-product-saved-paths*) saved))

(defthmd s03-wide-product-contacts-read-the-saved-pipeline-before-and-after-the-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-wide-product-saved-paths* pre)
                (s03-wide-product-saved prior))
         (equal (s03-measured-paths *s03-wide-product-saved-paths* post)
                (s03-wide-product-saved next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-wide-product-saved-paths*)))
           :in-theory (union-theories '(s03-wide-product-saved (:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory)))))

(defund s03-wide-product-accumulator (op a)
  (if (equal op 5) 0 a))

(defund s03-wide-product-left (op a b)
  (loghead 47 (if (equal op 5) a b)))

(defund s03-wide-product-right (op b c)
  (loghead 33 (if (equal op 5) b c)))

(defund s03-wide-product-bits (op a b c)
  (loghead 64 (* (logext 47 (s03-wide-product-left op a b))
                 (logext 33 (s03-wide-product-right op b c)))))

(defund s03-wide-product-result (op a b c)
  (let ((acc (s03-wide-product-accumulator op a))
        (product (s03-wide-product-bits op a b c)))
    (loghead 64 (if (equal op 7) (- acc product) (+ acc product)))))

; At each age require only registers consumed later in the slot.
(defund s03-wide-product-stage-p (age saved op a b c)
  (b* (((list left right acc product result) (s03-wide-product-saved saved)))
    (case age
      (3 (and (equal left (s03-wide-product-left op a b))
              (equal right (s03-wide-product-right op b c))
              (equal acc (s03-wide-product-accumulator op a))))
      (4 (and (equal acc (s03-wide-product-accumulator op a))
              (equal product (s03-wide-product-bits op a b c))))
      ((5 6 7) (equal result (s03-wide-product-result op a b c)))
      (otherwise t))))

(local (defthmd s03-the-wide-product-probes-are-the-five-physical-saved-register-values
  (equal (s03-measured-paths *s03-wide-product-saved-paths* sample)
         (list (s03-head-contact "mul_a" sample) (s03-head-contact "mul_b" sample)
               (s03-head-contact "accumulator" sample) (s03-head-contact "product" sample)
               (s03-head-contact "mac_value" sample)))
  :hints (("Goal" :in-theory (enable s03-head-contact s03-measured-paths)))))

(local (defthmd s03-equal-five-word-lists-have-equal-projections
  (implies (equal terms (list left right acc product result))
    (and (equal (nth 0 terms) left)
         (equal (nth 1 terms) right)
         (equal (nth 2 terms) acc)
         (equal (nth 3 terms) product)
         (equal (nth 4 terms) result)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-equal-five-word-lists-have-the-complete-tuple-shape
  (implies (equal terms (list left right acc product result))
    (and (consp terms) (consp (cdr terms)) (consp (cddr terms)) (consp (cdddr terms))
         (consp (cddddr terms))))
  :hints (("Goal" :in-theory (enable true-listp)))))

(local (defthmd s03-each-wide-product-contact-is-its-saved-register-word
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (consp (s03-wide-product-saved prior))
         (consp (cdr (s03-wide-product-saved prior)))
         (consp (cddr (s03-wide-product-saved prior)))
         (consp (cdddr (s03-wide-product-saved prior)))
         (consp (cddddr (s03-wide-product-saved prior)))
         (consp (s03-wide-product-saved next))
         (consp (cdr (s03-wide-product-saved next)))
         (consp (cddr (s03-wide-product-saved next)))
         (consp (cdddr (s03-wide-product-saved next)))
         (consp (cddddr (s03-wide-product-saved next)))
         (equal (s03-head-contact "mul_a" pre) (nth 0 (s03-wide-product-saved prior)))
         (equal (s03-head-contact "mul_b" pre) (nth 1 (s03-wide-product-saved prior)))
         (equal (s03-head-contact "accumulator" pre) (nth 2 (s03-wide-product-saved prior)))
         (equal (s03-head-contact "product" pre) (nth 3 (s03-wide-product-saved prior)))
         (equal (s03-head-contact "mac_value" pre) (nth 4 (s03-wide-product-saved prior)))
         (equal (s03-head-contact "mul_a" post) (nth 0 (s03-wide-product-saved next)))
         (equal (s03-head-contact "mul_b" post) (nth 1 (s03-wide-product-saved next)))
         (equal (s03-head-contact "accumulator" post) (nth 2 (s03-wide-product-saved next)))
         (equal (s03-head-contact "product" post) (nth 3 (s03-wide-product-saved next)))
         (equal (s03-head-contact "mac_value" post) (nth 4 (s03-wide-product-saved next)))))
  :hints (("Goal"
           :use (s03-wide-product-contacts-read-the-saved-pipeline-before-and-after-the-clock
                 (:instance s03-the-wide-product-probes-are-the-five-physical-saved-register-values
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-wide-product-probes-are-the-five-physical-saved-register-values
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-equal-five-word-lists-have-equal-projections
                            (terms (s03-wide-product-saved prior))
                            (left (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (right (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (result (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-equal-five-word-lists-have-equal-projections
                            (terms (s03-wide-product-saved (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (left (s03-head-contact "mul_a" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (right (s03-head-contact "mul_b" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (result (s03-head-contact "mac_value" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-equal-five-word-lists-have-the-complete-tuple-shape
                            (terms (s03-wide-product-saved prior))
                            (left (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (right (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (result (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-equal-five-word-lists-have-the-complete-tuple-shape
                            (terms (s03-wide-product-saved (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (left (s03-head-contact "mul_a" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (right (s03-head-contact "mul_b" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (product (s03-head-contact "product" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (result (s03-head-contact "mac_value" (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons (:e zp) (:e binary-+) s03-equal-five-word-lists-have-equal-projections)
                                      (theory 'minimal-theory))))))

(defund s03-wide-product-slot-controls-p (pre age op)
  (and (equal (s03-head-contact "live" pre) 1)
       (equal (s03-head-contact "age" pre) age)
       (equal (s03-head-contact "op" pre) op)
       (member-equal op '(5 6 7))
       (equal (s03-head-contact "multiply" pre) 1)
       (equal (s03-head-contact "use_w10" pre) 0)
       (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))))

(defund s03-wide-product-argument-words-p (pre op a b c)
  (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b)
       (equal (s03-head-contact "arg0" pre) a)
       (equal (s03-head-contact "arg1" pre) b)
       (implies (not (equal op 5))
                (and (unsigned-byte-p 64 c) (equal (s03-head-contact "arg2" pre) c)))))

(local (defthmd s03-the-represented-product-and-accumulation-are-defined-64-bit-words
  (and (unsigned-byte-p 64 (s03-wide-product-bits op a b c))
       (unsigned-byte-p 64 (s03-wide-product-result op a b c)))
  :hints (("Goal" :in-theory (enable s03-wide-product-bits s03-wide-product-result)))))

(defthm stories260k-fit03-the-wide-product-issue-clock-establishes-the-saved-operand-stage
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-wide-product-slot-controls-p pre 2 op)
                  (s03-wide-product-argument-words-p pre op a b c))
      (s03-wide-product-stage-p 3 next op a b c)))
  :hints (("Goal"
           :use (s03-each-wide-product-contact-is-its-saved-register-word
                 s03-the-represented-product-and-accumulation-are-defined-64-bit-words
                 (:instance stories260k-fit03-a-measured-wide-multiply-issue-saves-its-operands-and-zero-accumulator
                             (env (s03-source-edge-environment prior pins common))
                             (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (act (s03-head-contact "activation" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (coeff (s03-head-contact "coefficient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance stories260k-fit03-a-measured-wide-mac-or-msub-issue-saves-the-three-operands
                             (env (s03-source-edge-environment prior pins common))
                             (act (s03-head-contact "activation" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (coeff (s03-head-contact "coefficient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p s03-wide-product-argument-words-p
                                        s03-wide-product-stage-p s03-wide-product-accumulator
                                        s03-wide-product-left s03-wide-product-right s03-wide-product-bits
                                        s03-wide-product-result s03-head-contact s03-measured-paths
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs) (:e svar)
                                        member-equal nth cons-equal car-cons cdr-cons default-car default-cdr
                                        (:e equal) (:e zp) (:e binary-+) (:e unsigned-byte-p)
                                        (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-wide-multiply-clock-establishes-the-saved-product-stage
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (unsigned-byte-p 64 a)
                  (s03-wide-product-slot-controls-p pre 3 op)
                  (s03-wide-product-stage-p 3 prior op a b c))
      (s03-wide-product-stage-p 4 next op a b c)))
  :hints (("Goal"
           :use (s03-each-wide-product-contact-is-its-saved-register-word
                 s03-the-represented-product-and-accumulation-are-defined-64-bit-words
                 (:instance stories260k-fit03-the-measured-wide-product-clock-computes-the-signed-47-by-33-product
                             (env (s03-source-edge-environment prior pins common))
                             (narrow (s03-head-contact "w10_product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (old (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance stories260k-fit03-a-measured-product-clock-without-issue-holds-the-known-accumulator
                             (env (s03-source-edge-environment prior pins common)) (trained 0)
                             (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (act (s03-head-contact "activation" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (coeff (s03-head-contact "coefficient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p s03-wide-product-argument-words-p
                                        s03-wide-product-stage-p s03-wide-product-accumulator
                                        s03-wide-product-left s03-wide-product-right s03-wide-product-bits
                                        s03-wide-product-result s03-head-contact s03-measured-paths
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs) (:e svar)
                                        member-equal nth cons-equal car-cons cdr-cons default-car default-cdr
                                        (:e equal) (:e zp) (:e binary-+) (:e unsigned-byte-p)
                                        (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-wide-accumulate-clock-saves-the-selected-reference-product-operation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (unsigned-byte-p 64 a)
                  (s03-wide-product-slot-controls-p pre 4 op)
                  (s03-wide-product-stage-p 4 prior op a b c))
      (s03-wide-product-stage-p 5 next op a b c)))
  :hints (("Goal"
           :use (s03-each-wide-product-contact-is-its-saved-register-word
                 s03-the-represented-product-and-accumulation-are-defined-64-bit-words
                 (:instance stories260k-fit03-the-measured-accumulate-clock-adds-or-subtracts-the-saved-product
                             (env (s03-source-edge-environment prior pins common))
                             (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (old (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p s03-wide-product-argument-words-p
                                        s03-wide-product-stage-p s03-wide-product-accumulator
                                        s03-wide-product-left s03-wide-product-right s03-wide-product-bits
                                        s03-wide-product-result s03-head-contact s03-measured-paths
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs) (:e svar)
                                        member-equal nth cons-equal car-cons cdr-cons default-car default-cdr
                                        (:e equal) (:e zp) (:e binary-+) (:e unsigned-byte-p)
                                        (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-two-wide-product-hold-clocks-preserve-the-saved-operation-result
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (member-equal age '(5 6))
                  (s03-wide-product-slot-controls-p pre age op)
                  (s03-wide-product-stage-p age prior op a b c))
      (s03-wide-product-stage-p (1+ age) next op a b c)))
  :hints (("Goal"
           :use (s03-each-wide-product-contact-is-its-saved-register-word
                 s03-the-represented-product-and-accumulation-are-defined-64-bit-words
                 (:instance stories260k-fit03-a-measured-product-hold-clock-preserves-the-known-result
                             (env (s03-source-edge-environment prior pins common))
                             (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (product (s03-head-contact "product" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (old (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p s03-wide-product-argument-words-p
                                        s03-wide-product-stage-p s03-wide-product-accumulator
                                        s03-wide-product-left s03-wide-product-right s03-wide-product-bits
                                        s03-wide-product-result s03-head-contact s03-measured-paths
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs) (:e svar)
                                        member-equal nth cons-equal car-cons cdr-cons default-car default-cdr
                                        (:e equal) (:e zp) (:e binary-+) (:e unsigned-byte-p)
                                        (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-wide-product-retirement-selects-the-saved-operation-result
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-wide-product-slot-controls-p pre 7 op)
                  (s03-wide-product-stage-p 7 prior op a b c))
      (equal (s03-head-contact "result" pre) (s03-wide-product-result op a b c))))
  :hints (("Goal"
           :use (s03-each-wide-product-contact-is-its-saved-register-word
                 s03-the-represented-product-and-accumulation-are-defined-64-bit-words
                 (:instance stories260k-fit03-a-measured-product-result-selects-the-known-saved-word
                             (env (s03-source-edge-environment prior pins common))
                             (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (simple (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                             (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-wide-product-slot-controls-p s03-wide-product-argument-words-p
                                        s03-wide-product-stage-p s03-wide-product-accumulator
                                        s03-wide-product-left s03-wide-product-right s03-wide-product-bits
                                        s03-wide-product-result s03-head-contact s03-measured-paths
                                        (:e s260-pipeline-inputs) (:e s260-pipeline-outputs) (:e svar)
                                        member-equal nth cons-equal car-cons cdr-cons default-car default-cdr
                                        (:e equal) (:e zp) (:e binary-+) (:e unsigned-byte-p)
                                        (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
