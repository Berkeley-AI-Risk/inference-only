(in-package "SV")
(include-book "source-pre-head-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-layer-normalization-product-opcode (pc)
  (cond ((member-equal pc '(3 4 60 61)) 6)
        ((member-equal pc '(6 7 63 64)) 5)
        (t nil)))

(fgl::def-fgl-thm s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos)
                (member-equal pc '(3 4 6 7 60 61 63 64)))
    (and (equal (car (s14-progress-decode pc pos)) (s03-layer-normalization-product-opcode pc))
         (equal (nth 6 (s14-progress-decode pc pos)) 0)))
  :rule-classes nil)

(local (defthmd s03-lower-layer-scalar-crops-of-the-correct-product-match-its-reference-encoding
  (implies (and (natp width) (<= width 64))
    (equal (4vec-concat width (loghead 64 reference) 0) (loghead width reference)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2)))))

(local (defthmd s03-a-released-layer-product-run-presents-the-exact-reference-result-at-its-own-retirement
  (b* ((cursor (list 1 0 pc 2 lane 0 0 ell pos limit))
       (op (s03-layer-normalization-product-opcode pc))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common))))
       (before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (end (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91)))
       (reference (acl2::tp-value (nth op *s14-operation-order*) (list (list nil x) (list nil y) (list nil z)))))
    (implies (and (member-equal pc '(3 4 6 7 60 61 63 64))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (s03-wide-reference-operands-fit-p op x y z)
                  (s03-wide-product-argument-words-p issue op (loghead 64 x) (loghead 64 y) (loghead 64 z)))
      (and (equal (s03-head-contact "result" retire) (loghead 64 reference))
           (equal (s03-head-contact "pc" retire) pc)
           (equal (s03-head-contact "store" retire) 1)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 2 lane 0 0 ell pos limit)))
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance stories260k-fit03-a-released-pre-head-wide-product-follows-its-physical-pipeline-through-age-seven
                            (age 2) (pins work) (i lane) (j 0) (k 0) (a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z)))
                 (:instance stories260k-fit03-a-released-pre-head-wide-product-clock-has-the-measured-issue-store-and-pipeline-controls
                            (age 7) (i lane) (j 0) (k 0) (pins retire-pin)
                            (prior (s03-service-state-after-pins work prior common)))
                 (:instance stories260k-fit03-the-complete-wide-product-slot-retires-the-reference-result-for-fitting-operands
                            (op (s03-layer-normalization-product-opcode pc)) (issue-and-work work) (initial prior)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth len true-listp car-cons cdr-cons
                                          (:e s03-layer-normalization-product-opcode) (:e equal) (:e zp) (:e bitp)
                                          (:e <) (:e natp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-a-complete-layer-wide-product-retires-the-correct-reference-word-to-the-physical-destination
  (b* ((cursor (list 1 0 pc 2 lane 0 0 ell pos limit))
       (op (s03-layer-normalization-product-opcode pc))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car work) common))))
       (before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (end (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91)))
       (scalars (s03-normalization-scalars t next))
       (reference (acl2::tp-value (nth op *s14-operation-order*) (list (list nil x) (list nil y) (list nil z)))))
    (implies (and (member-equal pc '(3 4 6 7 60 61 63 64))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (s03-wide-reference-operands-fit-p op x y z)
                  (s03-wide-product-argument-words-p issue op (loghead 64 x) (loghead 64 y) (loghead 64 z)))
      (and (equal (s03-head-contact "result" retire) (loghead 64 reference))
           (implies (member-equal pc '(3 60)) (equal (nth 0 scalars) (loghead 48 reference)))
           (implies (member-equal pc '(4 61)) (equal (nth 1 scalars) (loghead 48 reference)))
           (implies (member-equal pc '(6 7 63 64)) (equal (nth 2 scalars) (loghead 64 reference)))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-a-released-layer-product-run-presents-the-exact-reference-result-at-its-own-retirement
                 (:instance stories260k-fit03-layer-normalization-retirement-writes-only-the-decoded-physical-scalar
                            (pins retire-pin) (prior (s03-service-state-after-pins work prior common)))
                 (:instance s03-lower-layer-scalar-crops-of-the-correct-product-match-its-reference-encoding
                            (width 48)
                            (reference (acl2::tp-value (nth (s03-layer-normalization-product-opcode pc) *s14-operation-order*)
                                         (list (list nil x) (list nil y) (list nil z)))))
                 (:instance s03-lower-layer-scalar-crops-of-the-correct-product-match-its-reference-encoding
                            (width 64)
                            (reference (acl2::tp-value (nth (s03-layer-normalization-product-opcode pc) *s14-operation-order*)
                                         (list (list nil x) (list nil y) (list nil z))))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons (:e bitp) (:e natp) (:e equal) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
