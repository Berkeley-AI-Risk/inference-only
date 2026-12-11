(in-package "SV")
(include-book "source-final-normalization-wide-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-retiring-a-reference-word-stores-the-destination-width
  (implies (and (natp width) (<= width 64))
    (equal (4vec-concat width (loghead 64 reference) 0) (loghead width reference)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2)))))

(defthm stories260k-fit03-each-complete-final-normalization-wide-product-retires-its-reference-word-to-the-physical-scalar
  (b* ((cursor (list 1 0 pc 2 lane 0 0 0 pos pos))
       (op (s03-final-normalization-opcode pc))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
       (before-retire (s03-service-state-after-pins pins prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (scalars (s03-normalization-scalars t next))
       (reference (acl2::tp-value (nth op *s14-operation-order*) (list (list nil x) (list nil y) (list nil z)))))
    (implies (and (member-equal pc '(91 92 94 95))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (len pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (s03-wide-reference-operands-fit-p op x y z)
                  (s03-wide-product-argument-words-p issue op (loghead 64 x) (loghead 64 y) (loghead 64 z)))
      (and (equal (s03-head-contact "result" retire) (loghead 64 reference))
           (implies (equal pc 91) (equal (nth 0 scalars) (loghead 48 reference)))
           (implies (equal pc 92) (equal (nth 1 scalars) (loghead 48 reference)))
           (implies (member-equal pc '(94 95)) (equal (nth 2 scalars) (loghead 64 reference)))
           (equal (s03-pre-head-saved-cursor next)
                  (s03-final-normalization-cursor-successor pc 7 lane pos))
           (s14-progress-domain (s03-final-normalization-cursor-successor pc 7 lane pos)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-final-wide-product-prefix-follows-its-measured-clock-controls-through-age-seven
                            (age 2) (a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z)))
                 (:instance stories260k-fit03-a-released-final-normalization-wide-product-clock-establishes-the-live-slot-controls
                            (age 7) (pins retire-pin) (prior (s03-service-state-after-pins pins prior common)))
                 (:instance stories260k-fit03-the-complete-wide-product-slot-retires-the-reference-result-for-fitting-operands
                            (op (s03-final-normalization-opcode pc)) (issue-and-work pins) (initial prior))
                 (:instance stories260k-fit03-the-final-normalization-scalar-stores-write-the-measured-result-and-frame-other-words
                            (pins retire-pin) (prior (s03-service-state-after-pins pins prior common)))
                 (:instance s03-retiring-a-reference-word-stores-the-destination-width
                            (width 48)
                            (reference (acl2::tp-value (nth (s03-final-normalization-opcode pc) *s14-operation-order*)
                                         (list (list nil x) (list nil y) (list nil z)))))
                 (:instance s03-retiring-a-reference-word-stores-the-destination-width
                            (width 64)
                            (reference (acl2::tp-value (nth (s03-final-normalization-opcode pc) *s14-operation-order*)
                                         (list (list nil x) (list nil y) (list nil z))))))
           :in-theory (union-theories '(member-equal nth car-cons cdr-cons (:e equal) (:e zp) (:e bitp)
                                        (:e <) (:e natp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
