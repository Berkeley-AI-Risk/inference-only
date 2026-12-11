(in-package "SV")
(include-book "source-final-normalization-issue-recipes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-layer-normalization-argument-role (pc)
  (cond ((and (natp pc) (<= 2 pc) (<= pc 9)) (+ 88 pc))
        ((and (natp pc) (<= 59 pc) (<= pc 66)) (+ 31 pc))
        (t nil)))

(local (defthmd s03-the-layer-normalization-slots-use-the-same-operand-selectors-as-the-corresponding-head-slots
  (implies (member-equal pc '(2 3 4 5 6 7 8 9 59 60 61 62 63 64 65 66))
    (equal (s260-instruction-arguments pc)
           (s260-instruction-arguments (s03-layer-normalization-argument-role pc))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s260-instruction-arguments)
                                        (:e s03-layer-normalization-argument-role) (:e equal))
                                      (theory 'minimal-theory))))))

; Only the operand selectors are shared. In particular, the selected ROM
; word comes from the layer-specific physical weight address.
(defthm stories260k-fit03-the-actual-layer-normalization-issue-ports-select-the-operands-for-their-rms-instruction
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       (role (s03-layer-normalization-argument-role pc)))
    (implies (member-equal pc '(2 3 4 5 6 7 8 9 59 60 61 62 63 64 65 66))
      (equal (s03-measured-paths (s260-operand-outputs) pre)
             (svexlist-eval (s260-instruction-arguments role) (s03-pre-head-operand-bindings pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-the-layer-normalization-slots-use-the-same-operand-selectors-as-the-corresponding-head-slots
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(member-equal (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-layer-rms-square-bias-root-and-gain-recipes-have-the-expected-signed-arguments
  (implies (member-equal role '(91 92 93 94 95))
    (equal (svexlist-eval (s260-instruction-arguments role) (s03-pre-head-operand-bindings pre))
           (s03-final-normalization-port-argument-words
             role (s03-head-contact "x_q" pre) (s03-head-contact "weight_q" pre)
             (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
             (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              s03-final-normalization-port-argument-words s03-normalization-sign-extend-to-issue
                              (:e s260-operand-paths) (:e s260-operand-sources) member-equal
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(defthm stories260k-fit03-layer-square-bias-root-and-gain-issue-ports-carry-the-physical-signed-operands
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre))
       (role (s03-layer-normalization-argument-role pc)))
    (implies (member-equal pc '(3 4 5 6 7 60 61 62 63 64))
      (equal (s03-measured-paths (s260-operand-outputs) pre)
             (s03-final-normalization-port-argument-words
               role (s03-head-contact "x_q" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
               (s03-head-contact "a_operand" pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-actual-layer-normalization-issue-ports-select-the-operands-for-their-rms-instruction
                 (:instance s03-the-layer-rms-square-bias-root-and-gain-recipes-have-the-expected-signed-arguments
                            (role (s03-layer-normalization-argument-role (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
