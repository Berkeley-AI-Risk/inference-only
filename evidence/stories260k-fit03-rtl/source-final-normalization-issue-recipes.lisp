(in-package "SV")
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-normalization-sign-extend-to-issue (width word)
  (4vec-concat 64 (4vec-sign-ext width word) 0))

(defund s03-final-normalization-port-argument-words (pc x gain sum den a)
  (case pc
    (91 (list (s03-normalization-sign-extend-to-issue 48 sum)
              (s03-normalization-sign-extend-to-issue 16 x)
              (s03-normalization-sign-extend-to-issue 16 x) 0))
    (92 (list 10737 (s03-normalization-sign-extend-to-issue 48 sum) 256 0))
    (93 (list (s03-normalization-sign-extend-to-issue 48 den) 0 0 0))
    (94 (list (s03-normalization-sign-extend-to-issue 16 x)
              (s03-normalization-sign-extend-to-issue 10 gain) 0 0))
    (95 (list (4vec-concat 64 a 0) 512 0 0))
    (otherwise nil)))

(local (defthmd s03-the-final-normalization-circuit-recipes-choose-the-correct-signed-buses
  (implies (member-equal pc '(91 92 93 94 95))
    (equal (svexlist-eval (s260-instruction-arguments pc) (s03-pre-head-operand-bindings pre))
           (s03-final-normalization-port-argument-words
             pc (s03-head-contact "x_q" pre) (s03-head-contact "weight_q" pre)
             (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
             (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              s03-final-normalization-port-argument-words s03-normalization-sign-extend-to-issue
                              (:e s260-operand-paths) (:e s260-operand-sources) member-equal
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(defthm stories260k-fit03-the-final-square-bias-root-and-gain-recipes-drive-the-actual-issue-arguments
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre)))
    (implies (member-equal pc '(91 92 93 94 95))
      (equal (s03-measured-paths (s260-operand-outputs) pre)
             (s03-final-normalization-port-argument-words
               pc (s03-head-contact "x_q" pre) (s03-head-contact "weight_q" pre)
               (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
               (s03-head-contact "a_operand" pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-the-final-normalization-circuit-recipes-choose-the-correct-signed-buses
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(member-equal (:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-final-normalization-issue-sign-extension-recovers-a-fitting-reference-operand
  (implies (and (posp width) (<= width 64) (signed-byte-p width value))
    (equal (s03-normalization-sign-extend-to-issue width (loghead width value))
           (loghead 64 value)))
  :hints (("Goal" :in-theory (enable s03-normalization-sign-extend-to-issue
                                    4vec-sign-ext 4vec-concat 4vec->upper 4vec->lower
                                    4vec 2vec-p 2vec->val bitops::loghead-identity
                                    acl2::logext-identity)))
  :rule-classes nil)
