(in-package "SV")
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-logit-issue-expression-sign-extends-its-three-source-inputs
  (implies (and (unsigned-byte-p 40 dot) (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation))
    (equal (svexlist-eval *s03-expected-logit-arg-words*
                         (pairlis$ '("pc" "logit_q" "weight_q" "n_q") (list 99 dot weight activation)))
           (list (loghead 64 (logext 40 dot)) (loghead 64 (logext 10 weight)) (loghead 64 (logext 16 activation)))))
  :rule-classes nil))

(local (defthmd s03-the-logit-issue-inputs-read-the-three-physical-operand-registers
  (implies (and (s03-released-tied-logit-clock-p pre 2 row col)
                (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved))
    (equal (s03-measured-paths *s03-logit-operand-register-paths* pre)
           (list 99 (nth 0 saved) (nth 1 saved) (nth 2 saved))))
  :hints (("Goal"
           :in-theory (enable s03-released-tied-logit-clock-p s03-released-head-state-p s03-measured-paths nth)))))

(local (defthmd s03-the-logit-issue-cut-reads-the-signed-combinational-arguments
  (implies (and (equal (s03-measured-paths *s03-tied-logit-pipeline-controls* pre) '(1 1 1 6 1 2))
                (equal (s03-measured-paths *s03-logit-arg-paths* pre) (list arg0 arg1 arg2)))
    (equal (s03-measured-paths (s260-pipeline-inputs :multiply-inputs) pre)
           (list 1 1 1 6 arg0 arg1 arg2
                 (s03-head-contact "activation" pre) (s03-head-contact "coefficient" pre)
                 (s03-head-contact "mul_a" pre) (s03-head-contact "mul_b" pre) (s03-head-contact "accumulator" pre))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact s260-pipeline-inputs)))))

(local (fgl::def-fgl-thm s03-the-saved-operand-widths-discard-only-the-sign-extension
  (implies (and (unsigned-byte-p 10 coeff) (unsigned-byte-p 16 activation))
    (and (equal (loghead 10 (loghead 64 (logext 10 coeff))) coeff)
         (equal (loghead 16 (loghead 64 (logext 16 activation))) activation)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-tied-logit-issue-edge-captures-its-saved-dot-and-trained-input-words
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (before (s03-physical-head-mac-registers prior))
       (after (s03-physical-head-mac-registers next))
       (dot (nth 0 before)) (weight (nth 1 before)) (activation (nth 2 before)))
    (implies (and (s03-released-tied-logit-clock-p pre 2 row col)
                  (unsigned-byte-p 40 dot) (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation))
      (equal (list (nth 3 after) (nth 4 after) (nth 5 after))
             (list activation weight (loghead 64 (logext 40 dot))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                 (:instance s03-released-tied-logit-clock-has-the-active-pipeline-controls
                            (env (s03-source-edge-environment prior pins common)) (age 2))
                 (:instance s03-the-logit-issue-inputs-read-the-three-physical-operand-registers
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-physical-head-mac-registers prior)))
                 (:instance stories260k-fit03-the-measured-logit-mac-reads-its-saved-dot-coefficient-and-activation
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-logit-issue-expression-sign-extends-its-three-source-inputs
                            (dot (nth 0 (s03-physical-head-mac-registers prior)))
                            (weight (nth 1 (s03-physical-head-mac-registers prior)))
                            (activation (nth 2 (s03-physical-head-mac-registers prior))))
                 (:instance s03-the-logit-issue-cut-reads-the-signed-combinational-arguments
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (arg0 (loghead 64 (logext 40 (nth 0 (s03-physical-head-mac-registers prior)))))
                            (arg1 (loghead 64 (logext 10 (nth 1 (s03-physical-head-mac-registers prior)))))
                            (arg2 (loghead 64 (logext 16 (nth 2 (s03-physical-head-mac-registers prior))))))
                 (:instance stories260k-fit03-the-mac-issue-clock-saves-the-measured-accumulator-coefficient-and-activation
                            (a (loghead 64 (logext 40 (nth 0 (s03-physical-head-mac-registers prior)))))
                            (b (loghead 64 (logext 10 (nth 1 (s03-physical-head-mac-registers prior)))))
                            (c (loghead 64 (logext 16 (nth 2 (s03-physical-head-mac-registers prior)))))
                            (act (s03-head-contact "activation" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (coeff (s03-head-contact "coefficient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (x (s03-head-contact "mul_a" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (y (s03-head-contact "mul_b" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (acc (s03-head-contact "accumulator" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-the-saved-operand-widths-discard-only-the-sign-extension
                            (coeff (nth 1 (s03-physical-head-mac-registers prior)))
                            (activation (nth 2 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '(car-cons cdr-cons (:e pairlis$) (:e nth) (:e equal) cons-equal
                                        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
