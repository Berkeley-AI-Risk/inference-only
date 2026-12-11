(in-package "SV")
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-physical-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-opening-copy-recipe-sign-extends-the-physical-tape-read
  (equal (car (svexlist-eval (s260-instruction-arguments 0) (s03-pre-head-operand-bindings pre)))
         (4vec-concat 64 (4vec-sign-ext 10 (s03-head-contact "tape_data" pre)) 0))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(local (defthmd s03-the-measured-tape-input-reads-the-physical-saved-tape-word
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (equal (s03-head-contact "tape_data" pre) (s03-saved-tape-fetch prior)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-fetch-paths*)))
           :in-theory (union-theories '(s03-saved-tape-fetch s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-a-nine-bit-token-is-unchanged-by-the-copy-sign-extension
  (implies (unsigned-byte-p 9 token)
    (and (equal (4vec-concat 64 (4vec-sign-ext 10 token) 0) token)
         (unsigned-byte-p 64 token)
         (equal (loghead 64 (s260-fast-reference :copy token 0 0 0 0 0)) token)))
  :rule-classes nil))

(defthmd s03-the-opening-simple-issue-and-result-mux-read-their-measured-input-groups
  (and (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
              (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)
                    (s03-head-contact "op" pre) (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre)
                    (s03-head-contact "arg2" pre) (s03-head-contact "arg3" pre) (s03-head-contact "weight_q" pre)
                    (s03-head-contact "exp_value" pre) (s03-head-contact "simple_value" pre)))
       (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
              (list (s03-head-contact "op" pre) (s03-head-contact "mac_value" pre)
                    (s03-head-contact "quotient" pre) (s03-head-contact "root_value" pre)
                    (s03-head-contact "simple_value" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact (:e s260-pipeline-inputs)))))

(defthm stories260k-fit03-a-physical-copy-issue-captures-the-saved-tape-token-in-the-simple-alu
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (token (s03-saved-tape-fetch prior)))
    (implies (and (unsigned-byte-p 9 token) (equal (s03-head-contact "pc" pre) 0)
                  (equal (s03-head-contact "op" pre) 0) (equal (s03-head-contact "issue" pre) 1)
                  (equal (s03-head-contact "multiply" pre) 0))
      (equal (s03-saved-simple-alu-word next) token)))
  :hints (("Goal"
           :use (s03-the-measured-tape-input-reads-the-physical-saved-tape-word
                 (:instance s03-a-nine-bit-token-is-unchanged-by-the-copy-sign-extension (token (s03-saved-tape-fetch prior)))
                 (:instance stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-opening-copy-recipe-sign-extends-the-physical-tape-read
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-opening-simple-issue-and-result-mux-read-their-measured-input-groups
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
                            (code 0) (a (s03-saved-tape-fetch prior))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (stale (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact s03-measured-paths s260-fast-needed-p s260-fast-reference
                                          acl2::tp-value (:e svar) (:e s260-operand-outputs) (:e natp) (:e <)
                                          nth (:e zp) (:e binary-+) (:e unsigned-byte-p) (:e bitp) (:e equal) (:e member-equal)
                                          cons-equal car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-a-physical-embedding-issue-saves-the-sign-extended-trained-weight-in-the-simple-alu
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (weight (s03-head-contact "weight_q" pre)))
    (implies (and (unsigned-byte-p 10 weight) (equal (s03-head-contact "op" pre) 1)
                  (equal (s03-head-contact "issue" pre) 1) (equal (s03-head-contact "multiply" pre) 0))
      (equal (s03-saved-simple-alu-word next) (loghead 64 (logext 10 weight)))))
  :hints (("Goal"
           :use ((:instance s03-the-opening-simple-issue-and-result-mux-read-their-measured-input-groups
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
                            (code 1)
                            (a (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (b (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (c (s03-head-contact "arg2" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (d (s03-head-contact "arg3" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (w10 (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (exp (s03-head-contact "exp_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (stale (s03-head-contact "simple_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s260-fast-needed-p s260-fast-reference nth car-cons cdr-cons
                                        (:e unsigned-byte-p) (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
