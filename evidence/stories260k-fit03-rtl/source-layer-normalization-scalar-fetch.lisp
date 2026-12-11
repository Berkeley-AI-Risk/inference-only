(in-package "SV")
(include-book "source-final-normalization-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-pre-head-sum-root-and-accumulator-fetch-gates-are-the-actual-source-probes
  (s03-pre-probe-cut-p *s03-normalization-scalar-fetch-locals* *s03-normalization-scalar-fetch-inputs*
                      *s03-normalization-scalar-fetch-outputs* *s03-normalization-scalar-fetch-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-all-pre-head-fetch-enables-for-the-three-normalization-scalars-are-exact
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live))
    (let ((fetching (and (equal age 0) (equal live 1))))
      (equal (svexlist-eval *s03-normalization-scalar-fetch-expressions*
                            (pairlis$ *s03-normalization-scalar-fetch-locals* (list pc age live)))
             (list (if (and fetching (member-equal pc '(3 4 60 61 91 92))) 1 0)
                   (if (and fetching (member-equal pc '(5 8 62 65 93 96))) 1 0)
                   (if (and fetching (member-equal pc '(7 8 9 13 17 21 23 25 31 33 45 48 56 58 64 65 66 70 74 76 79 81 82 87 89 95 96 97))) 1 0)))))
  :rule-classes nil))

(defthm stories260k-fit03-the-pre-head-clocks-fetch-the-sum-denominator-and-accumulator-only-at-their-actual-intake-sites
  (let ((pre (mv-nth 1 (s03-work-edge env)))
        (fetching (and (equal age 0) (equal live 1))))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
      (equal (s03-measured-paths *s03-normalization-scalar-fetch-outputs* pre)
             (list (if (and fetching (member-equal pc '(3 4 60 61 91 92))) 1 0)
                   (if (and fetching (member-equal pc '(5 8 62 65 93 96))) 1 0)
                   (if (and fetching (member-equal pc '(7 8 9 13 17 21 23 25 31 33 45 48 56 58 64 65 66 70 74 76 79 81 82 87 89 95 96 97))) 1 0)))))
  :hints (("Goal"
           :use (s03-the-pre-head-sum-root-and-accumulator-fetch-gates-are-the-actual-source-probes
                 s03-all-pre-head-fetch-enables-for-the-three-normalization-scalars-are-exact
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-normalization-scalar-fetch-locals*)
                            (inputs *s03-normalization-scalar-fetch-inputs*)
                            (outputs *s03-normalization-scalar-fetch-outputs*)
                            (expressions *s03-normalization-scalar-fetch-expressions*)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-layer-normalization-fetch-controls-name-the-physical-gates
  (equal (s03-measured-paths *s03-normalization-scalar-fetch-outputs* pre)
         (list (s03-head-contact "ss_fetch" pre)
               (s03-head-contact "den_fetch" pre)
               (s03-head-contact "a_fetch" pre)))
  :hints (("Goal" :in-theory (e/d (s03-head-contact s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-defined-layer-scalar-word-is-unchanged-at-its-physical-width
  (implies (unsigned-byte-p width word)
    (equal (4vec-concat width word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(defthm stories260k-fit03-a-layer-normalization-clock-latches-the-selected-defined-scalar-only-at-intake
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (values (s03-normalization-scalars (equal age 0) prior))
       (latched (s03-normalization-scalars nil next)))
    (implies (and (member-equal pc '(3 4 5 7 8 9 60 61 62 64 65 66)) (unsigned-byte-p 7 age)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
      (and (implies (and (member-equal pc '(3 4 60 61)) (unsigned-byte-p 48 (nth 0 values)))
                    (equal (nth 0 latched) (nth 0 values)))
           (implies (and (member-equal pc '(5 8 62 65)) (unsigned-byte-p 48 (nth 1 values)))
                    (equal (nth 1 latched) (nth 1 values)))
           (implies (and (member-equal pc '(7 8 9 64 65 66)) (unsigned-byte-p 64 (nth 2 values)))
                    (equal (nth 2 latched) (nth 2 values))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-pre-head-clocks-fetch-the-sum-denominator-and-accumulator-only-at-their-actual-intake-sites
                            (env (s03-source-edge-environment prior pins common)) (live 1))
                 stories260k-fit03-the-final-normalization-operand-latches-follow-the-measured-fetch-gates
                 (:instance s03-the-layer-normalization-fetch-controls-name-the-physical-gates
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :cases ((equal age 0))
           :in-theory (union-theories '(s03-a-defined-layer-scalar-word-is-unchanged-at-its-physical-width
                                        member-equal nth car-cons cdr-cons cons-equal
                                        (:e equal) (:e <) (:e unsigned-byte-p) (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)


(defthm stories260k-fit03-the-two-layer-normalization-intake-clocks-supply-the-physical-sum-denominator-and-accumulator-issue-operands
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (values (s03-normalization-scalars t prior)))
    (implies (and (member-equal pc '(3 4 5 7 8 9 60 61 62 64 65 66))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) (list pc 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) (list pc 1 1)))
      (and (implies (and (member-equal pc '(3 4 60 61)) (unsigned-byte-p 48 (nth 0 values)))
                    (equal (s03-head-contact "ss_operand" issue) (nth 0 values)))
           (implies (and (member-equal pc '(5 8 62 65)) (unsigned-byte-p 48 (nth 1 values)))
                    (equal (s03-head-contact "den_operand" issue) (nth 1 values)))
           (implies (and (member-equal pc '(7 8 9 64 65 66)) (unsigned-byte-p 64 (nth 2 values)))
                    (equal (s03-head-contact "a_operand" issue) (nth 2 values))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-layer-normalization-clock-latches-the-selected-defined-scalar-only-at-intake
                            (age 0) (pins fetch-pin))
                 (:instance stories260k-fit03-a-layer-normalization-clock-latches-the-selected-defined-scalar-only-at-intake
                            (age 1) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                     wait-pin common))))))
           :in-theory (union-theories '(member-equal nth car-cons cdr-cons cons-equal
                                        (:e equal) (:e unsigned-byte-p) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
