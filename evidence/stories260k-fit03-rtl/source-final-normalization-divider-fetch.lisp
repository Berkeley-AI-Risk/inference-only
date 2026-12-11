(in-package "SV")
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-final-divider-scalars-are-the-third-and-fourth-observed-words
  (let ((stored (s03-measured-paths (s03-scalar-contacts t) pre))
        (operands (s03-measured-paths (s03-scalar-contacts nil) pre)))
    (and (equal (nth 2 stored) (s03-head-contact "den_q" pre))
         (equal (nth 3 stored) (s03-head-contact "a_q" pre))
         (equal (nth 2 operands) (s03-head-contact "den_operand" pre))
         (equal (nth 3 operands) (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-final-divider-fetch-environment-binds-the-saved-scalars
  (let ((cuts (s03-scalar-port-environment nil pre)))
    (and (equal (svex-env-lookup "a_fetch" cuts) (s03-head-contact "a_fetch" pre))
         (equal (svex-env-lookup "a_q" cuts) (s03-head-contact "a_q" pre))
         (equal (svex-env-lookup "a_operand" cuts) (s03-head-contact "a_operand" pre))
         (equal (svex-env-lookup "den_fetch" cuts) (s03-head-contact "den_fetch" pre))
         (equal (svex-env-lookup "den_q" cuts) (s03-head-contact "den_q" pre))
         (equal (svex-env-lookup "den_operand" cuts) (s03-head-contact "den_operand" pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-numerator-and-divisor-latches-crop-the-fetched-or-held-source-words
  (implies (and (bitp fetch)
                (equal (svex-env-lookup "a_fetch" cuts) fetch)
                (equal (svex-env-lookup "den_fetch" cuts) fetch))
    (let ((latched (svexlist-eval (s03-scalar-source-expressions nil) cuts)))
      (and (equal (nth 3 latched)
                  (4vec-concat 64 (svex-env-lookup (if (equal fetch 1) "a_q" "a_operand") cuts) 0))
           (equal (nth 2 latched)
                  (4vec-concat 48 (svex-env-lookup (if (equal fetch 1) "den_q" "den_operand") cuts) 0)))))
  :hints (("Goal" :cases ((equal fetch 1))
           :in-theory (enable (:e s03-scalar-source-expressions) nth bitp
                              svexlist-eval svex-eval svex-apply 4vec-?* 3vec-?*)))))

(local (defthmd s03-a-defined-unsigned-divider-scalar-is-unchanged-by-its-latch-width
  (implies (unsigned-byte-p width word) (equal (4vec-concat width word 0) word))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(defthm stories260k-fit03-the-final-divider-fetch-captures-the-saved-numerator-and-divisor-and-subsequent-clocks-hold-them
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (words (s03-saved-scalar-words (equal age 0) prior)))
    (implies (and (unsigned-byte-p 7 age)
                  (unsigned-byte-p 48 (nth 2 words)) (unsigned-byte-p 64 (nth 3 words))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list 96 age 1)))
      (and (equal (nth 2 (s03-saved-scalar-words nil next)) (nth 2 words))
           (equal (nth 3 (s03-saved-scalar-words nil next)) (nth 3 words)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-final-normalization-clocks-fetch-only-the-reference-scalar-operands-at-slot-entry
                            (env (s03-source-edge-environment prior pins common)) (pc 96) (live 1))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance s03-the-final-divider-scalars-are-the-third-and-fourth-observed-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-final-divider-fetch-environment-binds-the-saved-scalars
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-numerator-and-divisor-latches-crop-the-fetched-or-held-source-words
                            (fetch (if (equal age 0) 1 0))
                            (cuts (s03-scalar-port-environment nil (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) (:e <) (:e bitp) (:e booleanp)
                                        (:e unsigned-byte-p) (:e member-equal) cons-equal car-cons cdr-cons
                                        s03-a-defined-unsigned-divider-scalar-is-unchanged-by-its-latch-width)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-final-divider-issue-recipe-selects-a-and-sign-extended-den
  (let ((args (svexlist-eval (s260-instruction-arguments 96) (s03-pre-head-operand-bindings pre))))
    (and (equal (nth 0 args) (4vec-concat 64 (s03-head-contact "a_operand" pre) 0))
         (equal (nth 1 args)
                (4vec-concat 64 (4vec-sign-ext 48 (s03-head-contact "den_operand" pre)) 0))))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(defthm stories260k-fit03-the-final-divider-issue-ports-read-the-physical-captured-numerator-and-divisor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (words (s03-saved-scalar-words nil prior)))
    (implies (equal (s03-head-contact "pc" pre) 96)
      (and (equal (s03-head-contact "arg0" pre) (4vec-concat 64 (nth 3 words) 0))
           (equal (s03-head-contact "arg1" pre)
                  (4vec-concat 64 (4vec-sign-ext 48 (nth 2 words)) 0)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-final-divider-issue-recipe-selects-a-and-sign-extended-den
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-final-divider-scalars-are-the-third-and-fourth-observed-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-operand-outputs)
                                        (:e svar) (:e natp) (:e <) (:e booleanp) car-cons cdr-cons nth
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
