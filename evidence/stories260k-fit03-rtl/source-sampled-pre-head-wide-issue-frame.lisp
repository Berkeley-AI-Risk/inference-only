(in-package "SV")
(include-book "source-sampled-pre-head-wide-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wide-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-first-three-wide-issue-words-are-the-physical-numbered-contacts
  (let ((measured (s03-measured-paths (s260-operand-outputs) pre)))
    (and (equal (nth 0 measured) (s03-head-contact "arg0" pre))
         (equal (nth 1 measured) (s03-head-contact "arg1" pre))
         (equal (nth 2 measured) (s03-head-contact "arg2" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(defund s03-wide-numbered-issue-matches-p (arg op args measured)
  (let ((width (s03-wide-product-argument-width op arg))
        (word (cadr (nth arg args))))
    (implies width
      (and (signed-byte-p width word)
           (equal (nth arg measured) (loghead 64 word))))))

(local (defthmd s03-the-first-two-numbered-arguments-are-the-first-two-list-entries
  (and (equal (nth 0 args) (car args))
       (equal (nth 1 args) (cadr args)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-the-numbered-wide-issue-checks-establish-the-pipeline-operand-hypotheses
  (b* ((measured (s03-measured-paths (s260-operand-outputs) issue))
       (op (nth code *s14-operation-order*))
       (a (cadar args))
       (b (cadadr args))
       (c (cadr (nth 2 args))))
    (implies (and (member-equal code '(5 6 7))
                  (s03-wide-numbered-issue-matches-p 0 op args measured)
                  (s03-wide-numbered-issue-matches-p 1 op args measured)
                  (s03-wide-numbered-issue-matches-p 2 op args measured))
      (and (s03-wide-reference-operands-fit-p code a b c)
           (s03-wide-product-argument-words-p issue code (loghead 64 a) (loghead 64 b) (loghead 64 c)))))
  :hints (("Goal"
           :cases ((equal code 5) (equal code 6) (equal code 7))
           :use ((:instance s03-the-first-three-wide-issue-words-are-the-physical-numbered-contacts (pre issue)))
           :in-theory (union-theories '(s03-wide-numbered-issue-matches-p s03-wide-product-argument-words-p
                                        s03-wide-reference-operands-fit-p s03-wide-product-argument-width
                                        bitops::unsigned-byte-p-of-loghead member-equal (:e nth)
                                        s03-the-first-two-numbered-arguments-are-the-first-two-list-entries
                                        car-cons cdr-cons (:e equal) (:e zp) (:e <) (:e nfix)
                                        (:e integerp) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
