(in-package "SV")
(include-book "source-fast-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-row-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-simple-pipeline-saturates-the-signed-normalization-quotient
  (implies (unsigned-byte-p 64 quotient)
    (equal (s260-pipeline-values :simple
                                (list 1 0 10 quotient arg1 arg2 arg3 weight exponential old))
           (list (loghead 64 (acl2::tp-value :sat (list (list :a (logext 64 quotient))))))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-simple-pipeline-keeps-a-defined-word-without-an-issue
  (implies (unsigned-byte-p 64 word)
    (equal (s260-pipeline-values :simple
                                (list 0 multiply op arg0 arg1 arg2 arg3 weight exponential word))
           (list word)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-result-mux-selects-the-saved-simple-value-for-saturation
  (implies (unsigned-byte-p 64 word)
    (equal (s260-pipeline-values :result (list 10 mac quotient root word)) (list word)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-alu-saturation-issue-computes-the-reference-normalization-word
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 64 quotient)
                  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
                         (list 1 0 10 quotient arg1 arg2 arg3 weight exponential old)))
      (equal (s03-measured-paths (s260-pipeline-outputs :simple) post)
             (list (loghead 64 (acl2::tp-value :sat (list (list :a (logext 64 quotient)))))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :simple))
                 s03-the-simple-pipeline-saturates-the-signed-normalization-quotient)
           :in-theory (union-theories '((:e member-eq) (:e member-equal) (:e eq) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-measured-simple-alu-preserves-the-saturated-word-until-it-is-selected
  (b* (((mv & pre post) (s03-work-edge env)))
    (and (implies (and (unsigned-byte-p 64 word)
                       (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
                              (list 0 multiply op arg0 arg1 arg2 arg3 weight exponential word)))
           (equal (s03-measured-paths (s260-pipeline-outputs :simple) post) (list word)))
         (implies (and (unsigned-byte-p 64 word)
                       (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                              (list 10 mac quotient root word)))
           (equal (s03-measured-paths (s260-pipeline-outputs :result) pre) (list word)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :simple))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :result))
                 s03-the-simple-pipeline-keeps-a-defined-word-without-an-issue
                 s03-the-result-mux-selects-the-saved-simple-value-for-saturation)
           :in-theory (union-theories '((:e member-eq) (:e member-equal) (:e eq) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
