(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fast-pipeline" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-fit03-fast-pipeline-check-p (group)
  (if (eq group :result)
      (s03-pre-probe-cut-p (s260-pipeline-input-fields group) (s260-pipeline-inputs group)
                           (s260-pipeline-outputs group) (s260-pipeline-eqs group))
    (s03-post-probe-cut-p (s260-pipeline-input-fields group) (s260-pipeline-inputs group)
                          (s260-pipeline-outputs group) (s260-pipeline-eqs group))))

(local (defthmd s03-each-fit03-pipeline-contact-group-matches-the-shared-source-expressions
  (implies (member-eq group *s260-pipeline-groups*) (s03-fit03-fast-pipeline-check-p group))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-fit03-fast-pipeline-check-p) member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
  (implies (member-eq group *s260-pipeline-groups*)
    (b* (((mv & pre post) (s03-work-edge env))
         (out (if (eq group :result) pre post)))
      (equal (s03-measured-paths (s260-pipeline-outputs group) out)
             (s260-pipeline-values group (s03-measured-paths (s260-pipeline-inputs group) pre)))))
  :hints (("Goal"
           :use (s03-each-fit03-pipeline-contact-group-matches-the-shared-source-expressions
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals (s260-pipeline-input-fields group)) (inputs (s260-pipeline-inputs group))
                            (outputs (s260-pipeline-outputs group)) (expressions (s260-pipeline-eqs group)))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (locals (s260-pipeline-input-fields group)) (inputs (s260-pipeline-inputs group))
                            (outputs (s260-pipeline-outputs group)) (expressions (s260-pipeline-eqs group))))
           :in-theory (union-theories '(s03-fit03-fast-pipeline-check-p s260-pipeline-values)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-w10-product-inputs* '(("core" . "coefficient") ("core" . "activation")))

(local (defthmd s03-fit03-w10-multiplier-connects-the-shared-source-product-to-the-measured-inputs
  (s03-pre-probe-cut-p '("weight" "activation") *s03-w10-product-inputs*
                       '(("core" . "w10_product")) (list *s260-w10-signed-product*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(defthm stories260k-fit03-measured-w10-lane-returns-the-signed-coefficient-activation-product
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-w10-product-inputs* pre) (list weight activation))
                  (integerp weight) (integerp activation))
      (equal (s03-measured-paths '(("core" . "w10_product")) pre)
             (list (loghead 26 (* (logext 10 weight) (logext 16 activation)))))))
  :hints (("Goal"
           :use (s03-fit03-w10-multiplier-connects-the-shared-source-product-to-the-measured-inputs
                 s260-eval-w10-product
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("weight" "activation")) (inputs *s03-w10-product-inputs*)
                            (outputs '(("core" . "w10_product"))) (expressions (list *s260-w10-signed-product*))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
