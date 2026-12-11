(in-package "SV")
(include-book "source-sampled-pre-head-simple-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-simple-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-supported-simple-operand-is-a-literal-array-or-single-scalar
  (implies (s03-simple-issue-operand-supported-p operand)
    (or (integerp operand)
        (s03-ordinary-reference-bank-row (car operand))
        (and (s03-scalar-bank-row (car operand)) (equal operand (list (car operand))))))
  :hints (("Goal" :in-theory (enable s03-simple-issue-operand-supported-p)))))

(local (defthmd s03-a-pre-head-transaction-uses-its-static-template-operator
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (car tx) (car (nth pc *s14-pc-insns*)))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments)
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-required-simple-issue-word-agrees-with-its-sampled-reference-argument
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (value (cadr (nth arg (cadr tx)))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (posp pc) (< pc 98)
                  (natp arg) (< arg 4) (< arg (s03-simple-issue-argument-count (car tx)))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (s03-signed-issue-word-agrees-p value (nth arg (s03-measured-paths (s260-operand-outputs) issue)))))
  :hints (("Goal"
           :use ((:instance s03-a-pre-head-transaction-uses-its-static-template-operator
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 s03-every-fitted-pre-head-simple-issue-operand-after-the-tape-intake-has-a-checked-source
                 (:instance s03-a-supported-simple-operand-is-a-literal-array-or-single-scalar
                            (operand (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance stories260k-fit03-the-numbered-sampled-literal-argument-is-the-physical-issued-value
                            (rom (acl2::stories260k-fixed-rom)))
                 stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value
                 stories260k-fit03-the-numbered-sampled-scalar-argument-is-the-physical-issued-value)
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        s03-signed-issue-word-agrees-p posp natp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-first-three-measured-operand-slots-are-the-simple-issue-contacts
  (let ((arguments (s03-measured-paths (s260-operand-outputs) pre)))
    (and (equal (nth 0 arguments) (s03-head-contact "arg0" pre))
         (equal (nth 1 arguments) (s03-head-contact "arg1" pre))
         (equal (nth 2 arguments) (s03-head-contact "arg2" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(local (defthmd s03-signed-numbered-arguments-establish-the-simple-issue-contract
  (let ((count (s03-simple-issue-argument-count op)))
    (implies (and (posp count)
                  (s03-signed-issue-word-agrees-p (cadr (nth 0 args)) a)
                  (implies (< 1 count) (s03-signed-issue-word-agrees-p (cadr (nth 1 args)) b))
                  (implies (< 2 count) (s03-signed-issue-word-agrees-p (cadr (nth 2 args)) c)))
      (s03-simple-reference-arguments-agree-p op args a b c)))
  :hints (("Goal"
           :in-theory (enable s03-simple-issue-argument-count s03-simple-reference-arguments-agree-p
                              nth)
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-simple-instruction-issues-the-sampled-reference-operands
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (posp pc) (< pc 98)
                  (posp (s03-simple-issue-argument-count (car tx)))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (s03-simple-reference-arguments-agree-p (car tx) (cadr tx)
        (s03-head-contact "arg0" issue) (s03-head-contact "arg1" issue) (s03-head-contact "arg2" issue))))
  :hints (("Goal"
           :use ((:instance s03-a-required-simple-issue-word-agrees-with-its-sampled-reference-argument (arg 0))
                 (:instance s03-a-required-simple-issue-word-agrees-with-its-sampled-reference-argument (arg 1))
                 (:instance s03-a-required-simple-issue-word-agrees-with-its-sampled-reference-argument (arg 2))
                 (:instance s03-the-first-three-measured-operand-slots-are-the-simple-issue-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    issue-pin (s260-source-configuration))))))
                 (:instance s03-signed-numbered-arguments-establish-the-simple-issue-contract
                            (op (car (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (args (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (a (nth 0 (s03-measured-paths (s260-operand-outputs) (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    issue-pin (s260-source-configuration)))))))
                            (b (nth 1 (s03-measured-paths (s260-operand-outputs) (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    issue-pin (s260-source-configuration)))))))
                            (c (nth 2 (s03-measured-paths (s260-operand-outputs) (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    issue-pin (s260-source-configuration)))))))))
           :in-theory (union-theories '(nth posp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
