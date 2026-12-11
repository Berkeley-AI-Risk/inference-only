(in-package "SV")
(include-book "source-sampled-pre-head-ordinary-issue-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-each-projection-template-takes-ordinary-scratch-operands-on-its-outer-ports
  (let ((operands (cddr (nth pc *s14-pc-insns*))))
    (implies (s03-pre-head-projection-site-p pc)
      (and (natp pc) (< pc 98) (< 0 (len operands)) (< 2 (len operands))
           (s03-ordinary-reference-bank-row (car (nth 0 operands)))
           (s03-ordinary-reference-bank-row (car (nth 2 operands))))))
  :hints (("Goal"
           :in-theory (enable s03-pre-head-projection-site-p s03-ordinary-reference-bank-row)
           :do-not-induct t))))

(local (defthmd s03-a-signed-projection-accumulator-is-an-integer
  (implies (signed-byte-p 64 value) (integerp value))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local (defthmd s03-outer-projection-issue-words-are-the-measured-scratch-slots
  (let ((arguments (s03-measured-paths (s260-operand-outputs) pre)))
    (and (equal (nth 0 arguments) (s03-head-contact "arg0" pre))
         (equal (nth 2 arguments) (s03-head-contact "arg2" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(defthmd s03-the-released-projection-issue-uses-its-sampled-accumulator-and-activation
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (arguments (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (accumulator (cadr (nth 0 arguments)))
       (activation (cadr (nth 2 arguments))))
    (implies (and (s03-pre-head-projection-site-p pc)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (integerp accumulator) (signed-byte-p 16 activation)
           (equal (s03-head-contact "arg0" issue) (loghead 64 accumulator))
           (equal (s03-head-contact "arg2" issue) (loghead 64 activation)))))
  :hints (("Goal"
           :use (s03-each-projection-template-takes-ordinary-scratch-operands-on-its-outer-ports
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value (arg 0))
                 (:instance stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value (arg 2))
                 (:instance s03-the-sampled-reference-activation-fits-the-fitted-sixteen-bit-projection-lane (age 0))
                 (:instance s03-a-signed-projection-accumulator-is-an-integer
                            (value (cadr (nth 0 (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance s03-outer-projection-issue-words-are-the-measured-scratch-slots
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    issue-pin (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons
                                        (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
