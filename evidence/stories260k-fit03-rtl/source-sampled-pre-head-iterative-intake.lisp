(in-package "SV")
(include-book "source-sampled-pre-head-simple-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-simple-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-iterative-issue-argument-count (op)
  (case op (:isqrt 1) (:div 2) (otherwise 0)))

(local (defund s03-the-numbered-iterative-issue-arguments-have-physical-sources-p (pc)
  (let* ((instruction (nth pc *s14-pc-insns*))
         (op (car instruction))
         (arguments (cddr instruction)))
    (and (implies (member-equal op '(:isqrt :div))
           (and (consp arguments) (s03-simple-issue-operand-supported-p (car arguments))))
         (implies (equal op :div)
           (and (consp (cdr arguments)) (s03-simple-issue-operand-supported-p (cadr arguments))))))))

(local (defun s03-the-bounded-iterative-issue-arguments-have-physical-sources-p (count)
  (if (zp count) t
    (and (s03-the-numbered-iterative-issue-arguments-have-physical-sources-p (1- count))
         (s03-the-bounded-iterative-issue-arguments-have-physical-sources-p (1- count))))))

(local (defthmd s03-the-fitted-iterative-operand-table-passes-for-all-pre-head-instructions
  (s03-the-bounded-iterative-issue-arguments-have-physical-sources-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-bounded-iterative-issue-arguments-have-physical-sources-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-bounded-iterative-operand-table-covers-each-pre-head-instruction
  (implies (and (natp pc) (< pc (nfix count))
                (s03-the-bounded-iterative-issue-arguments-have-physical-sources-p count))
    (s03-the-numbered-iterative-issue-arguments-have-physical-sources-p pc))
  :hints (("Goal"
           :induct (s03-the-bounded-iterative-issue-arguments-have-physical-sources-p count)
           :in-theory (e/d (s03-the-bounded-iterative-issue-arguments-have-physical-sources-p)
                           (s03-the-numbered-iterative-issue-arguments-have-physical-sources-p))))))

(local (defthmd s03-iterative-argument-positions-zero-and-one-are-the-first-two-entries
  (and (equal (nth 0 arguments) (car arguments))
       (equal (nth 1 arguments) (cadr arguments)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-each-required-iterative-operand-is-a-named-physical-source
  (b* ((instruction (nth pc *s14-pc-insns*))
       (arguments (cddr instruction))
       (operand (nth arg arguments)))
    (implies (and (natp pc) (< pc 98) (natp arg)
                  (< arg (s03-iterative-issue-argument-count (car instruction))))
      (and (< arg (len arguments))
           (or (integerp operand)
               (s03-ordinary-reference-bank-row (car operand))
               (and (s03-scalar-bank-row (car operand)) (equal operand (list (car operand))))))))
  :hints (("Goal"
           :use (s03-the-fitted-iterative-operand-table-passes-for-all-pre-head-instructions
                 (:instance s03-the-bounded-iterative-operand-table-covers-each-pre-head-instruction
                            (count 98)))
           :cases ((equal arg 0) (equal arg 1))
           :in-theory (e/d (s03-the-numbered-iterative-issue-arguments-have-physical-sources-p
                            s03-iterative-issue-argument-count s03-simple-issue-operand-supported-p
                            s03-iterative-argument-positions-zero-and-one-are-the-first-two-entries len)
                           (nth))
           :do-not-induct t))))

(local (defthmd s03-a-live-iterative-transaction-uses-the-numbered-instruction-operator
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (equal (car tx) (car (nth pc *s14-pc-insns*)))))
  :hints (("Goal"
           :use s03-the-selected-pre-head-template-has-the-numbered-site-arguments
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand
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
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg 4) (< arg (s03-iterative-issue-argument-count (car tx)))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (s03-signed-issue-word-agrees-p value (nth arg (s03-measured-paths (s260-operand-outputs) issue)))))
  :hints (("Goal"
           :use ((:instance s03-a-live-iterative-transaction-uses-the-numbered-instruction-operator
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 s03-each-required-iterative-operand-is-a-named-physical-source
                 (:instance stories260k-fit03-the-numbered-sampled-literal-argument-is-the-physical-issued-value
                            (rom (acl2::stories260k-fixed-rom)))
                 stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value
                 stories260k-fit03-the-numbered-sampled-scalar-argument-is-the-physical-issued-value)
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        s03-signed-issue-word-agrees-p natp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
