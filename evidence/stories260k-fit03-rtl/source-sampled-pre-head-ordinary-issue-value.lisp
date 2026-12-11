(in-package "SV")
(include-book "source-sampled-pre-head-reference-scratch-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-reference-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (argument (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
       (value (cadr argument)))
    (implies (and (s03-ordinary-reference-bank-row (car (nth arg operands)))
                  (natp arg) (< arg 4) (< arg (len operands))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (signed-byte-p 64 value)
           (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 value)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-issued-ordinary-scratch-operand-encodes-the-active-sampled-reference-word
                 (:instance s03-the-numbered-ordinary-sampled-argument-is-its-signed-scratch-word
                            (age 0) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
