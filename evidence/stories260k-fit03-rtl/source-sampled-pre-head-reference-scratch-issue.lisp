(in-package "SV")
(include-book "source-sampled-pre-head-ordinary-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-reference-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-issued-ordinary-scratch-operand-encodes-the-active-sampled-reference-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (row (s03-ordinary-reference-bank-row (car template)))
       (key (acl2::tp-address template (cadr decoded)))
       (word (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil)))
    (implies (and row (natp arg) (< arg 4) (< arg (len operands))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-issue-vector-encodes-each-ordinary-argument-of-the-active-sampled-transaction
                            (common (s260-source-configuration)) (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
                            (age 0) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
