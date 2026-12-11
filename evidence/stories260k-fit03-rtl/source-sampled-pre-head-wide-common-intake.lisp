(in-package "SV")
(include-book "source-pre-head-wide-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-ordinary-issue-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-trained-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-numbered-cache-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-the-classified-wide-operand-identifies-its-underlying-source
  (let ((source (s03-wide-product-operand-source pc arg template))
        (bank (car template)))
    (and (implies (eq source :literal) (integerp template))
         (implies (eq source :ordinary) (s03-ordinary-reference-bank-row bank))
         (implies (eq source :scalar)
           (and (s03-scalar-bank-row bank) (equal template (list bank))))
         (implies (eq source :trained)
           (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (equal arg 1)))
         (implies (eq source :cache)
           (and (equal arg 2) (member-equal bank '(:kc :vc))
                (equal pc (if (eq bank :kc) 43 51))))))
  :hints (("Goal" :in-theory (enable s03-wide-product-operand-source)))
  :rule-classes nil))

(local (defmacro s03-prove-one-common-wide-source (name kind property source-theorem)
  `(defthm ,name
     (b* ((common (s260-source-configuration))
          (rom (acl2::stories260k-fixed-rom))
          ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
          ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
          ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
          (entry (list 1 0 pc 0 i j k ell pos limit))
          (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
          (template (nth arg operands))
          (argument (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
          (word (cadr argument)))
       (implies (and (eq (s03-wide-product-operand-source pc arg template) ,kind)
                     (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                     (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                     (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                     (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                     (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                     (natp arg) (< arg 4) (< arg (len operands))
                     (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                     (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                     (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
         (and (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word))
              ,property)))
     :hints (("Goal"
              :use ((:instance s03-the-classified-wide-operand-identifies-its-underlying-source
                               (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                    ,source-theorem)
              :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                           member-equal (:e equal) car-cons cdr-cons)
                                         (theory 'minimal-theory))
              :do-not '(preprocess)
              :do-not-induct t))
     :rule-classes nil)))

(local (s03-prove-one-common-wide-source
  s03-the-numbered-wide-literal-is-its-physical-issued-word :literal
  (equal word template)
  (:instance stories260k-fit03-the-numbered-sampled-literal-argument-is-the-physical-issued-value
             (rom (acl2::stories260k-fixed-rom)))))

(local (s03-prove-one-common-wide-source
  s03-the-numbered-wide-scratch-read-is-its-physical-issued-word :ordinary t
  stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value))

(local (s03-prove-one-common-wide-source
  s03-the-numbered-wide-named-scalar-is-its-physical-issued-word :scalar t
  stories260k-fit03-the-numbered-sampled-scalar-argument-is-the-physical-issued-value))

(local (s03-prove-one-common-wide-source
  s03-the-numbered-wide-gain-is-its-physical-issued-word :trained (signed-byte-p 10 word)
  stories260k-fit03-the-released-trained-weight-read-and-issue-carry-the-exact-reference-coefficient))

(local (s03-prove-one-common-wide-source
  s03-the-numbered-wide-cache-read-is-its-physical-issued-word :cache (signed-byte-p 16 word)
  (:instance stories260k-fit03-the-numbered-key-or-value-cache-operand-fits-the-lane-and-matches-the-physical-issue-slot
             (rom (acl2::stories260k-fixed-rom))
             (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))))

(defthm stories260k-fit03-the-numbered-wide-literal-scratch-gain-and-cache-operands-match-physical-issue
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (template (nth arg operands))
       (source (s03-wide-product-operand-source pc arg template))
       (argument (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
       (word (cadr argument)))
    (implies (and (member-equal source '(:literal :ordinary :scalar :trained :cache))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (natp arg) (< arg 4) (< arg (len operands))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word))
           (implies (eq source :literal) (equal word template))
           (implies (eq source :trained) (signed-byte-p 10 word))
           (implies (eq source :cache) (signed-byte-p 16 word)))))
  :hints (("Goal"
           :use (s03-the-numbered-wide-literal-is-its-physical-issued-word
                 s03-the-numbered-wide-scratch-read-is-its-physical-issued-word
                 s03-the-numbered-wide-named-scalar-is-its-physical-issued-word
                 s03-the-numbered-wide-gain-is-its-physical-issued-word
                 s03-the-numbered-wide-cache-read-is-its-physical-issued-word)
           :in-theory (union-theories '(member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
