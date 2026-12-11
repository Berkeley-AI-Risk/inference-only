(in-package "SV")
(include-book "source-sampled-pre-head-wide-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wide-common-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wide-issue-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-checked-wide-source-is-common-or-selects-its-numbered-rotary-slot
  (let ((source (s03-wide-product-operand-source pc arg template))
        (rotary (s03-rotary-site-operand pc)))
    (implies (s03-wide-product-operand-template-covered-p pc arg template width)
      (or (member-equal source '(:literal :ordinary :scalar :trained :cache))
          (and (eq source :rotary) rotary (equal (car rotary) arg)))))
  :hints (("Goal" :in-theory (enable s03-wide-product-operand-template-covered-p
                                    s03-wide-product-operand-source)))))

(local (defthmd s03-a-declared-wide-pipeline-width-is-a-positive-integer
  (let ((width (s03-wide-product-argument-width op arg)))
    (implies width (posp width)))
  :hints (("Goal" :in-theory (enable s03-wide-product-argument-width)))))

(local (defthmd s03-the-checked-static-wide-width-is-sufficient-for-a-fitting-source-word
  (let* ((source (s03-wide-product-operand-source pc arg template))
         (source-width (s03-wide-product-operand-source-width pc arg template))
         (exception (s03-product-exceptional-operand pc arg 0 0)))
    (implies (and (posp width)
                  (s03-wide-product-operand-template-covered-p pc arg template width)
                  (implies (eq source :literal) (equal word template))
                  (implies (and exception (not (eq source :literal))) (signed-byte-p (car exception) word))
                  (implies (and (not exception) (member-equal source '(:ordinary :scalar)))
                    (signed-byte-p source-width word))
                  (implies (eq source :trained) (signed-byte-p 10 word))
                  (implies (member-equal source '(:rotary :cache)) (signed-byte-p 16 word)))
      (signed-byte-p width word)))
  :hints (("Goal"
           :use ((:instance bitops::signed-byte-p-incr
                            (bitops::a (s03-wide-product-operand-source-width pc arg template))
                            (bitops::b width) (bitops::x word))
                 s03-the-checked-wide-source-is-common-or-selects-its-numbered-rotary-slot)
           :in-theory (e/d (s03-wide-product-operand-template-covered-p s03-wide-product-operand-source-width)
                           (s03-wide-product-operand-source s03-product-exceptional-operand
                            signed-byte-p bitops::signed-byte-p-incr))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-every-numbered-sampled-wide-product-operand-fits-and-matches-its-physical-issue
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (not (s03-pre-head-projection-site-p pc))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (s03-wide-numbered-issue-matches-p arg (car tx) args (s03-measured-paths (s260-operand-outputs) issue))))
  :hints (("Goal"
           :use ((:instance s03-the-reached-sampled-wide-argument-has-a-checked-template-and-pipeline-width (age 0))
                 (:instance s03-the-checked-wide-source-is-common-or-selects-its-numbered-rotary-slot
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (width (s03-wide-product-argument-width
                                     (car (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)) arg)))
                 (:instance s03-a-declared-wide-pipeline-width-is-a-positive-integer
                            (op (car (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))
                 (:instance s03-the-checked-static-wide-width-is-sufficient-for-a-fitting-source-word
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (width (s03-wide-product-argument-width
                                     (car (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)) arg))
                            (word (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance s03-a-reached-wide-operand-fits-its-exceptional-source-width (age 0))
                 (:instance s03-a-reached-wide-ordinary-operand-fits-its-original-source-width (age 0))
                 (:instance s03-a-reached-wide-scalar-operand-fits-its-original-source-width (age 0))
                 stories260k-fit03-the-released-rotary-operand-read-and-issue-carry-the-exact-sampled-reference-word
                 stories260k-fit03-the-numbered-wide-literal-scratch-gain-and-cache-operands-match-physical-issue)
           :in-theory (union-theories '(s03-wide-numbered-issue-matches-p s03-sampled-pre-head-memory-matches-p
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
