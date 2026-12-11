(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-transaction-key"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-scratch-reads" :dir :fit14-scratch-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-source-ordinary-bank-row-has-the-original-signed-word-width
  (b* ((row (s03-ordinary-reference-bank-row bank)))
    (implies row
      (and (acl2::m5d-scratch-type bank)
           (not (member-equal bank '(:rom :tape)))
           (implies (acl2::m5d-scratch-read-value-fits bank word)
                    (signed-byte-p (cadr row) word)))))
  :hints (("Goal"
           :in-theory (enable s03-ordinary-reference-bank-row acl2::m5d-scratch-type
                              acl2::m5d-scratch-read-value-fits acl2::m5d-scratch-value-fits
                              assoc-equal member-equal)
           :do-not-induct t))))

(local (defthmd s03-an-ordinary-scratch-read-only-depends-on-its-ram
  (implies (not (member-equal (car key) '(:rom :tape)))
    (equal (acl2::tp-read key ram rom tape) (acl2::tp-read key ram nil nil)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-read member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-matching-transaction-retains-the-width-of-its-selected-scratch-value
  (b* ((left (acl2::tp-transaction decoded sampled-ram rom tape))
       (right (acl2::tp-transaction original prefix-ram rom tape))
       (bank (car key))
       (row (s03-ordinary-reference-bank-row bank)))
    (implies (and row (consp (cdr key)) (assoc-equal key (cadr left))
                  (equal left right)
                  (acl2::m5d-scratch-read-value-fits bank (acl2::tp-read key prefix-ram rom tape)))
      (signed-byte-p (cadr row) (acl2::tp-read key sampled-ram nil nil))))
  :hints (("Goal"
           :use ((:instance s03-the-source-ordinary-bank-row-has-the-original-signed-word-width
                            (bank (car key)) (word (acl2::tp-read key prefix-ram rom tape)))
                 (:instance acl2::m5d-selected-scratch-transaction-argument-is-the-original-read
                            (acl2::addr key) (acl2::decoded decoded) (acl2::ram sampled-ram)
                            (acl2::rom rom) (acl2::tape tape))
                 (:instance acl2::m5d-selected-scratch-transaction-argument-is-the-original-read
                            (acl2::addr key) (acl2::decoded original) (acl2::ram prefix-ram)
                            (acl2::rom rom) (acl2::tape tape))
                 (:instance s03-an-ordinary-scratch-read-only-depends-on-its-ram (ram sampled-ram)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (row (s03-ordinary-reference-bank-row (car template)))
       (key (acl2::tp-address template (cadr decoded))))
    (implies (and (equal rom (acl2::stories260k-fixed-rom))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)) row)
      (signed-byte-p (cadr row) (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 s03-a-numbered-ordinary-scratch-operand-has-an-indexed-key-in-the-active-sampled-transaction
                 stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                 (:instance acl2::m5d-fitted-every-ordinary-scratch-cell-has-its-width-at-every-live-site
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::tape (acl2::tp-get :tape sampled))
                            (acl2::addr (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                         (cadr (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-the-source-ordinary-bank-row-has-the-original-signed-word-width
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                            (word (acl2::tp-read (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                                  (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                                                (acl2::tp-get :ram sampled) nil nil)))
                 (:instance s03-a-matching-transaction-retains-the-width-of-its-selected-scratch-value
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (sampled-ram (acl2::tp-get :ram sampled))
                            (original (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                                                       (acl2::m5d-pc-index pc ell pos i j k)))
                            (prefix-ram (acl2::m5d-computational-prefix-at-site
                                          pc (acl2::m5d-pc-index pc ell pos i j k)
                                          ell pos rom (acl2::tp-get :tape sampled)))
                            (tape (acl2::tp-get :tape sampled))
                            (key (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-decoded-transaction nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
