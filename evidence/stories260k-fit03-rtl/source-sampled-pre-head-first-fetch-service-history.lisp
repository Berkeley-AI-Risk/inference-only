(in-package "SV")
(include-book "source-sampled-pre-head-first-fetch-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-first-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-intake-service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd stories260k-fit03-the-first-fetch-service-clock-matches-and-saves-the-successor-transaction-operands
  (b* ((rom (acl2::stories260k-fixed-rom))
       (common (s260-source-configuration))
       ((mv & record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next events commit) (acl2::ts-cycle pins edge rom sampled))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (roles (s03-reference-template-read-roles (cddr (nth pc *s14-pc-insns*))))
       (next-transaction (acl2::s03-sampled-decoded-transaction rom reference-next))
       (next-args (s03-sampled-direct-fetch-arguments next-transaction)))
    (implies (and (s03-released-direct-fetch-state-p prior pins sampled greedy tail shadow dirty marks
                                                     pc i j k ell pos limit)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 1 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next events commit)
           (equal (car ghost-next) (acl2::tp-get :owner reference-next))
           (alistp (cadr ghost-next))
           (s03-operand-roles-read-their-numbered-reference-arguments-p roles next-args (cadr ghost-next))
           (implies (member-equal pc '(1 48 76))
             (not (assoc-eq (if (equal pc 1) :weights :exp) (cadr ghost-next)))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-first-fetch-service-clock-matches-the-reference-record-and-uarts
                 (:instance stories260k-fit03-the-released-first-fetch-saves-its-direct-operand-provenance-for-issue
                            (pin pins) (partial (acl2::tp-get :partial sampled)) (wait physical-wait)
                            (length (len (acl2::tp-get :tape sampled))))
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-before-issue-the-released-reference-service-retains-the-decoded-transaction-and-owner
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::s sampled)))
           :in-theory (union-theories '(s03-released-direct-fetch-state-p acl2::s03-sampled-latched-transaction-matches-p
                                        (:e member-equal) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
