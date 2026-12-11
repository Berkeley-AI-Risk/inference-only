(in-package "SV")
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-fetch-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-clock-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-related-mac-read-history-p (prior ghost reference)
  (let ((age (acl2::tp-get :age reference)) (index (acl2::tp-get :index reference)))
    (implies (or (equal age 1) (equal age 2))
      (s03-saved-mac-operands-match-observer-reads-p prior ghost (floor index 64) (mod index 64)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (source '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (after-ghost '(mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (index '(acl2::tp-get :index reference)) (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (cursor '(s03-head-saved-cursor prior))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (local (defthmd s03-the-related-released-mac-read-group-gets-its-actual-slot-controls
         (implies (and ,@base)
           (and (s03-released-tied-logit-clock-p ,pre ,age ,row ,col)
                (s03-head-live-cursor-p ,cursor) (equal (nth 2 ,cursor) ,age)
                (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0)))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
                                   (rom ,rom) (cursor ,cursor))
                        (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (sampled reference)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-released-head-has-only-core-and-score-work-p
                                               acl2::tp-pins-p nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-related-released-mac-clocks-maintain-the-observed-read-group-from-fetch-to-issue
         (implies (and ,@base (s03-related-mac-read-history-p prior ghost reference)
                       (implies (equal ,age 0)
                         (and (unsigned-byte-p 40 (s03-physical-logit-row ,row prior))
                              (unsigned-byte-p 16 (s03-physical-final-normalization-word ,col prior)))))
           (s03-related-mac-read-history-p ,source ,after-ghost ,reference-next))
         :hints (("Goal"
                  :use (s03-the-related-released-mac-read-group-gets-its-actual-slot-controls
                        (:instance acl2::s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance stories260k-fit03-the-observed-tied-mac-fetch-sets-both-the-saved-operands-and-the-read-history
                                   (pins pin) (age ,age) (row ,row) (col ,col))
                        (:instance stories260k-fit03-the-observed-tied-mac-wait-clock-preserves-the-read-history-and-fetched-operands
                                   (pins pin) (age ,age) (row ,row) (col ,col)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-related-mac-read-history-p
                                               s03-released-tied-logit-clock-p unsigned-byte-p integer-range-p
                                               (:e expt) (:e <) (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
