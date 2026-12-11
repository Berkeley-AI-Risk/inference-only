(in-package "SV")
(include-book "source-sampled-head-live-observer-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-canonical-live-tied-mac-cursor-fits-the-slot-widths
  (implies (s03-head-live-cursor-p (list 1 99 age row col 0))
    (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 col)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-live-cursor-p (:e equal) car-cons cdr-cons
                                        (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-released-clock-with-the-canonical-mac-cursor-has-the-measured-mac-state
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 99 age row col 0))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre))
      (s03-released-head-state-p pre 99 age row col)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (pins pin))
                 (:instance s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge (pins pin)))
           :in-theory (union-theories '(s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (index '(acl2::tp-get :index reference))
       (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64))
       (col `(mod ,index 64))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (defthmd stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
         (implies (and ,@base)
           (and (s03-released-tied-logit-clock-p ,pre ,age ,row ,col)
                (s03-head-live-cursor-p (s03-head-saved-cursor prior))))
         :hints (("Goal"
                  :use (stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes
                        (:instance stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
                                   (rom ,rom) (cursor (s03-head-saved-cursor prior)))
                        (:instance s03-a-canonical-live-tied-mac-cursor-fits-the-slot-widths
                                   (age ,age) (row ,row) (col ,col))
                        (:instance s03-a-released-clock-with-the-canonical-mac-cursor-has-the-measured-mac-state
                                   (common ,common) (age ,age) (row ,row) (col ,col)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                                               s03-released-tied-logit-clock-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-actual-related-mac-successor-frames-normalization-and-writes-only-the-selected-logit
         (implies (and ,@base (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
           (and (equal (s03-physical-final-normalization-word lane ,next)
                       (s03-physical-final-normalization-word lane prior))
                (equal (s03-physical-logit-row probe ,next)
                       (if (and (equal ,age 7) (equal probe ,row))
                           (4vec-zero-ext 40 (s03-head-contact "result" ,pre))
                         (s03-physical-logit-row probe prior)))))
         :hints (("Goal"
                  :use (stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate
                        (:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                                   (common ,common) (pins pin) (pc 99) (age ,age)
                                   (row ,row) (column ,col) (norm-col lane))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                  :in-theory (union-theories '(s03-released-tied-logit-clock-p s03-trained-work-edge (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
