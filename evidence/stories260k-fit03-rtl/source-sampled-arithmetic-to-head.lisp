(in-package "SV")
(include-book "source-sampled-pre-head-normalization-scan-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-normalization-scan-to-head"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-history-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-reusable-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (owner '(caddr frame)) (ref '(cadddr frame))
       (tx '(cadddr (cddddr frame)))
       (scan90 '(s03-scan-complete-released-pre-head-slots pins frame marks 90))
       (first `(mv-nth 0 ,scan90)) (middle `(mv-nth 1 ,scan90))
       (norm `(mv-nth 2 ,scan90)) (norm-marks `(mv-nth 3 ,scan90))
       (norm-ref `(cadddr ,norm))
       (norm-cursor `(s03-pre-head-saved-cursor (car ,norm)))
       (pos `(nth 9 ,norm-cursor))
       (scan98 `(s03-scan-complete-released-pre-head-slots ,middle ,norm ,norm-marks 98))
       (second `(mv-nth 0 ,scan98)) (remaining `(mv-nth 1 ,scan98))
       (head-entry `(mv-nth 2 ,scan98)) (head-marks `(mv-nth 3 ,scan98))
       (head-cursor `(s03-pre-head-saved-cursor (car ,head-entry)))
       (history `(append ,first ,second))
       (paired `(s03-source-and-reference-state-after-clocks ,history ,source ,edge ,owner ,rom ,ref))
       (measured-tx `(cadddr (s03-run-active-sampler-command-history ,history ,source ,edge ,rom ,ref ,tx)))
       (tape `(acl2::tp-get :tape ,norm-ref))
       (fresh `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 ,pos)
                 (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (natp ,edge) (acl2::tp-pins-p pins)
               (<= (caddr (s03-pre-head-saved-cursor ,source)) 90)
               (<= 90 (caddr ,norm-cursor)) (<= 98 (caddr ,head-cursor))
               (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*))))
    `(progn
       (local (defthmd s03-the-consecutive-arithmetic-and-normalization-scans-follow-the-actual-pin-prefix
         (implies (and ,@base)
           (and (equal (append ,history ,remaining) pins)
                (acl2::tp-pins-p ,remaining)
                (equal ,head-entry (s03-sampled-hold-frame-after-pins ,history frame))
                (s03-source-and-reference-clocks-agree-p ,history ,source ,edge ,owner ,rom ,ref)))
         :hints (("Goal"
                  :use ((:instance s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame (target 90))
                        (:instance s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                                   (pins ,middle) (frame ,norm) (marks ,norm-marks) (target 98))
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 90))
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (pins ,middle) (frame ,norm) (marks ,norm-marks) (target 98))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix ,first) (suffix ,second))
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (prefix ,first) (suffix ,second)))
                  :in-theory (union-theories '(acl2::associativity-of-append) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-arithmetic-scan-that-reaches-pc98-establishes-the-actual-head-entry
         (implies (and ,@base)
           (and (equal (append ,history ,remaining) pins)
                (acl2::tp-pins-p ,remaining)
                (s03-source-and-reference-clocks-agree-p ,history ,source ,edge ,owner ,rom ,ref)
                (s03-sampled-pc98-handoff-ready-p ,head-entry ,pos tail ,head-marks)
                (subsetp-equal (caddr (cddddr ,head-entry)) acl2::*m5d-head-writes*)
                (s03-related-sampled-head-entry-p (car ,paired) (cadr ,paired) (caddr ,paired) (cadddr ,paired)
                                                 ,measured-tx ,pos (acl2::tp-get :ram ,norm-ref))
                (equal (acl2::tp-get :tape (cadddr ,paired)) ,tape)
                (s03-physical-normalization-matches-reference-p (car ,paired) ,fresh ,tape)))
         :hints (("Goal"
                  :use (s03-the-consecutive-arithmetic-and-normalization-scans-follow-the-actual-pin-prefix
                        stories260k-fit03-the-scan-to-final-normalization-reaches-its-exact-reference-entry-if-it-reaches-pc90
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 90))
                        (:instance stories260k-fit03-the-scan-from-pc90-to-the-head-establishes-the-cached-entry-and-the-fresh-normalization-lanes
                                   (pins ,middle) (frame ,norm) (marks ,norm-marks))
                        (:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix (pins ,history))
                        (:instance s03-the-arithmetic-history-preserves-the-measured-command-history-cursor (pins ,history))
                        (:instance s03-the-threaded-arithmetic-history-keeps-the-numerical-cache-differences-within-the-head-keys
                                   (pins ,history)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
