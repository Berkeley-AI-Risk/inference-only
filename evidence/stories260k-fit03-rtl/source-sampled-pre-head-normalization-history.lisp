(in-package "SV")
(include-book "source-sampled-pre-head-normalization-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-normalization-prefix-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/butlast" :dir :system))

(local (defthmd s03-dropping-two-final-blocks-leaves-a-proper-prefix
  (true-listp (butlast plan 2))
  :hints (("Goal" :in-theory (enable butlast)))))

(local (defthmd s03-an-empty-normalization-history-checks-the-unchanged-prefix
  (equal (acl2::s03-reference-prefix-history nil edge rom engine prefix untouched)
         (and (equal (acl2::tp-get :plan engine) (append prefix untouched))
              (cons t prefix)))
  :hints (("Goal"
           :expand ((acl2::s03-reference-prefix-history nil edge rom engine prefix untouched))
           :in-theory (union-theories '((:e endp)) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (edge '(cadr frame)) (ref '(cadddr frame))
       (plan `(acl2::tp-get :plan ,ref))
       (prefix `(butlast ,plan 2))
       (scan '(s03-scan-complete-released-pre-head-slots pins frame marks target))
       (used `(mv-nth 0 ,scan))
       (final `(mv-nth 2 ,scan))
       (checked `(acl2::s03-reference-prefix-history ,used ,edge ,rom ,ref ,prefix untouched))
       (count '(s03-saved-pre-head-slot-length (car frame)))
       (split `(acl2::s03-split-released-slot-pins ,count pins ,edge ,rom ,ref))
       (slot `(mv-nth 0 ,split)) (rest `(mv-nth 1 ,split))
       (after `(s03-sampled-hold-frame-after-pins ,slot frame))
       (after-plan `(acl2::tp-get :plan (cadddr ,after)))
       (slot-check `(acl2::s03-reference-prefix-history ,slot ,edge ,rom ,ref ,prefix untouched))
       (next-marks `(cdr (s03-released-core-history-marks ,slot frame marks)))
       (recursive `(s03-scan-complete-released-pre-head-slots ,rest ,after ,next-marks target))
       (rest-used `(mv-nth 0 ,recursive))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (acl2::tp-pins-p pins) (<= target 98)
               (true-listp untouched) (equal (len untouched) 2)
               (equal ,plan (append ,prefix untouched)))))
    `(progn
       (local (defthmd s03-a-related-boundary-keeps-a-natural-edge-and-a-proper-reference-plan
         (implies (s03-related-pre-head-retirement-boundary-p frame tail marks)
           (and (natp ,edge) (true-listp ,plan)))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-related-pre-head-slot-entry-p
                                               s03-working-hold-command-frame-p s03-sampled-pc98-handoff-ready-p)
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (local (defthmd s03-the-first-released-slot-validates-and-reconstructs-its-next-normalization-prefix
         (implies (and ,@base (< (caddr (s03-pre-head-saved-cursor (car frame))) target)
                       (equal (len ,slot) ,count))
           (and (car ,slot-check)
                (equal (cdr ,slot-check) (butlast ,after-plan 2))
                (equal ,after-plan (append (butlast ,after-plan 2) untouched))))
         :hints (("Goal"
                  :use (s03-a-related-boundary-keeps-a-natural-edge-and-a-proper-reference-plan
                        (:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                                   (acl2::count ,count) (acl2::pins pins) (acl2::edge ,edge)
                                   (acl2::rom ,rom) (acl2::s ,ref))
                        (:instance stories260k-fit03-a-complete-released-arithmetic-slot-validates-the-remaining-normalization-history
                                   (pins ,slot) (prefix ,prefix))
                        (:instance acl2::s03-a-checked-reference-normalization-history-returns-a-true-prefix-if-it-started-with-one
                                   (acl2::pins ,slot) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::engine ,ref)
                                   (acl2::prefix ,prefix) (acl2::untouched untouched))
                        (:instance acl2::s03-removing-the-final-two-logit-blocks-recovers-the-actual-normalization-prefix
                                   (acl2::prefix (cdr ,slot-check)) (acl2::untouched untouched)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p
                                               s03-dropping-two-final-blocks-leaves-a-proper-prefix
                                               (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-complete-slot-scan-validates-the-actual-reference-normalization-history
         (implies (and ,@base)
           (and (car ,checked)
                (equal (acl2::tp-get :plan (cadddr ,final)) (append (cdr ,checked) untouched))))
         :hints (("Goal"
                  :induct (s03-scan-complete-released-pre-head-slots pins frame marks target)
                  :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots
                                               s03-an-empty-normalization-history-checks-the-unchanged-prefix
                                               endp mv-nth car-cons cdr-cons
                                               (:e endp) (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                             (theory 'minimal-theory)))
                 ("Subgoal *1/1"
                  :use (s03-a-related-boundary-keeps-a-natural-edge-and-a-proper-reference-plan
                        s03-the-first-released-slot-validates-and-reconstructs-its-next-normalization-prefix
                        s03-the-first-complete-released-slot-preserves-the-retirement-boundary-and-matches
                        (:instance acl2::s03-reference-normalization-history-checks-compose-at-the-actual-reference-boundary
                                   (acl2::before ,slot) (acl2::after ,rest-used) (acl2::edge ,edge)
                                   (acl2::rom ,rom) (acl2::engine ,ref) (acl2::prefix ,prefix) (acl2::untouched untouched))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (pins ,slot))
                        (:instance s03-the-threaded-arithmetic-prefix-counts-the-actual-number-of-clocks
                                   (pins ,slot)))
                  :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots acl2::commutativity-of-+
                                               s03-an-empty-normalization-history-checks-the-unchanged-prefix
                                               endp mv-nth car-cons cdr-cons
                                               (:e endp) (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not-induct t))))))
