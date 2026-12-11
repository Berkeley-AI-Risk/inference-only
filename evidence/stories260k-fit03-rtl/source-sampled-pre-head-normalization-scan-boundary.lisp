(in-package "SV")
(include-book "source-sampled-pre-head-normalization-slot-crossing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-normalization-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ref '(cadddr frame))
       (pc `(caddr (s03-pre-head-saved-cursor ,prior)))
       (count `(s03-saved-pre-head-slot-length ,prior))
       (split `(acl2::s03-split-released-slot-pins ,count pins ,edge ,rom ,ref))
       (slot `(mv-nth 0 ,split))
       (next `(s03-sampled-hold-frame-after-pins ,slot frame))
       (final '(mv-nth 2 (s03-scan-complete-released-pre-head-slots pins frame marks 90)))
       (final-cursor `(s03-pre-head-saved-cursor (car ,final)))
       (final-marks '(mv-nth 3 (s03-scan-complete-released-pre-head-slots pins frame marks 90)))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (acl2::tp-pins-p pins) (<= ,pc 90))))
    `(progn
       (local (defthmd s03-the-first-released-pin-slot-in-the-normalization-scan-cannot-skip-pc90
         (implies (and ,@base (< ,pc 90) (equal (len ,slot) ,count))
           (<= (caddr (s03-pre-head-saved-cursor (car ,next))) 90))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                                   (acl2::count ,count) (acl2::pins pins) (acl2::edge ,edge)
                                   (acl2::rom ,rom) (acl2::s ,ref))
                        (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                   (acl2::prefix ,slot) (acl2::suffix (mv-nth 1 ,split)))
                        (:instance stories260k-fit03-a-complete-released-pin-slot-before-pc90-reaches-at-most-the-normalization-entry
                                   (pins ,slot)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-complete-slot-scan-to-normalization-never-passes-pc90
         (implies (and ,@base) (<= (caddr ,final-cursor) 90))
         :hints (("Goal"
                  :induct (s03-scan-complete-released-pre-head-slots pins frame marks 90)
                  :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots mv-nth
                                               car-cons cdr-cons (:e endp) (:e zp)
                                               (:e binary-+) (:e unary--) (:e equal))
                                             (theory 'minimal-theory)))
                 ("Subgoal *1/1"
                  :use (s03-the-first-released-pin-slot-in-the-normalization-scan-cannot-skip-pc90
                        (:instance s03-the-first-complete-released-slot-preserves-the-retirement-boundary-and-matches
                                   (target 90)))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-scan-to-final-normalization-reaches-its-exact-reference-entry-if-it-reaches-pc90
         (implies (and ,@base (<= 90 (caddr ,final-cursor)))
           (and (equal (caddr ,final-cursor) 90)
                (s03-related-pre-head-slot-entry-p ,final tail ,final-marks)
                (equal (acl2::tp-get :index (cadddr ,final)) 0)
                (equal (acl2::tp-get :age (cadddr ,final)) 0)
                (equal (acl2::tp-get :plan (cadddr ,final))
                       (append (acl2::tp-rms :final :x 64 0 (nth 9 ,final-cursor))
                               (list (acl2::s03-reference-head-clear-block (nth 9 ,final-cursor))
                                     (acl2::s03-reference-head-logit-block (nth 9 ,final-cursor)))))))
         :hints (("Goal"
                  :use (s03-the-complete-slot-scan-to-normalization-never-passes-pc90
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 90))
                        (:instance stories260k-fit03-the-reached-pc90-slot-contains-the-exact-reference-normalization-start
                                   (frame ,final) (marks ,final-marks)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
