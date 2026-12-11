(in-package "SV")
(include-book "source-sampled-pre-head-complete-slot-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot-scan-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-related-pre-head-retirement-boundary-p (frame tail marks)
  (let ((cursor (s03-pre-head-saved-cursor (car frame))))
    (if (< (caddr cursor) 98)
        (s03-related-pre-head-slot-entry-p frame tail marks)
      (s03-sampled-pc98-handoff-ready-p frame (nth 9 cursor) tail marks))))

(local (defthmd s03-a-pc98-handoff-is-at-pc98-with-its-own-saved-limit
  (let ((cursor (s03-pre-head-saved-cursor (car frame))))
    (implies (s03-sampled-pc98-handoff-ready-p frame limit tail marks)
      (and (equal (caddr cursor) 98) (equal (nth 9 cursor) limit))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (cursor `(s03-pre-head-saved-cursor ,prior))
       (count `(s03-saved-pre-head-slot-length ,prior))
       (split `(acl2::s03-split-released-slot-pins ,count pins ,edge ,rom ,sampled))
       (slot `(mv-nth 0 ,split))
       (suffix `(mv-nth 1 ,split))
       (next `(s03-sampled-hold-frame-after-pins ,slot frame))
       (next-marks `(cdr (s03-released-core-history-marks ,slot frame marks)))
       (recursion `(s03-scan-complete-released-pre-head-slots ,suffix ,next ,next-marks target))
       (used-after `(mv-nth 0 ,recursion)))
    `(progn
       (defthmd s03-the-first-complete-released-slot-preserves-the-retirement-boundary-and-matches
         (implies (and (s03-related-pre-head-retirement-boundary-p frame tail marks)
                       (<= target 98) (< (caddr ,cursor) target)
                       (acl2::tp-pins-p pins) (equal (len ,slot) ,count))
           (and (acl2::tp-pins-p ,suffix)
                (equal (append ,slot ,suffix) pins)
                (s03-source-and-reference-clocks-agree-p ,slot ,prior ,edge ,ghost ,rom ,sampled)
                (s03-related-pre-head-retirement-boundary-p ,next tail ,next-marks)))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                                   (acl2::count ,count) (acl2::pins pins)
                                   (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,sampled))
                        (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                   (acl2::prefix ,slot) (acl2::suffix ,suffix))
                        (:instance stories260k-fit03-a-complete-released-pin-list-matches-and-yields-the-next-slot-or-exact-head-entry
                                   (pins ,slot))
                        (:instance s03-a-pc98-handoff-is-at-pc98-with-its-own-saved-limit
                                   (frame ,next) (limit (nth 9 ,cursor)) (marks ,next-marks)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
         (b* (((mv used rest final-frame final-marks) (s03-scan-complete-released-pre-head-slots pins frame marks target)))
           (implies (and (s03-related-pre-head-retirement-boundary-p frame tail marks)
                         (acl2::tp-pins-p pins) (<= target 98))
             (and (s03-source-and-reference-clocks-agree-p used ,prior ,edge ,ghost ,rom ,sampled)
                  (acl2::tp-pins-p rest)
                  (s03-related-pre-head-retirement-boundary-p final-frame tail final-marks))))
         :hints (("Goal"
                  :induct (s03-scan-complete-released-pre-head-slots pins frame marks target)
                  :expand ((:free (source edge ghost rom sampled)
                             (s03-source-and-reference-clocks-agree-p nil source edge ghost rom sampled)))
                  :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots
                                               endp mv-nth car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory)))
                 ("Subgoal *1/1"
                  :use (s03-the-first-complete-released-slot-preserves-the-retirement-boundary-and-matches
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (prefix ,slot) (suffix ,used-after)))))))))
