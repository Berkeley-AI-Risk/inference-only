(in-package "SV")
(include-book "source-sampled-pre-head-history-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (scan '(s03-scan-complete-released-pre-head-slots pins frame marks target))
       (used `(mv-nth 0 ,scan)) (rest `(mv-nth 1 ,scan))
       (final `(mv-nth 2 ,scan)) (final-marks `(mv-nth 3 ,scan))
       (last-cursor `(s03-pre-head-saved-cursor (car ,final)))
       (count `(s03-saved-pre-head-slot-length (car ,final)))
       (split `(acl2::s03-split-released-slot-pins ,count ,rest (cadr ,final) ,rom (cadddr ,final)))
       (partial `(mv-nth 0 ,split)) (after-partial `(mv-nth 1 ,split))
       (interrupt `(car ,after-partial))
       (terminal `(s03-sampled-hold-frame-after-pins ,partial ,final))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (acl2::tp-pins-p pins) (<= target 98) (< (caddr ,last-cursor) target))))
    `(progn
       (local (defthmd s03-when-an-arithmetic-scan-stops-below-its-target-the-short-slot-matches-at-the-real-successor
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,partial (car ,final) (cadr ,final)
                                                          (caddr ,final) ,rom (cadddr ,final))
                (equal (append ,partial ,after-partial) ,rest)
                (acl2::tp-pins-p ,after-partial)
                (implies (consp ,after-partial)
                  (and (s03-source-and-reference-clocks-agree-p (append ,partial (list ,interrupt))
                                                               (car ,final) (cadr ,final) (caddr ,final) ,rom (cadddr ,final))
                       (s03-matched-pre-head-interruption-successor-p ,terminal ,interrupt)))))
         :hints (("Goal"
                  :use (stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                        s03-a-complete-slot-scan-stopping-before-its-target-leaves-a-short-released-prefix
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins ,after-partial))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (frame ,final) (pins ,partial))
                        (:instance stories260k-fit03-a-short-released-slot-from-the-bundled-entry-matches-and-handles-the-first-interrupting-pin
                                   (pins ,partial) (frame ,final) (marks ,final-marks) (pin ,interrupt)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-related-pre-head-slot-entry-p
                                               s03-working-hold-command-frame-p (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-arithmetic-scan-stopping-below-its-target-matches-through-exhaustion-or-interruption
         (implies (and ,@base)
           (and (equal (append ,used ,rest) pins)
                (equal (append ,partial ,after-partial) ,rest)
                (acl2::tp-pins-p ,after-partial)
                (s03-source-and-reference-clocks-agree-p (append ,used ,partial) ,source ,edge ,ghost ,rom ,ref)
                (implies (consp ,after-partial)
                  (and (s03-source-and-reference-clocks-agree-p (append ,used (append ,partial (list ,interrupt)))
                                                               ,source ,edge ,ghost ,rom ,ref)
                       (s03-matched-pre-head-interruption-successor-p ,terminal ,interrupt)))))
         :hints (("Goal"
                  :use (s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                        stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                        s03-when-an-arithmetic-scan-stops-below-its-target-the-short-slot-matches-at-the-real-successor
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (prefix ,used) (suffix ,partial))
                        (:instance s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
                                   (prefix ,used) (suffix (append ,partial (list ,interrupt)))))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
