(in-package "SV")
(include-book "source-sampled-pre-head-normalization-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-normalization-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-normalized-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-working-cursor-limit-is-a-defined-natural
  (implies (s14-progress-domain cursor) (natp (nth 9 cursor)))
  :hints (("Goal"
           :in-theory (e/d (s14-progress-domain unsigned-byte-p integer-range-p natp nth)
                           (s14-progress-decode))
           :do-not-induct t))))

(local (defthm s03-two-natural-positions-with-the-same-tape-length-are-equal
  (implies (and (natp first) (natp second) (equal (1+ first) (1+ second)))
    (equal first second))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-related-normalization-or-head-boundary-carries-its-actual-tape-length
  (b* (((list prior & & sampled) frame)
       (cursor (s03-pre-head-saved-cursor prior)))
    (implies (s03-related-pre-head-retirement-boundary-p frame tail marks)
      (and (natp (nth 9 cursor))
           (equal (len (acl2::tp-get :tape sampled)) (1+ (nth 9 cursor))))))
  :hints (("Goal"
           :use ((:instance s03-the-working-cursor-limit-is-a-defined-natural
                            (cursor (s03-pre-head-saved-cursor (car frame)))))
           :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-related-pre-head-slot-entry-p
                                        s03-matched-pre-issue-intake-frame-p s03-sampled-pc98-handoff-ready-p
                                        s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-final-rms-prefix-and-the-two-logit-blocks-are-proper-lists
  (and (true-listp (acl2::tp-rms :final :x 64 0 pos))
       (equal (len (list (acl2::s03-reference-head-clear-block pos)
                         (acl2::s03-reference-head-logit-block pos))) 2))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-rms len true-listp car-cons cdr-cons (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (cursor `(s03-pre-head-saved-cursor ,source))
       (pos `(nth 9 ,cursor))
       (rms `(acl2::tp-rms :final :x 64 0 ,pos))
       (suffix `(list (acl2::s03-reference-head-clear-block ,pos) (acl2::s03-reference-head-logit-block ,pos)))
       (scan '(s03-scan-complete-released-pre-head-slots pins frame marks 98))
       (used `(mv-nth 0 ,scan))
       (end `(mv-nth 2 ,scan)) (end-marks `(mv-nth 3 ,scan))
       (end-source `(car ,end)) (end-edge `(cadr ,end)) (end-ghost `(caddr ,end))
       (end-ref `(cadddr ,end)) (end-tx `(cadddr (cddddr ,end)))
       (end-cursor `(s03-pre-head-saved-cursor ,end-source))
       (end-pos `(nth 9 ,end-cursor))
       (tape `(acl2::tp-get :tape ,ref))
       (scanned `(acl2::s03-reference-prefix-history ,used ,edge ,rom ,ref ,rms ,suffix))
       (fresh `(acl2::tp-run-plan ,rms (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (equal (caddr ,cursor) 90) (acl2::tp-pins-p pins) (<= 98 (caddr ,end-cursor)))))
    `(progn
       (local (defthmd s03-a-scan-from-the-related-pc90-to-pc98-recovers-the-real-normalization-prefix
         (implies (and ,@base)
           (and (equal (acl2::tp-get :index ,ref) 0)
                (car ,scanned)
                (equal ,end-ref (acl2::s03-sampled-reference-after-pins ,used ,edge ,rom ,ref))
                (equal (acl2::tp-get :tape ,end-ref) ,tape)
                (equal ,end-pos ,pos)
                (s03-sampled-pc98-handoff-ready-p ,end ,pos tail ,end-marks)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-reached-pc90-slot-contains-the-exact-reference-normalization-start
                        (:instance s03-the-final-rms-prefix-and-the-two-logit-blocks-are-proper-lists (pos ,pos))
                        (:instance acl2::s03-removing-the-final-two-logit-blocks-recovers-the-actual-normalization-prefix
                                   (acl2::prefix ,rms) (acl2::untouched ,suffix))
                        (:instance stories260k-fit03-the-complete-slot-scan-validates-the-actual-reference-normalization-history
                                   (target 98) (untouched ,suffix))
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 98))
                        (:instance s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                                   (target 98))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (pins ,used))
                        (:instance acl2::s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
                                   (acl2::pins ,used) (acl2::edge ,edge) (acl2::rom ,rom)
                                   (acl2::engine ,ref) (acl2::prefix ,rms) (acl2::untouched ,suffix))
                        s03-the-related-normalization-or-head-boundary-carries-its-actual-tape-length
                        (:instance s03-the-related-normalization-or-head-boundary-carries-its-actual-tape-length
                                   (frame ,end) (marks ,end-marks))
                        (:instance s03-two-natural-positions-with-the-same-tape-length-are-equal
                                   (first ,end-pos) (second ,pos)))
                  :in-theory (union-theories '(s03-related-pre-head-retirement-boundary-p s03-related-pre-head-slot-entry-p
                                               s03-working-hold-command-frame-p
                                               true-listp (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-scan-from-pc90-to-the-head-establishes-the-cached-entry-and-the-fresh-normalization-lanes
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,used ,source ,edge ,ghost ,rom ,ref)
                (equal (acl2::tp-get :tape ,end-ref) ,tape)
                (s03-sampled-pc98-handoff-ready-p ,end ,pos tail ,end-marks)
                (s03-related-sampled-head-entry-p ,end-source ,end-edge ,end-ghost ,end-ref ,end-tx
                                                 ,pos (acl2::tp-get :ram ,ref))
                (s03-physical-normalization-matches-reference-p ,end-source ,fresh ,tape)))
         :hints (("Goal"
                  :use (s03-a-scan-from-the-related-pc90-to-pc98-recovers-the-real-normalization-prefix
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 98))
                        (:instance stories260k-fit03-the-checked-normalization-history-establishes-the-actual-head-entry-before-any-head-pin
                                   (frame ,end) (marks ,end-marks) (pos ,pos)
                                   (normalization ,used) (normalization-edge ,edge) (normalization-start ,ref)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
