(in-package "SV")
(include-book "source-sampled-arithmetic-to-head"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scan-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-reentry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-finish-head-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s03-finish-sampled-arithmetic-request (pins frame marks)
  (b* (((mv first middle normalized norm-marks) (s03-scan-complete-released-pre-head-slots pins frame marks 90)))
    (if (< (caddr (s03-pre-head-saved-cursor (car normalized))) 90)
        (s03-finish-short-arithmetic-history pins frame marks 90)
      (b* (((mv second remaining reached &)
            (s03-scan-complete-released-pre-head-slots middle normalized norm-marks 98)))
        (if (< (caddr (s03-pre-head-saved-cursor (car reached))) 98)
            (b* (((mv used rest next-tx) (s03-finish-short-arithmetic-history middle normalized norm-marks 98)))
              (mv (append first used) rest next-tx))
          (b* (((mv used rest next-tx) (s03-finish-a-reached-sampled-head-request remaining reached)))
            (mv (append (append first second) used) rest next-tx)))))))

(local (defthmd s03-a-pc98-cursor-has-an-integer-position
  (implies (s14-progress-domain (list 1 0 98 0 0 0 0 0 pos pos))
    (integerp pos))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-an-integer-position-is-one-below-its-successor
  (implies (and (integerp pos) (equal length (1+ pos)))
    (equal pos (1- length)))
  :rule-classes nil))

(local (defthm s03-the-final-head-position-in-a-ready-frame-is-the-last-requested-token
  (implies (s03-sampled-pc98-handoff-ready-p frame pos tail marks)
    (equal pos (1- (len (acl2::tp-get :tape (cadddr frame))))))
  :rule-classes nil
  :hints (("Goal"
           :use (s03-a-pc98-cursor-has-an-integer-position
                 (:instance s03-an-integer-position-is-one-below-its-successor
                            (length (len (acl2::tp-get :tape (cadddr frame))))))
           :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p s03-sampled-pre-head-memory-matches-p
                                        s03-sampled-source-cursor-aligned-p nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-vocabulary-token-tape-is-a-proper-list
  (implies (acl2::m5dp-token-list-p tape) (true-listp tape))
  :hints (("Goal" :induct (acl2::m5dp-token-list-p tape)
           :in-theory (enable acl2::m5dp-token-list-p true-listp)))))

(local (defthmd s03-advancing-a-natural-edge-over-a-pin-history-yields-a-natural-edge
  (implies (natp edge) (natp (+ edge (len pins))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (owner '(caddr frame)) (ref '(cadddr frame))
       (tx '(cadddr (cddddr frame)))
       (scan90 '(s03-scan-complete-released-pre-head-slots pins frame marks 90))
       (first `(mv-nth 0 ,scan90)) (middle `(mv-nth 1 ,scan90)) (norm `(mv-nth 2 ,scan90)) (nmarks `(mv-nth 3 ,scan90))
       (norm-cursor `(s03-pre-head-saved-cursor (car ,norm))) (pos `(nth 9 ,norm-cursor))
       (n-ref `(cadddr ,norm))
       (scan98 `(s03-scan-complete-released-pre-head-slots ,middle ,norm ,nmarks 98))
       (second `(mv-nth 0 ,scan98)) (remaining `(mv-nth 1 ,scan98)) (reached `(mv-nth 2 ,scan98)) (hmarks `(mv-nth 3 ,scan98))
       (head-cursor `(s03-pre-head-saved-cursor (car ,reached)))
       (prefix `(append ,first ,second))
       (paired `(s03-source-and-reference-state-after-clocks ,prefix ,source ,edge ,owner ,rom ,ref))
       (measured-tx `(cadddr (s03-run-active-sampler-command-history ,prefix ,source ,edge ,rom ,ref ,tx)))
       (h-tape `(acl2::tp-get :tape (cadddr ,reached)))
       (n-tape `(acl2::tp-get :tape ,n-ref))
       (fresh `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 ,pos)
                 (acl2::s03-fresh-model-before-final-normalization ,rom ,h-tape) ,rom ,h-tape))
       (head-result `(s03-finish-a-reached-sampled-head-request ,remaining ,reached))
       (short-result `(s03-finish-short-arithmetic-history ,middle ,norm ,nmarks 98))
       (base `((s03-related-pre-head-retirement-boundary-p frame tail marks)
               (natp ,edge) (acl2::tp-pins-p pins)
               (<= (caddr (s03-pre-head-saved-cursor ,source)) 90)
               (s03-saved-exponential-response-is-safe-p ,source)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
               (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*)))
       (reached-norm `(<= 90 (caddr ,norm-cursor))) (reached-head `(<= 98 (caddr ,head-cursor)))
       (norm-use '((:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks (target 90))
                  (:instance s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame (target 90))
                  (:instance stories260k-fit03-the-actual-arithmetic-scan-keeps-the-tape-and-retires-with-a-safe-exponential-response (target 90)))))
    `(progn
       (local (defthmd s03-a-sampled-arithmetic-history-that-reaches-the-head-keeps-its-exact-source-cursor-and-typed-tape
         (implies (and ,@base ,reached-norm ,reached-head)
           (and (equal (append ,prefix ,remaining) pins) (true-listp ,prefix) (acl2::tp-pins-p ,remaining)
                (s03-source-and-reference-clocks-agree-p ,prefix ,source ,edge ,owner ,rom ,ref)
                (equal (car ,reached) (car ,paired)) (equal (cadr ,reached) (cadr ,paired))
                (equal (caddr ,reached) (caddr ,paired)) (equal (cadddr ,reached) (cadddr ,paired))
                (equal (cadddr (cddddr ,reached)) ,measured-tx)
                (s03-related-sampled-head-entry-p (car ,reached) (cadr ,reached) (caddr ,reached) (cadddr ,reached)
                                                 (cadddr (cddddr ,reached)) ,pos (acl2::tp-get :ram ,n-ref))
                (s03-sampled-pc98-handoff-ready-p ,reached ,pos tail ,hmarks)
                (equal ,h-tape ,n-tape) (true-listp ,h-tape) (acl2::m5dp-token-list-p ,h-tape)
                (s03-physical-normalization-matches-reference-p (car ,reached) ,fresh ,h-tape)
                (s03-saved-exponential-response-is-safe-p (car ,reached))
                (subsetp-equal (caddr (cddddr ,reached)) acl2::*m5d-head-writes*)
                (natp (cadr ,reached)) (equal ,pos (1- (len ,h-tape)))))
         :hints (("Goal"
                  :use (,@norm-use stories260k-fit03-the-released-arithmetic-scan-that-reaches-pc98-establishes-the-actual-head-entry
                        (:instance stories260k-fit03-scanning-successive-released-arithmetic-slots-matches-all-consumed-clocks
                                   (target 98) (pins ,middle) (frame ,norm) (marks ,nmarks))
                        (:instance s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
                                   (target 98) (pins ,middle) (frame ,norm) (marks ,nmarks))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix ,first) (suffix ,second))
                        (:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix (pins ,prefix))
                        (:instance s03-the-arithmetic-history-preserves-the-measured-command-history-cursor (pins ,prefix))
                        (:instance stories260k-fit03-the-actual-arithmetic-scan-keeps-the-tape-and-retires-with-a-safe-exponential-response
                                   (target 98) (pins ,middle) (frame ,norm) (marks ,nmarks))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,prefix) (prior ,source) (edge ,edge) (ghost ,owner) (rom ,rom) (reference ,ref))
                        (:instance s03-a-vocabulary-token-tape-is-a-proper-list (tape ,h-tape))
                        (:instance s03-advancing-a-natural-edge-over-a-pin-history-yields-a-natural-edge
                                   (edge ,edge) (pins ,prefix))
                        (:instance s03-the-final-head-position-in-a-ready-frame-is-the-last-requested-token
                                   (frame ,reached) (pos ,pos) (marks ,hmarks)))
                  :in-theory (union-theories '(acl2::true-listp-of-append natp car-cons cdr-cons (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-sampled-request-arithmetic-and-head-match-until-a-reusable-boundary-or-exhaustion
         (implies (and ,@base)
           (b* (((mv used rest next-tx) (s03-finish-sampled-arithmetic-request pins frame marks)))
             (s03-sampled-service-prefix-p pins used rest ,source ,edge ,owner ,ref next-tx ,rom)))
         :hints (("Goal"
                  :cases (,reached-norm ,reached-head)
                  :use (,@norm-use s03-a-sampled-arithmetic-history-that-reaches-the-head-keeps-its-exact-source-cursor-and-typed-tape
                        (:instance stories260k-fit03-a-short-arithmetic-history-exhausts-its-pins-or-resumes-after-the-actual-interruption
                                   (target 90))
                        (:instance stories260k-fit03-a-short-arithmetic-history-exhausts-its-pins-or-resumes-after-the-actual-interruption
                                   (target 98) (pins ,middle) (frame ,norm) (marks ,nmarks))
                        (:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix (pins ,first))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,first) (prior ,source) (edge ,edge) (ghost ,owner) (rom ,rom) (reference ,ref))
                        (:instance s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
                                   (prefix ,first) (middle ,middle) (used (mv-nth 0 ,short-result)) (rest (mv-nth 1 ,short-result))
                                   (source ,source) (edge ,edge) (owner ,owner) (reference ,ref) (cursor (mv-nth 2 ,short-result)) (rom ,rom))
                        (:instance stories260k-fit03-the-reached-pc98-request-matches-until-exhaustion-or-return-to-reusable-service
                                   (pins ,remaining) (frame ,reached) (pos ,pos) (marks ,hmarks) (actual-input-ram (acl2::tp-get :ram ,n-ref)))
                        (:instance s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
                                   (prefix ,prefix) (middle ,remaining) (used (mv-nth 0 ,head-result)) (rest (mv-nth 1 ,head-result))
                                   (source ,source) (edge ,edge) (owner ,owner) (reference ,ref) (cursor (mv-nth 2 ,head-result)) (rom ,rom))
                        (:instance s03-advancing-a-natural-edge-over-a-pin-history-yields-a-natural-edge
                                   (edge ,edge) (pins ,first)))
                  :in-theory (union-theories '(s03-finish-sampled-arithmetic-request natp mv-nth car-cons cdr-cons
                                               (:e zp) (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
