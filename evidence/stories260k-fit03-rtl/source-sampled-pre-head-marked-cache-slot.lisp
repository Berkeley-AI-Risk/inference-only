(in-package "SV")
(include-book "source-sampled-pre-head-slot-cache-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-marked-cache-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-slot-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-reference-prefix-length-needs-no-numerical-fixing
  (equal (fix (len pins)) (len pins))
  :hints (("Goal" :in-theory (enable fix)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (edge '(cadr frame)) (reference '(cadddr frame))
       (cursor '(list 1 0 pc 0 i j k ell pos limit))
       (terminal '(s03-sampled-hold-frame-after-pins before frame))
       (ref-terminal `(cadddr ,terminal))
       (pins '(append before (list pin)))
       (next `(s03-sampled-hold-frame-after-pins ,pins frame))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom ,ref-terminal marks))
       (iterative '(member-equal (car (s14-progress-decode pc pos)) '(9 11)))
       (base `((s03-matched-pre-issue-intake-frame-p frame ,cursor tail marks)
               (natp ,edge) (true-listp (acl2::tp-get :plan ,reference))
               (<= (len before) (if ,iterative 127 7))
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins ,edge ,rom ,reference))))
    `(progn
       (local (defthmd s03-the-exact-age-zero-slot-budget-keeps-the-terminal-reference-active
         (implies (and ,@base)
           (and (equal (s03-released-core-history-marks before frame marks) (cons t marks))
                (equal (acl2::tp-get :plan ,ref-terminal) (acl2::tp-get :plan ,reference))
                (consp (acl2::tp-get :plan ,ref-terminal))
                (true-listp (acl2::tp-get :plan ,ref-terminal))
                (equal (acl2::tp-get :tape ,ref-terminal) (acl2::tp-get :tape ,reference))
                (not (acl2::tp-get :tx ,ref-terminal))))
         :hints (("Goal"
                  :use (s03-a-related-age-zero-cursor-determines-the-reference-slot-length
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (prefix before) (suffix (list pin)))
                        (:instance stories260k-fit03-a-released-slot-prefix-before-retirement-keeps-the-initial-marks-and-reference-plan
                                   (pins before)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p car-cons cdr-cons
                                               acl2::unicity-of-0 s03-a-reference-prefix-length-needs-no-numerical-fixing
                                               (:e unary--) (:e binary-+) (:e natp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-arithmetic-slot-retains-tape-and-transports-the-marked-cache
         (implies (and ,@base (s03-arithmetic-frame-has-the-related-normalization-cache-p frame tail marks))
           (and (equal (s03-released-core-history-marks ,pins frame marks) (cons t ,marks-next))
                (equal (acl2::tp-get :tape (cadddr ,next)) (acl2::tp-get :tape ,reference))
                (true-listp (acl2::tp-get :plan (cadddr ,next)))
                (s03-arithmetic-frame-has-the-related-normalization-cache-p ,next tail ,marks-next)))
         :hints (("Goal"
                  :use (s03-the-exact-age-zero-slot-budget-keeps-the-terminal-reference-active
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (prefix before) (suffix (list pin)))
                        (:instance s03-a-released-active-terminal-pin-updates-marks-and-preserves-plan-typing-and-tape
                                   (frame ,terminal))
                        (:instance s03-released-arithmetic-mark-tracking-composes-at-the-threaded-frame
                                   (prefix before) (suffix (list pin)))
                        (:instance stories260k-fit03-a-released-active-arithmetic-prefix-preserves-the-cache-shadow-and-accumulated-normalization-marks
                                   (pins ,pins))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (prefix before) (suffix (list pin))))
                  :expand ((s03-sampled-hold-frame-after-pins (list pin) ,terminal)
                           (:free (after) (s03-sampled-hold-frame-after-pins nil after))
                           (:free (edge reference)
                             (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                               (list pin) edge ,rom reference)))
                  :in-theory (union-theories '(endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
