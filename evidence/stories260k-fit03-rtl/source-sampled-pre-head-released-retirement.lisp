(in-package "SV")
(include-book "source-sampled-pre-head-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-exponential-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-marked-cache-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reached-head-to-fresh-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-slot-pin-shape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (before '(append (list fetch-pin wait-pin issue-pin) hold-pins))
       (pins `(append ,before (list retire-pin)))
       (terminal `(s03-sampled-hold-frame-after-pins ,before ,frame))
       (next `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (next-rtl `(car ,next))
       (after `(cadddr ,next))
       (next-cursor `(s03-pre-head-saved-cursor ,next-rtl))
       (marks-next `(acl2::s03-reference-clock-scratch-marks ,rom (cadddr ,terminal) marks))
       (code '(car (s14-progress-decode pc pos)))
       (iterative `(member-equal ,code '(9 11)))
       (release `((true-listp hold-pins) (equal (len hold-pins) (if ,iterative 124 4))
                  (acl2::tp-pins-p ,pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (base `((s03-related-pre-head-slot-entry-p ,frame tail marks)
               (equal (s03-pre-head-saved-cursor prior) ,start)
               ,@release)))
    `(progn
       (local (defthmd s03-the-complete-released-slot-retires-with-the-typed-idle-sampler
         (implies (and (s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
                       (s03-working-hold-command-frame-p ,frame)
                       (s03-saved-exponential-response-is-safe-p prior)
                       (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                       ,@release)
           (and (s03-typed-sampler-registers-p (s03-service-sampler-state ,next-rtl))
                (equal (car (s03-service-sampler-state ,next-rtl)) 0)))
         :hints (("Goal"
                  :use (stories260k-fit03-every-related-released-arithmetic-slot-matches-its-actual-clocks-and-retirement
                        stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        (:instance s03-reference-release-and-clear-checks-compose-at-an-exact-arithmetic-boundary
                                   (frame ,frame) (prefix ,before) (suffix (list retire-pin)))
                        (:instance acl2::s03-splitting-a-binary-history-at-a-true-prefix-preserves-binary-pins-on-both-sides
                                   (acl2::prefix ,before) (acl2::suffix (list retire-pin))))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p s03-matched-sampled-hold-frame-p
                                               car-cons cdr-cons true-listp binary-append
                                               (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-complete-released-slot-establishes-the-next-slot-or-the-normalized-head
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (equal (s03-released-core-history-marks ,pins ,frame marks) (cons t ,marks-next))
                (equal (acl2::tp-get :tape ,after) (acl2::tp-get :tape sampled))
                (if (< (caddr ,next-cursor) 98)
                    (s03-related-pre-head-slot-entry-p ,next tail ,marks-next)
                  (s03-sampled-pc98-handoff-ready-p ,next limit tail ,marks-next))))
         :hints (("Goal"
                  :use (stories260k-fit03-every-related-released-arithmetic-slot-matches-its-actual-clocks-and-retirement
                        stories260k-fit03-a-released-arithmetic-slot-retires-with-a-safe-exponential-response
                        s03-the-complete-released-slot-retires-with-the-typed-idle-sampler
                        (:instance stories260k-fit03-a-released-arithmetic-slot-retains-tape-and-transports-the-marked-cache
                                   (frame ,frame) (pin retire-pin) (before ,before))
                        (:instance stories260k-fit03-a-matched-retirement-either-restores-the-complete-intake-frame-or-enters-normalized-head-clear
                                   (frame ,next) (marks ,marks-next))
                        (:instance s03-an-arithmetic-history-returns-all-eight-frame-fields
                                   (frame ,frame) (pins ,pins)))
                  :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-sampled-pc98-handoff-ready-p
                                               s03-working-hold-command-frame-p s03-pre-head-retirement-cursor-p
                                               s03-arithmetic-frame-has-the-related-normalization-cache-p
                                               car-cons cdr-cons len binary-append endp
                                               (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
