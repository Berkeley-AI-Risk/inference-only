(in-package "SV")
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-release"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-slot-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-divider-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (cursor '(list 1 0 pc 0 i j k ell pos limit))
       (intake '(list fetch-pin wait-pin issue-pin))
       (before `(append ,intake hold-pins))
       (ref `(cadddr (s03-sampled-hold-frame-after-pins ,before ,frame)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (code '(car (s14-progress-decode pc pos)))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,cursor tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (member-equal ,code '(9 11))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (equal (len hold-pins) 124)
               (acl2::tp-pins-p ,before)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,before edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-measured-first-clock-of-a-related-divider-slot-decodes-the-reference-division
         (implies (and ,@base (equal ,code 9))
           (equal (car ,tx) :div))
         :hints (("Goal"
                  :use (s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
                        stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                                   (pin fetch-pin) (common ,common) (age 0) (rom ,rom)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-sampled-pre-head-memory-matches-p
                                               car-cons cdr-cons (:e nth) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-iterative-prefix-establishes-the-retiring-tape-and-signed-divider-argument
         (implies (and ,@base)
           (and (acl2::m5dp-token-list-p (acl2::tp-get :tape ,ref))
                (implies (equal ,code 9)
                  (signed-byte-p 64 (cadar (cadr (acl2::s03-sampled-decoded-transaction ,rom ,ref)))))))
         :hints (("Goal"
                  :use (s03-the-measured-first-clock-of-a-related-divider-slot-decodes-the-reference-division
                        s03-a-released-intake-and-hold-prefix-splits-at-the-exact-issue-successor
                        stories260k-fit03-three-released-intake-and-issue-pins-measure-no-physical-cancel
                        stories260k-fit03-the-released-divider-issue-derives-the-signed-width-of-its-reference-numerator
                        (:instance stories260k-fit03-the-related-pre-head-prefix-keeps-the-exact-tape-and-transaction-before-retirement
                                   (frame ,frame) (pins ,before)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               len binary-append endp car-cons cdr-cons (:e binary-+) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
