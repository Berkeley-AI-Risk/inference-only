(in-package "SV")
(include-book "source-sampled-head-clear-observed-core-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-observer-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-clearing-score-strobe-does-not-emit-a-sampler-score-event
  (implies (equal (s03-measured-paths *s03-observed-score-index-paths* (mv-nth 1 (s03-configured-source-edge prior pins common)))
                  (list 0 row))
    (equal (s03-sampler-observed-score-effects prior pins common owner) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-observed-score-effects s03-measured-paths
                                        s260-pin car-cons cdr-cons cons-equal (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-released-pc-98-work-edge-emits-no-sampler-score-effects
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (cadr cursor) 98)
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (s03-sampler-observed-score-effects prior pins common owner) nil)))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-live-head-edge-defines-the-physical-score-strobe-and-row
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-observed-score-index-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-clearing-score-strobe-does-not-emit-a-sampler-score-event
                            (row (nth 3 (s03-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-six-part-clear-cursor-with-bounded-coordinates-is-the-live-pc-98-cursor
  (implies (and (equal cursor (list 1 98 age row 0 0)) (unsigned-byte-p 3 age) (unsigned-byte-p 9 row))
    (and (s03-head-live-cursor-p cursor) (equal (cadr cursor) 98)))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p) :do-not-induct t))))

(local (defthmd s03-matching-the-logit-clear-records-requires-the-same-copy-issue-or-retirement
  (let ((work (cond ((equal age 2) (list (list :issue owner :copy '((:immediate 0)) (list :logit row))))
                    ((equal age 7) (list (list :write owner (list :logit row) 0)))
                    (t nil))))
    (acl2::tp-v2-effects-okp work (append work nil)))
  :hints (("Goal" :cases ((equal age 2) (equal age 7))
           :in-theory (enable acl2::tp-v2-effects-okp acl2::tp-v2-read-batch-p)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (age '(acl2::tp-get :age reference))
       (row '(acl2::tp-get :index reference))
       (owner '(acl2::tp-get :owner reference))
       (cycle `(acl2::ts-cycle pins edge ,rom reference))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (equal (s03-head-saved-cursor prior) (list 1 98 ,age ,row 0 0))
               (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
               (s03-released-head-state-p ,pre 98 ,age ,row 0)
               (unsigned-byte-p 3 ,age) (unsigned-byte-p 9 ,row)
               (s03-head-command-state-p prior reference tx-cursor)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos reference)
               (consp (acl2::tp-get :plan reference)) (not (acl2::tp-get :tx reference))
               (not (acl2::s03-sampled-reference-receives-clear-p reference))
               (equal (car ghost) ,owner)
               (implies (equal ,age 7) (equal (s03-head-contact "simple_value" ,pre) 0))
               (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
               (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))))
    `(progn
       (local (defthmd s03-an-actual-released-clear-clock-matches-the-reference-core-effects
         (implies (and ,@base)
           (acl2::tp-v2-effects-okp (mv-nth 1 (acl2::ts-core-clock ,rom reference))
             (append (mv-nth 1 (s03-observed-core-edge prior pins ,owner (cadr ghost)))
                     (s03-sampler-observed-score-effects prior pins ,common ,owner))))
         :hints (("Goal"
                  :use ((:instance s03-the-released-pc-98-work-edge-emits-no-sampler-score-effects
                                   (owner ,owner) (common ,common))
                        (:instance s03-a-six-part-clear-cursor-with-bounded-coordinates-is-the-live-pc-98-cursor
                                   (cursor (s03-head-saved-cursor prior)) (age ,age) (row ,row))
                        (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (pin pins) (sampled reference))
                        (:instance stories260k-fit03-a-released-configured-clear-clock-reports-only-its-exact-copy-issue-or-zero-logit-write
                                   (age ,age) (row ,row) (owner ,owner) (earlier-reads (cadr ghost)))
                        (:instance acl2::s03-reference-logit-clear-clocks-have-the-exact-ordered-copy-issue-and-zero-write-events
                                   (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance s03-matching-the-logit-clear-records-requires-the-same-copy-issue-or-retirement
                                   (age ,age) (row ,row) (owner ,owner)))
                  :in-theory (union-theories '(s03-released-head-has-only-core-and-score-work-p
                                               s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p
                                               s03-configured-source-edge mv-nth len nth car-cons cdr-cons cons-equal
                                               (:e s03-known-measured-paths-p) (:e unsigned-byte-p) (:e len) (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-related-logit-clear-clock-matches-the-complete-sampled-service-record
         (implies (and ,@base)
           (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 (s03-observe-sampled-source-edge prior pins edge ghost))
                                              (mv-nth 0 ,cycle) (mv-nth 1 ,cycle) (mv-nth 2 ,cycle)))
         :hints (("Goal"
                  :use (s03-an-actual-released-clear-clock-matches-the-reference-core-effects
                        (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (pin pins) (sampled reference))
                        (:instance stories260k-fit03-a-live-head-clock-with-matched-core-and-score-effects-matches-the-service-record
                                   (rom ,rom)))
                  :in-theory (union-theories '(s03-trained-work-edge s03-head-live-cursor-p
                                               len nth car-cons cdr-cons cons-equal
                                               (:e unsigned-byte-p) (:e len) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
