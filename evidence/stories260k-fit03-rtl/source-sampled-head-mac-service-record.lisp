(in-package "SV")
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-events"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-v2-read-batch-matches-itself-in-order
  (implies (true-listp effects)
    (acl2::tp-v2-match-reads effects effects seen))
  :hints (("Goal"
           :induct (acl2::tp-v2-match-reads effects effects seen)
           :in-theory (enable acl2::tp-v2-match-reads true-listp)))))

(local (defthmd s03-a-proper-effect-list-is-unchanged-by-an-empty-tail
  (implies (true-listp effects) (equal (append effects nil) effects))
  :hints (("Goal" :induct (len effects) :in-theory (enable acl2::binary-append true-listp)))))

(local (defthmd s03-equal-proper-effect-lists-match-under-the-v2-observer
  (implies (true-listp effects)
    (and (acl2::tp-v2-effects-okp effects effects)
         (acl2::tp-v2-effects-okp effects (append effects nil))))
  :hints (("Goal"
           :use ((:instance s03-a-v2-read-batch-matches-itself-in-order (seen nil))
                 s03-a-proper-effect-list-is-unchanged-by-an-empty-tail)
           :in-theory (enable acl2::tp-v2-effects-okp)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (index '(acl2::tp-get :index reference))
       (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (dest `(list :logit ,row)) (key `(list :rom :emb 0 ,row ,col)) (n-key `(list :n ,col))
       (ram '(acl2::tp-get :ram reference)) (tape '(acl2::tp-get :tape reference))
       (owner '(acl2::tp-get :owner reference))
       (dot `(acl2::tp-read ,dest ,ram ,rom ,tape))
       (weight `(acl2::tp-read ,key ,ram ,rom ,tape))
       (activation `(acl2::tp-read ,n-key ,ram ,rom ,tape))
       (value `(+ ,dot (* ,weight ,activation)))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (core `(acl2::ts-core-clock ,rom reference))
       (observed-core `(mv-nth 1 (s03-observed-core-edge prior pin ,owner (cadr ghost))))
       (observed-score `(s03-sampler-observed-score-effects prior pin ,common ,owner))
       (scheduled-core
        `(cond ((equal ,age 0)
                 (list (list :read ,owner ,dest ,dot)
                       (list :read ,owner ,key ,weight) (list :read ,owner ,n-key ,activation)))
                ((equal ,age 2)
                 (list (list :issue ,owner :mac
                             (list (list ,dest ,dot) (list ,key ,weight) (list ,n-key ,activation)) ,dest)))
                ((equal ,age 7) (list (list :write ,owner ,dest ,value)))
                (t nil)))
       (scheduled-score
        `(if (and (equal ,age 7) (equal ,col 63))
             (list (list :score-store ,owner ,row ,value)
                   (list :score-maximum ,owner ,row ,value (acl2::tp-get :maximum (mv-nth 0 ,core))))
           nil))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference))
               (equal ,observed-core ,scheduled-core) (equal ,observed-score ,scheduled-score))))
    `(progn
       (local (defthmd s03-the-ordered-mac-and-score-lists-match-the-actual-reference-effects
         (implies (and (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                       (equal ,observed-core ,scheduled-core) (equal ,observed-score ,scheduled-score))
           (acl2::tp-v2-effects-okp (mv-nth 1 ,core) (append ,observed-core ,observed-score)))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-actual-reference-tied-mac-record-orders-reads-issue-retirement-and-final-score
                                   (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance s03-equal-proper-effect-lists-match-under-the-v2-observer
                                   (effects (mv-nth 1 ,core))))
                  :in-theory (union-theories '(acl2::binary-append true-listp endp car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-mac-clock-with-its-ordered-arithmetic-and-score-effects-matches-the-service-record
         (implies (and ,@base)
           (s03-sampled-clock-record-agrees-p
            ,rom (mv-nth 1 (s03-observe-sampled-source-edge prior pin edge ghost))
            (mv-nth 0 ,cycle) (mv-nth 1 ,cycle) (mv-nth 2 ,cycle)))
         :hints (("Goal"
                  :use (s03-the-ordered-mac-and-score-lists-match-the-actual-reference-effects
                        (:instance stories260k-fit03-each-related-released-mac-clock-measures-the-exact-tied-slot-coordinate)
                        (:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (sampled reference))
                        (:instance stories260k-fit03-a-live-head-clock-with-matched-core-and-score-effects-matches-the-service-record
                                   (pins pin) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-trained-work-edge
                                               acl2::tp-pins-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
