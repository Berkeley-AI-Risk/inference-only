(in-package "SV")
(include-book "source-sampled-head-related-mac-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-scratch-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-related-mac-read-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-related-mac-score"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-related-mac-events"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-service-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-related-mac-clock-state-p (prior pos ghost reference tx-cursor)
  (b* ((rom (acl2::stories260k-fixed-rom))
       (index (acl2::tp-get :index reference))
       (age (acl2::tp-get :age reference))
       (row (floor index 64)) (col (mod index 64))
       (ram (acl2::tp-get :ram reference)) (tape (acl2::tp-get :tape reference))
       (dot (acl2::tp-read (list :logit row) ram rom tape))
       (coefficient (acl2::tp-read (list :rom :emb 0 row col) ram rom tape))
       (activation (acl2::tp-read (list :n col) ram rom tape)))
    (and (s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
         (acl2::s03-reference-logit-pin-state-p rom pos reference)
         (s03-related-head-logit-bank-p prior reference index)
         (s03-related-head-normalization-bank-p prior reference)
         (s03-tied-logit-pipeline-matches-p prior age (loghead 40 dot) (loghead 10 coefficient) (loghead 16 activation))
         (s03-related-mac-read-history-p prior ghost reference)
         (s03-related-mac-score-maximum-p prior reference))))

(local (defthmd s03-a-related-mac-clock-has-a-positive-budget-until-its-last-retirement
  (let ((age (acl2::tp-get :age reference)) (index (acl2::tp-get :index reference))
        (left (s03-head-clocks-left (s03-head-saved-cursor prior))))
    (implies (s03-related-mac-clock-state-p prior pos ghost reference tx-cursor)
      (and (equal left (acl2::s03-reference-logit-clocks-left reference))
           (<= 1 left)
           (equal (equal left 1) (and (equal age 7) (equal index 32767)))) ))
  :hints (("Goal"
           :in-theory (e/d (s03-related-mac-clock-state-p s03-related-live-head-observer-state-p
                            s03-synchronized-head-clocks-p acl2::s03-reference-head-clocks-left
                            acl2::s03-reference-logit-clocks-left acl2::s03-reference-logit-pin-state-p
                            acl2::s03-reference-head-clear-block acl2::s03-reference-head-logit-block
                            acl2::tp-head acl2::tp-rms acl2::tp-block
                            unsigned-byte-p integer-range-p nfix natp)
                           (acl2::tp-get s03-head-saved-cursor s03-head-clocks-left))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (source-next `(mv-nth 0 ,obs))
       (ghost-next `(mv-nth 2 ,obs))
       (cycle `(acl2::ts-cycle pin edge ,rom reference))
       (reference-next `(mv-nth 0 ,cycle))
       (tx-next `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                   (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (index '(acl2::tp-get :index reference)) (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64))
       (dest `(list :logit ,row)) (key `(list :rom :emb 0 ,row ,col)) (n-key `(list :n ,col))
       (ram '(acl2::tp-get :ram reference)) (tape '(acl2::tp-get :tape reference))
       (dot `(acl2::tp-read ,dest ,ram ,rom ,tape))
       (coefficient `(acl2::tp-read ,key ,ram ,rom ,tape))
       (activation `(acl2::tp-read ,n-key ,ram ,rom ,tape))
       (regs '(s03-physical-head-mac-registers prior))
       (left '(s03-head-clocks-left (s03-head-saved-cursor prior)))
       (base '((s03-related-mac-clock-state-p prior pos ghost reference tx-cursor)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference))))
       (arithmetic `(stories260k-fit03-related-mac-scratch-supplies-the-exact-signed-reference-operands-and-the-partial-dot-bound
                     stories260k-fit03-related-mac-pipeline-retirement-produces-the-exact-signed-reference-integer
                     (:instance acl2::s03-the-trained-reference-mac-coefficient-does-not-depend-on-scratch-or-tape
                                (acl2::rom ,rom) (acl2::row ,row) (acl2::column ,col) (acl2::ram ,ram) (acl2::tape ,tape)))))
    `(progn
       (local (defthmd s03-the-matching-read-group-at-issue-has-the-three-matching-reference-words
         (implies (and ,@base (equal ,age 2))
           (and (equal (nth 0 ,regs) (loghead 40 ,dot))
                (equal (nth 1 ,regs) (loghead 10 ,coefficient))
                (equal (nth 2 ,regs) (loghead 16 ,activation))
                (equal (cadr ghost) (s03-head-mac-read-rows ,row ,col ,dot ,coefficient ,activation))))
         :hints (("Goal"
                  :use (stories260k-fit03-related-mac-scratch-supplies-the-exact-signed-reference-operands-and-the-partial-dot-bound
                        ,@(loop$ for pair in (list (list 40 dot) (list 10 coefficient) (list 16 activation)) collect
                            (let ((size (car pair)) (value (cadr pair)))
                              `(:instance bitops::cancel-loghead-under-logext
                                          (bitops::m ,size) (bitops::n ,size) (bitops::x ,value)))))
                  :in-theory (union-theories '(s03-related-mac-clock-state-p s03-related-mac-read-history-p
                                               s03-saved-mac-operands-match-observer-reads-p s03-tied-logit-pipeline-matches-p
                                               acl2::logext-identity cons-equal car-cons cdr-cons
                                               (:e member-equal) (:e nfix) (:e posp) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-prepared-mac-observer-matches-the-actual-reference-service-record
         (implies (and ,@base)
           (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,obs)
                                               ,reference-next (mv-nth 1 ,cycle) (mv-nth 2 ,cycle)))
         :hints (("Goal"
                  :use (,@arithmetic
                        s03-the-matching-read-group-at-issue-has-the-three-matching-reference-words
                        stories260k-fit03-related-mac-clocks-observe-the-reference-core-events-through-fetch-issue-and-retirement
                        stories260k-fit03-released-related-mac-clocks-match-the-score-effects-and-preserve-the-signed-maximum
                        stories260k-fit03-the-related-mac-clock-with-its-ordered-arithmetic-and-score-effects-matches-the-service-record)
                  :in-theory (union-theories '(s03-related-mac-clock-state-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-prepared-mac-observer-has-the-same-matching-invariant-before-the-last-retirement
         (implies (and ,@base (< 1 ,left))
           (s03-related-mac-clock-state-p ,source-next pos ,ghost-next ,reference-next ,tx-next))
         :hints (("Goal"
                  :use (,@arithmetic
                        stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes
                        stories260k-fit03-the-related-released-mac-clock-advances-the-matching-arithmetic-pipeline
                        stories260k-fit03-the-released-mac-scratch-banks-stay-related-after-the-matching-retirement
                        stories260k-fit03-related-released-mac-clocks-maintain-the-observed-read-group-from-fetch-to-issue
                        stories260k-fit03-released-related-mac-clocks-match-the-score-effects-and-preserve-the-signed-maximum
                        s03-a-related-mac-clock-has-a-positive-budget-until-its-last-retirement
                        (:instance acl2::s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 40) (bitops::size1 40) (bitops::i ,dot))
                        (:instance bitops::unsigned-byte-p-of-loghead
                                   (bitops::size 16) (bitops::size1 16) (bitops::i ,activation)))
                  :in-theory (union-theories '(s03-related-mac-clock-state-p (:e nfix) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-actual-released-related-mac-clock-matches-every-event-and-advances-the-proof-state
         (implies (and ,@base)
           (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,obs)
                                                   ,reference-next (mv-nth 1 ,cycle) (mv-nth 2 ,cycle))
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,source-next)) (1- ,left))
                (implies (< 1 ,left)
                  (s03-related-mac-clock-state-p ,source-next pos ,ghost-next ,reference-next ,tx-next))))
         :hints (("Goal"
                  :use (s03-the-prepared-mac-observer-matches-the-actual-reference-service-record
                        s03-the-prepared-mac-observer-has-the-same-matching-invariant-before-the-last-retirement
                        stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes)
                  :in-theory (union-theories '(s03-related-mac-clock-state-p (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
