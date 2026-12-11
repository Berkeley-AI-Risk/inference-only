(in-package "ACL2")
(include-book "reference-sampled-fitted-site"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-read tp-write
                           tp-plan tp-position tp-layer s14-run-token-prefix (tau-system))))

(defund s03-fresh-model-before-final-normalization (rom tape)
  (s14-run-token-prefix (len tape) 0 nil rom tape))

(local (defthmd s03-pc98-follows-exactly-the-final-normalization-blocks
  (equal (take (car (m5d-layout 98)) (m5d-region-blocks 98 ell pos)) (tp-rms :final :x 64 0 pos))
  :hints (("Goal" :in-theory (e/d (m5d-region-blocks m5d-source-region tp-head tp-rms tp-block take)
                                  (tp-layer m5d-prefix-blocks))
           :do-not-induct t))))

(local (defthmd s03-the-final-position-of-a-nonempty-tape-is-natural
  (implies (consp tape)
    (and (natp (1- (len tape))) (equal (+ 1 (1- (len tape))) (len tape))))
  :hints (("Goal" :in-theory (enable len natp)))))

(defthm stories260k-fit03-the-reference-ram-at-logit-clear-entry-contains-the-fresh-final-normalization
  (let ((pos (1- (len tape))))
    (implies (consp tape)
      (equal (m5d-computational-prefix-at-site 98 0 ell pos rom tape)
             (tp-run-plan (tp-rms :final :x 64 0 pos) (s03-fresh-model-before-final-normalization rom tape) rom tape))))
  :hints (("Goal"
           :use (s03-the-final-position-of-a-nonempty-tape-is-natural
                 (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (pc 98) (index 0) (pos (1- (len tape))))
                 (:instance s03-pc98-follows-exactly-the-final-normalization-blocks (pos (1- (len tape)))))
           :in-theory (e/d (s03-fresh-model-before-final-normalization s14-reference-span len)
                           (m5d-computational-prefix-at-site m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            s14-reference-span-is-the-m1-block-suffix m5d-region-blocks m5d-layout m5d-source-block
                            tp-rms take))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-six-logit-blocks-and-two-greedy-blocks-split-the-head
  (and (equal (append (take 6 (tp-head pos)) (s03-greedy-reduction-tail pos)) (tp-head pos))
       (equal (len (s03-greedy-reduction-tail pos)) 2))
  :hints (("Goal" :in-theory (enable tp-head tp-rms tp-block s03-greedy-reduction-tail take nthcdr)))))

(local (defthmd s03-dropping-a-two-block-suffix-retains-the-reference-prefix
  (implies (and (true-listp prefix) (equal (len tail) 2))
    (equal (butlast (append prefix tail) 2) prefix))
  :hints (("Goal" :induct (len prefix) :in-theory (enable butlast take)))))

(local (defthmd s03-the-token-plan-followed-by-the-first-six-head-blocks-is-a-proper-list
  (true-listp (append (s14-token-prefix-plan count 0) (take 6 head)))
  :hints (("Goal" :in-theory (enable acl2::true-listp-of-append)))))

(local (defthmd s03-removing-the-two-greedy-blocks-keeps-the-trained-logit-schedule
  (let* ((pos (1- (len tape)))
         (before (s14-token-prefix-plan (len tape) 0))
         (logits (take 6 (tp-head pos))))
    (equal (ts-core-plan 0 tape) (append before logits)))
  :hints (("Goal"
           :use ((:instance s14-token-prefix-is-the-real-plan-before-its-final-head (n (len tape)) (pos 0))
                 (:instance s03-the-six-logit-blocks-and-two-greedy-blocks-split-the-head (pos (1- (len tape))))
                 (:instance s03-the-token-plan-followed-by-the-first-six-head-blocks-is-a-proper-list
                            (count (len tape)) (head (tp-head (1- (len tape)))))
                 (:instance s03-dropping-a-two-block-suffix-retains-the-reference-prefix
                            (prefix (append (s14-token-prefix-plan (len tape) 0) (take 6 (tp-head (1- (len tape))))))
                            (tail (s03-greedy-reduction-tail (1- (len tape))))))
           :in-theory (e/d (ts-core-plan) (butlast s14-token-prefix-plan tp-head s03-greedy-reduction-tail take nthcdr))
           :do-not-induct t))))

(defthm stories260k-fit03-the-fresh-sample-uses-all-512-logits-from-the-staged-reference-head
  (let* ((pos (1- (len tape)))
         (before (s03-fresh-model-before-final-normalization rom tape))
         (after (tp-run-plan (take 6 (tp-head pos)) before rom tape)))
    (equal (ts-fresh-sample rom tape rng)
           (ts-sample (ts-read-logits 512 after rom tape) (car (car (tp-get :exp rom))) rng)))
  :hints (("Goal"
           :use (stories260k-fit03-fresh-sampling-uses-the-scores-produced-without-greedy-reduction
                 s03-removing-the-two-greedy-blocks-keeps-the-trained-logit-schedule
                 (:instance m5d-run-plan-append (a (s14-token-prefix-plan (len tape) 0))
                            (b (take 6 (tp-head (1- (len tape))))) (ram nil))
                 (:instance s14-executing-a-token-prefix-matches-the-reference-plan (n (len tape)) (pos 0) (ram nil)))
           :in-theory (union-theories '(s03-fresh-model-before-final-normalization) (theory 'minimal-theory))))
  :rule-classes nil)
