(in-package "ACL2")
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cache-history/cache-history" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan m5d-agree
                           m5d-agree-necc m5d-lookup m5d-key m5d-positions
                           m5d-plan-split m5d-full-extension-by-positions m5d-run-plan-append)))

(defconst *s03-greedy-only-addresses* (list (m5d-key '(:best)) (m5d-key '(:winner))))

(defund s03-greedy-reduction-tail (pos)
  (nthcdr 6 (tp-head pos)))

(local (defthmd s03-the-greedy-reduction-tail-is-the-two-final-plan-blocks
  (and (true-listp (s03-greedy-reduction-tail pos))
       (equal (len (s03-greedy-reduction-tail pos)) 2)
       (equal (append (take 6 (tp-head pos)) (s03-greedy-reduction-tail pos)) (tp-head pos)))
  :hints (("Goal" :in-theory (enable s03-greedy-reduction-tail tp-head tp-rms tp-block)))))

(local (defthmd s03-trimming-an-appended-two-block-tail-leaves-the-prefix
  (implies (and (true-listp tail) (equal (len tail) 2) (true-listp prefix))
    (equal (butlast (append prefix tail) 2) prefix))
  :hints (("Goal" :induct (len prefix) :in-theory (enable butlast take)))))

(local (defthmd s03-positional-plan-is-a-proper-list
  (true-listp (m5d-positions pos count))
  :hints (("Goal" :induct (m5d-positions pos count) :in-theory (enable m5d-positions)))))

(local (defthmd s03-empty-positional-suffix-is-the-final-head
  (equal (tp-plan pos 0) (tp-head (1- pos)))
  :hints (("Goal" :expand ((tp-plan pos 0)) :in-theory (disable tp-head)))))

(local (defthmd s03-the-reference-plan-ends-with-two-greedy-only-blocks
  (implies (and (natp start) (natp count))
    (equal (tp-plan start count)
           (append (butlast (tp-plan start count) 2)
                   (s03-greedy-reduction-tail (1- (+ start count))))))
  :hints (("Goal"
           :use ((:instance m5d-plan-split (pos start) (old count) (more 0))
                 (:instance s03-the-greedy-reduction-tail-is-the-two-final-plan-blocks (pos (1- (+ start count))))
                 (:instance s03-positional-plan-is-a-proper-list (pos start))
                 (:instance s03-trimming-an-appended-two-block-tail-leaves-the-prefix
                            (prefix (append (m5d-positions start count) (take 6 (tp-head (1- (+ start count))))))
                            (tail (s03-greedy-reduction-tail (1- (+ start count))))))
           :in-theory (e/d (s03-empty-positional-suffix-is-the-final-head) (tp-head tp-rms tp-block s03-greedy-reduction-tail m5d-plan-split
                               butlast take nthcdr))))))

(local (defthmd s03-greedy-only-tail-has-position-independent-destinations
  (and (m5d-canonicalizable (s03-greedy-reduction-tail pos))
       (equal (m5d-canonical-plan (s03-greedy-reduction-tail pos)) (s03-greedy-reduction-tail 0)))
  :hints (("Goal" :in-theory (enable s03-greedy-reduction-tail tp-head tp-rms tp-block)))))

(local (defthmd s03-greedy-only-tail-can-write-only-best-and-winner
  (m5d-plan-only-writes (s03-greedy-reduction-tail pos) *s03-greedy-only-addresses*)
  :hints (("Goal"
           :use (s03-greedy-only-tail-has-position-independent-destinations
                 (:instance m5d-canonical-writes (plan (s03-greedy-reduction-tail pos))
                            (dirty *s03-greedy-only-addresses*)))
           :in-theory (union-theories '((:e s03-greedy-reduction-tail) (:e m5d-plan-only-writes))
                                      (theory 'minimal-theory))))))

(defthmd s03-omitting-the-greedy-reduction-changes-just-its-two-scalar-cells
  (implies (and (natp start) (natp count))
    (m5d-agree *s03-greedy-only-addresses*
               (tp-run-plan (tp-plan start count) ram rom tape)
               (tp-run-plan (butlast (tp-plan start count) 2) ram rom tape)))
  :hints (("Goal"
           :use (s03-the-reference-plan-ends-with-two-greedy-only-blocks
                 (:instance s03-greedy-only-tail-can-write-only-best-and-winner (pos (1- (+ start count))))
                 (:instance m5d-run-plan-append (a (butlast (tp-plan start count) 2))
                            (b (s03-greedy-reduction-tail (1- (+ start count)))))
                 (:instance m5d-checked-writes
                            (dirty *s03-greedy-only-addresses*)
                            (a (tp-run-plan (butlast (tp-plan start count) 2) ram rom tape))
                            (b (tp-run-plan (butlast (tp-plan start count) 2) ram rom tape))
                            (plan (s03-greedy-reduction-tail (1- (+ start count))))))
           :in-theory (union-theories '(m5d-agree-self)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-reading-a-vocabulary-score-cannot-read-the-greedy-reduction-scalars
  (not (member-equal (m5d-key (list :logit row)) *s03-greedy-only-addresses*))
  :hints (("Goal" :in-theory (enable m5d-key)))))

(defthmd s03-the-complete-vocabulary-score-vector-ignores-the-greedy-reduction-cells
  (implies (m5d-agree *s03-greedy-only-addresses* a b)
    (equal (ts-read-logits count a rom tape) (ts-read-logits count b rom tape)))
  :hints (("Goal" :induct (ts-read-logits count a rom tape))
          ("Subgoal *1/2"
           :use ((:instance m5d-equal-read (dirty *s03-greedy-only-addresses*) (addr (list :logit (- 512 count))))
                 (:instance s03-reading-a-vocabulary-score-cannot-read-the-greedy-reduction-scalars (row (- 512 count)))))))

(defthm stories260k-fit03-fresh-sampling-uses-the-scores-produced-without-greedy-reduction
  (equal (ts-fresh-sample rom tape rng)
         (ts-sample (ts-read-logits 512 (tp-run-plan (ts-core-plan 0 tape) nil rom tape) rom tape)
                    (car (car (tp-get :exp rom))) rng))
  :hints (("Goal"
           :use ((:instance s03-omitting-the-greedy-reduction-changes-just-its-two-scalar-cells
                            (start 0) (count (len tape)) (ram nil))
                 (:instance s03-the-complete-vocabulary-score-vector-ignores-the-greedy-reduction-cells
                            (count 512) (a (tp-run-plan (tp-plan 0 (len tape)) nil rom tape))
                            (b (tp-run-plan (butlast (tp-plan 0 (len tape)) 2) nil rom tape))))
           :in-theory (e/d (ts-fresh-sample ts-core-plan) (ts-sample ts-read-logits butlast))))
  :rule-classes nil)

(defund s03-reference-sampled-resume-memory (rom prefix suffix retained)
  (let ((tape (append prefix suffix)))
    (tp-run-plan (ts-core-plan (len prefix) tape) retained rom tape)))

(local (defthmd s03-cached-sampled-run-matches-the-untrimmed-run-away-from-the-reduction-cells
  (m5d-agree *s03-greedy-only-addresses*
             (m5d-resume-ram rom prefix suffix retained)
             (s03-reference-sampled-resume-memory rom prefix suffix retained))
  :hints (("Goal"
           :use ((:instance s03-omitting-the-greedy-reduction-changes-just-its-two-scalar-cells
                            (start (len prefix)) (count (len suffix)) (ram retained)
                            (tape (append prefix suffix))))
           :in-theory (e/d (s03-reference-sampled-resume-memory ts-core-plan m5d-resume-ram)
                            (butlast))))))

(local (defthmd s03-memory-agreement-is-transitive-on-a-shared-exclusion-set
  (implies (and (m5d-agree dirty a b) (m5d-agree dirty b c))
    (m5d-agree dirty a c))
  :hints (("Goal" :expand ((m5d-agree dirty a c))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty a c)))
                 (:instance m5d-agree-necc (a b) (b c) (key (m5d-agree-witness dirty a c))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-memory-agreement-is-symmetric-on-a-shared-exclusion-set
  (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
  :hints (("Goal" :expand ((m5d-agree dirty b a))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-a-cached-sampled-run-preserves-the-fresh-memory-invariant-without-the-greedy-scalars
  (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
    (m5d-agree *s03-greedy-only-addresses*
               (s03-reference-sampled-resume-memory rom prefix suffix retained)
               (m5d-full-ram rom (append prefix suffix))))
  :hints (("Goal"
           :use (m5d-cached-extension-agrees-at-every-cell
                 s03-cached-sampled-run-matches-the-untrimmed-run-away-from-the-reduction-cells
                 (:instance s03-memory-agreement-is-symmetric-on-a-shared-exclusion-set
                            (dirty *s03-greedy-only-addresses*) (a (m5d-resume-ram rom prefix suffix retained))
                            (b (s03-reference-sampled-resume-memory rom prefix suffix retained)))
                 (:instance m5d-agreement-monotone
                            (dirty nil) (larger *s03-greedy-only-addresses*)
                            (a (m5d-resume-ram rom prefix suffix retained)) (b (m5d-full-ram rom (append prefix suffix))))
                 (:instance s03-memory-agreement-is-transitive-on-a-shared-exclusion-set
                            (dirty *s03-greedy-only-addresses*)
                            (a (s03-reference-sampled-resume-memory rom prefix suffix retained))
                            (b (m5d-resume-ram rom prefix suffix retained))
                            (c (m5d-full-ram rom (append prefix suffix)))))
           :in-theory (union-theories '((:e subsetp-equal)) (theory 'minimal-theory)))))

(defthm stories260k-fit03-resuming-from-a-correct-cache-produces-the-fresh-sample-and-preserves-cache-agreement
  (let* ((tape (append prefix suffix))
         (resumed (s03-reference-sampled-resume-memory rom prefix suffix retained)))
    (implies (m5d-agree *m5d-head-writes* retained (m5d-full-ram rom prefix))
      (and (equal (ts-sample (ts-read-logits 512 resumed rom tape) (car (car (tp-get :exp rom))) rng)
                  (ts-fresh-sample rom tape rng))
           (m5d-agree *m5d-head-writes* resumed (m5d-full-ram rom tape)))))
  :hints (("Goal"
           :use (s03-a-cached-sampled-run-preserves-the-fresh-memory-invariant-without-the-greedy-scalars
                 (:instance s03-the-complete-vocabulary-score-vector-ignores-the-greedy-reduction-cells
                            (count 512) (tape (append prefix suffix))
                            (a (s03-reference-sampled-resume-memory rom prefix suffix retained))
                            (b (m5d-full-ram rom (append prefix suffix))))
                 (:instance m5d-agreement-monotone
                            (dirty *s03-greedy-only-addresses*) (larger *m5d-head-writes*)
                            (a (s03-reference-sampled-resume-memory rom prefix suffix retained))
                            (b (m5d-full-ram rom (append prefix suffix)))))
           :in-theory (union-theories '(ts-fresh-sample m5d-full-ram (:e subsetp-equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
