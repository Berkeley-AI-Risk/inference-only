(in-package "ACL2")
(include-book "reference-sampled-head-completed-ram"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-first-six-head-blocks-are-the-final-normalization-and-logit-clear-and-mac-blocks
  (equal (take 6 (tp-head pos))
         (append (tp-rms :final :x 64 0 pos)
                 (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block s03-reference-head-clear-block s03-reference-head-logit-block take)
           :do-not-induct t))))

(local (defthmd s03-the-last-two-head-blocks-complete-the-full-head-list
  (and (equal (append (take 6 (tp-head pos)) (s03-greedy-reduction-tail pos)) (tp-head pos))
       (equal (len (s03-greedy-reduction-tail pos)) 2)
       (true-listp (take 6 (tp-head pos))))
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block s03-greedy-reduction-tail take)
           :do-not-induct t))))

(local (defthmd s03-dropping-a-two-block-appendage-leaves-the-completed-logit-plan
  (implies (and (true-listp prefix) (equal (len tail) 2))
    (equal (butlast (append prefix tail) 2) prefix))
  :hints (("Goal" :induct (len prefix) :in-theory (enable butlast take)))))

(local (defthmd s03-the-token-prefix-and-six-head-blocks-form-a-proper-list
  (true-listp (append (s14-token-prefix-plan count 0) (take 6 head)))
  :hints (("Goal" :in-theory (enable true-listp-of-append)))))

(local (defthmd s03-the-full-token-plan-without-the-two-greedy-blocks-is-the-token-prefix-and-logit-head
  (let* ((count (len tape)) (pos (1- count))
         (before (s14-token-prefix-plan count 0)))
    (equal (butlast (tp-plan 0 count) 2) (append before (take 6 (tp-head pos)))))
  :hints (("Goal"
           :use ((:instance s14-token-prefix-is-the-real-plan-before-its-final-head (n (len tape)) (pos 0))
                 (:instance s03-the-last-two-head-blocks-complete-the-full-head-list (pos (1- (len tape))))
                 (:instance s03-the-token-prefix-and-six-head-blocks-form-a-proper-list
                            (count (len tape)) (head (tp-head (1- (len tape)))))
                 (:instance s03-dropping-a-two-block-appendage-leaves-the-completed-logit-plan
                            (prefix (append (s14-token-prefix-plan (len tape) 0) (take 6 (tp-head (1- (len tape))))))
                            (tail (s03-greedy-reduction-tail (1- (len tape))))))
           :in-theory (union-theories '(associativity-of-append true-listp-of-append natp fold-consts-in-+
                                        (:type-prescription len) (:e natp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-completed-ram-agreement-is-symmetric
  (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
  :hints (("Goal" :expand ((m5d-agree dirty b a))
           :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-running-the-clear-and-tied-mac-plan-is-two-complete-block-executions
  (let* ((clear (s03-reference-head-clear-block pos))
         (mac (s03-reference-head-logit-block pos))
         (cleared (tp-run-block 512 clear ram rom tape)))
    (equal (tp-run-plan (list clear mac) ram rom tape)
           (tp-run-block 32768 mac cleared rom tape)))
  :hints (("Goal"
           :expand ((tp-run-plan (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) ram rom tape)
                    (:free (saved) (tp-run-plan (list (s03-reference-head-logit-block pos)) saved rom tape))
                    (:free (saved) (tp-run-plan nil saved rom tape)))
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule (index 0)))
           :in-theory (union-theories '(car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (let* ((tape '(tp-get :tape s))
         (pos `(1- (len ,tape)))
         (normalized `(tp-run-plan (tp-rms :final :x 64 0 ,pos)
                                    (s03-fresh-model-before-final-normalization rom ,tape) rom ,tape))
         (clear-block `(s03-reference-head-clear-block ,pos))
         (logit-block `(s03-reference-head-logit-block ,pos))
         (head '(append clear macs))
         (out `(s03-sampled-reference-after-pins ,head edge rom s)))
    `(defthmd s03-the-completed-related-reference-head-has-the-fresh-cache-contents-for-the-prior-tape
       (implies (and (natp edge) (equal (len clear) 4096) (equal (len macs) 262144)
                     (s03-reference-logit-clear-pin-state-p rom ,pos s)
                     (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                     (equal (tp-get :ram s) ,normalized)
                     (s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge rom s))
         (m5d-agree *m5d-head-writes* (tp-get :ram ,out) (m5d-full-ram rom ,tape)))
       :hints (("Goal"
                :use ((:instance s03-the-actual-completed-reference-head-saves-exactly-the-clear-and-tied-mac-result-ram
                                 (pos ,pos))
                      (:instance s03-running-the-clear-and-tied-mac-plan-is-two-complete-block-executions
                                 (pos ,pos) (ram (tp-get :ram s)) (tape ,tape))
                      (:instance s03-the-first-six-head-blocks-are-the-final-normalization-and-logit-clear-and-mac-blocks
                                 (pos ,pos))
                      (:instance s03-the-full-token-plan-without-the-two-greedy-blocks-is-the-token-prefix-and-logit-head
                                 (tape ,tape))
                      (:instance s14-executing-a-token-prefix-matches-the-reference-plan
                                 (n (len ,tape)) (pos 0) (ram nil) (tape ,tape))
                      (:instance m5d-run-plan-append
                                 (a (s14-token-prefix-plan (len ,tape) 0)) (b (take 6 (tp-head ,pos))) (ram nil) (tape ,tape))
                      (:instance m5d-run-plan-append
                                 (a (tp-rms :final :x 64 0 ,pos)) (b (list ,clear-block ,logit-block))
                                 (ram (s03-fresh-model-before-final-normalization rom ,tape)) (tape ,tape))
                      (:instance s03-omitting-the-greedy-reduction-changes-just-its-two-scalar-cells
                                 (start 0) (count (len ,tape)) (ram nil) (tape ,tape))
                      (:instance s03-completed-ram-agreement-is-symmetric
                                 (dirty *s03-greedy-only-addresses*) (a (m5d-full-ram rom ,tape)) (b (tp-get :ram ,out)))
                      (:instance m5d-agreement-monotone
                                 (dirty *s03-greedy-only-addresses*) (larger *m5d-head-writes*)
                                 (a (tp-get :ram ,out)) (b (m5d-full-ram rom ,tape))))
                :in-theory (union-theories '(s03-fresh-model-before-final-normalization m5d-full-ram
                                             natp
                                             (:type-prescription len) (:e natp) (:e binary-+) (:e unary--)
                                             (:e consp) (:e equal) (:e subsetp-equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
