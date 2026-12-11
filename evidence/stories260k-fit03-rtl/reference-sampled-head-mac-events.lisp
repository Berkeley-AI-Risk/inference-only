(in-package "ACL2")
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-reference-tied-mac-operands-give-three-ordered-read-events
  (equal (tp-reads (list (list (list :logit row) dot)
                         (list (list :rom :emb 0 row col) weight)
                         (list (list :n col) activation))
                   owner)
         (list (list :read owner (list :logit row) dot)
               (list :read owner (list :rom :emb 0 row col) weight)
               (list :read owner (list :n col) activation)))
  :hints (("Goal" :in-theory (enable tp-reads)))))

(local (defthmd s03-the-reference-tied-mac-transaction-projects-the-exact-ordered-payload
  (let* ((tx (s03-sampled-decoded-transaction rom s))
         (index (tp-get :index s))
         (row (floor index 64)) (col (mod index 64))
         (dest (list :logit row)) (w (list :rom :emb 0 row col)) (n (list :n col))
         (ram (tp-get :ram s)) (tape (tp-get :tape s))
         (dot (tp-read dest ram rom tape))
         (coeff (tp-read w ram rom tape))
         (activation (tp-read n ram rom tape)))
    (implies (s03-reference-logit-pin-state-p rom pos s)
      (and (equal (car tx) :mac)
           (equal (cadr tx) (list (list dest dot) (list w coeff) (list n activation)))
           (equal (nth 2 tx) dest)
           (equal (nth 3 tx) (+ dot (* coeff activation))))))
  :hints (("Goal"
           :use s03-the-reference-tied-logit-mac-decodes-exactly-the-dot-embedding-and-normalized-input-operands
           :in-theory (union-theories '(nth car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((index '(tp-get :index s)) (age '(tp-get :age s)) (owner '(tp-get :owner s))
         (row `(floor ,index 64)) (col `(mod ,index 64))
         (dest `(list :logit ,row)) (weight-key `(list :rom :emb 0 ,row ,col)) (n-key `(list :n ,col))
         (ram '(tp-get :ram s)) (tape '(tp-get :tape s))
         (dot `(tp-read ,dest ,ram rom ,tape))
         (weight `(tp-read ,weight-key ,ram rom ,tape))
         (activation `(tp-read ,n-key ,ram rom ,tape))
         (value `(+ ,dot (* ,weight ,activation)))
         (read-effects `(list (list :read ,owner ,dest ,dot)
                              (list :read ,owner ,weight-key ,weight)
                              (list :read ,owner ,n-key ,activation)))
         (issue `(list (list :issue ,owner :mac
                             (list (list ,dest ,dot) (list ,weight-key ,weight) (list ,n-key ,activation))
                             ,dest)))
         (write `(list :write ,owner ,dest ,value)))
    `(defthmd s03-the-actual-reference-tied-mac-record-orders-reads-issue-retirement-and-final-score
       (implies (s03-reference-logit-pin-state-p rom pos s)
         (equal (mv-nth 1 (ts-core-clock rom s))
                (cond ((equal ,age 0) ,read-effects)
                      ((equal ,age 2) ,issue)
                      ((equal ,age 7)
                       (if (equal ,col 63)
                           (list ,write
                                 (list :score-store ,owner ,row ,value)
                                 (list :score-maximum ,owner ,row ,value
                                       (tp-get :maximum (mv-nth 0 (ts-core-clock rom s)))))
                         (list ,write)))
                      (t nil))))
       :hints (("Goal"
                :use (s03-the-reference-tied-mac-transaction-projects-the-exact-ordered-payload
                      (:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                                 (index ,index))
                      (:instance s03-the-reference-logit-publishes-a-score-on-the-last-mac-clock-of-each-row
                                 (sampled s))
                      (:instance s03-the-reference-tied-mac-operands-give-three-ordered-read-events
                                 (row ,row) (col ,col) (dot ,dot) (weight ,weight)
                                 (activation ,activation) (owner ,owner)))
                :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-reference-retiring-logit-p
                                             s03-sampled-latched-transaction-matches-p
                                             s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                             ts-core-clock tp-reads unsigned-byte-p integer-range-p nfix natp zp
                                             nth mv-nth car-cons cdr-cons cons-equal
                                             (:e tp-slot) (:e endp) (:e zp) (:e binary-+)
                                             binary-append (:e member-equal) (:e equal) (:e <) (:e expt))
                                           (theory 'minimal-theory))
                :do-not-induct t)))))
