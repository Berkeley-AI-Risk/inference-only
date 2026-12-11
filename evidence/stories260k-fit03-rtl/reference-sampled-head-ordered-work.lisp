(in-package "ACL2")
(include-book "reference-sampled-head-clear-pin-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s03-a-one-instruction-block-uses-the-unmodified-integer-index
  (implies (integerp index)
    (and (equal (mod index 1) 0) (equal (floor index 1) index)))
  :hints (("Goal" :in-theory (enable mod floor)))))

(local (defthmd s03-the-clear-instruction-decodes-to-copy-immediate-zero-into-the-addressed-logit
  (implies (s03-reference-logit-clear-pin-state-p rom pos s)
    (equal (s03-sampled-decoded-transaction rom s)
           (list :copy '((:immediate 0)) (list :logit (tp-get :index s)) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-logit-clear-pin-state-p s03-reference-head-clear-block
                            s03-sampled-decoded-instruction s03-sampled-decoded-transaction
                            tp-head tp-rms tp-block tp-decode tp-loop-env tp-product tp-transaction
                            tp-args tp-address tp-indices tp-index tp-value tp-get
                            unsigned-byte-p integer-range-p s03-a-one-instruction-block-uses-the-unmodified-integer-index)
                           (tp-read floor mod s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(defthmd s03-reference-logit-clear-clocks-have-the-exact-ordered-copy-issue-and-zero-write-events
  (let ((row (tp-get :index s)) (age (tp-get :age s)) (owner (tp-get :owner s)))
    (implies (s03-reference-logit-clear-pin-state-p rom pos s)
      (equal (mv-nth 1 (ts-core-clock rom s))
             (cond ((equal age 2) (list (list :issue owner :copy '((:immediate 0)) (list :logit row))))
                   ((equal age 7) (list (list :write owner (list :logit row) 0)))
                   (t nil)))))
  :hints (("Goal"
           :use s03-the-clear-instruction-decodes-to-copy-immediate-zero-into-the-addressed-logit
           :in-theory (union-theories '(s03-reference-logit-clear-pin-state-p s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        ts-core-clock tp-reads unsigned-byte-p integer-range-p nfix natp zp
                                        nth mv-nth car-cons cdr-cons cons-equal (:e tp-slot) (:e endp) (:e zp) (:e binary-+)
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-tied-logit-block-decodes-to-the-exact-row-and-column-command
  (implies (natp index)
    (equal (tp-decode (s03-reference-head-logit-block pos) index)
           (list '(:mac (:logit i) (:logit i) (:rom :emb 0 i j) (:n j))
                 (list (cons 'ell 0) (cons 'pos pos)
                       (cons 'i (floor index 64)) (cons 'j (mod index 64))))))
  :hints (("Goal"
           :use ((:instance mod-type (x index) (y 64)))
           :in-theory (e/d (s03-reference-head-logit-block tp-head tp-rms tp-block tp-decode tp-loop-env tp-product
                            s03-a-one-instruction-block-uses-the-unmodified-integer-index)
                           (mod floor mod-type))
           :do-not-induct t))))

(defthmd s03-the-reference-tied-logit-mac-decodes-exactly-the-dot-embedding-and-normalized-input-operands
  (let* ((index (tp-get :index s)) (row (floor index 64)) (column (mod index 64))
         (dst (list :logit row)) (weight (list :rom :emb 0 row column)) (input (list :n column))
         (ram (tp-get :ram s)) (tape (tp-get :tape s))
         (a (tp-read dst ram rom tape)) (b (tp-read weight ram rom tape)) (c (tp-read input ram rom tape)))
    (implies (s03-reference-logit-pin-state-p rom pos s)
      (equal (s03-sampled-decoded-transaction rom s)
             (list :mac (list (list dst a) (list weight b) (list input c)) dst (+ a (* b c))))))
  :hints (("Goal"
           :use ((:instance s03-the-tied-logit-block-decodes-to-the-exact-row-and-column-command
                            (index (tp-get :index s))))
           :in-theory (e/d (s03-reference-logit-pin-state-p s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                            tp-transaction tp-args tp-address tp-indices tp-index tp-value tp-get
                            unsigned-byte-p integer-range-p)
                           (tp-read s03-sampled-latched-transaction-matches-p tp-decode floor mod))
           :do-not '(preprocess)
           :do-not-induct t)))
