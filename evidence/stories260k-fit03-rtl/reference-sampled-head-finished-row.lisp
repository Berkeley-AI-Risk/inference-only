(in-package "ACL2")
(include-book "reference-sampled-head-logit-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s03-the-reference-memory-write-keeps-other-row-fields
  (equal (tp-get key (put-assoc-equal field value ram))
         (if (equal key field) value (tp-get key ram)))
  :hints (("Goal" :induct (put-assoc-equal field value ram)
           :in-theory (enable tp-get)))))


(defthmd s03-a-reference-logit-write-sets-only-its-addressed-logit
  (equal (tp-read (list :logit probe)
                  (tp-write (list :logit row) value ram) rom tape)
         (if (equal probe row) (ifix value)
           (tp-read (list :logit probe) ram rom tape)))
  :hints (("Goal"
           :in-theory (union-theories '(tp-read tp-write ifix
                                        s03-the-reference-memory-write-keeps-other-row-fields
                                        nth last butlast take car-cons cdr-cons
                                        (:e nfix) (:e zp) (:e len) (:e endp) (:e <)
                                        (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-an-index-after-the-completed-row-decodes-to-a-later-logit
  (implies (and (natp probe) (natp index) (<= (* 64 (1+ probe)) index))
    (< probe (floor index 64)))
  :hints (("Goal"
           :use ((:instance floor-bounded-by-/ (x index) (y 64)))
           :in-theory (disable floor floor-bounded-by-/)
           :do-not-induct t))))

(local (defthmd s03-the-fitted-logit-block-transaction-destination-is-its-decoded-row
  (equal (nth 2 (tp-transaction (tp-decode (s03-reference-head-logit-block pos) index)
                                ram rom tape))
         (list :logit (floor (nfix index) 64)))
  :hints (("Goal"
           :use (s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule)
           :in-theory (e/d (s03-reference-head-logit-block tp-head tp-rms tp-block tp-decode tp-loop-env
                            tp-product tp-transaction tp-address tp-indices tp-index tp-get)
                           (tp-args tp-value tp-read floor mod))
           :do-not-induct t))))

(defthmd s03-the-reference-arithmetic-keeps-each-finished-logit-through-all-the-later-macs
  (let ((block (s03-reference-head-logit-block pos)))
    (implies (and (natp probe)
                  (<= (* 64 (1+ probe)) (- (tp-count block) remaining)))
      (equal (tp-read (list :logit probe) (tp-run-block remaining block ram rom tape) rom tape)
             (tp-read (list :logit probe) ram rom tape))))
  :hints (("Goal"
           :induct (tp-run-block remaining (s03-reference-head-logit-block pos) ram rom tape)
           :in-theory (e/d (tp-run-block s03-a-reference-logit-write-sets-only-its-addressed-logit
                            s03-the-fitted-logit-block-transaction-destination-is-its-decoded-row
                            nfix zp natp)
                           (tp-read tp-write tp-transaction tp-decode tp-count floor)))
          ("Subgoal *1/2"
           :use ((:instance s03-an-index-after-the-completed-row-decodes-to-a-later-logit
                            (index (- (tp-count (s03-reference-head-logit-block pos)) remaining)))))))
