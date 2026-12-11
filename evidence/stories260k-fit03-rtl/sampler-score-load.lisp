(in-package "SV")
(include-book "sampler-row-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-load-sampler-score-rows (scores index packed)
  (if (endp scores) packed
    (s03-load-sampler-score-rows (cdr scores) (1+ (nfix index))
                                 (s03-sampler-row-update index packed (car scores)))))

(defthmd s03-sampler-score-load-covers-the-written-range
  (implies (and (natp index) (unsigned-byte-p 9 query)
                (<= (+ index (len scores)) 512))
    (equal (s03-sampler-row-value query (s03-load-sampler-score-rows scores index packed))
           (if (and (<= index query) (< query (+ index (len scores))))
               (loghead 40 (nth (- query index) scores))
             (s03-sampler-row-value query packed))))
  :hints (("Goal"
           :induct (s03-load-sampler-score-rows scores index packed)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-sampler-row-value s03-sampler-row-update loghead)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-sampler-row-update-preserves-every-other-row
                            (read-addr query) (write-addr index) (word (car scores)))))))

(defthm stories260k-fit03-loading-all-512-score-rows-replaces-all-prior-row-bits
  (implies (and (equal (len scores) 512) (unsigned-byte-p 9 query))
    (equal (s03-sampler-row-value query (s03-load-sampler-score-rows scores 0 packed))
           (loghead 40 (nth query scores))))
  :hints (("Goal" :use ((:instance s03-sampler-score-load-covers-the-written-range (index 0)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-sampler-row-value s03-load-sampler-score-rows loghead))))
  :rule-classes nil)
