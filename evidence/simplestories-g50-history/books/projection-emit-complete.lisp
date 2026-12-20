(in-package "SV")

(include-book "projection-emit-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-wrapper" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(defun fq468-projection-emit-row-prefix (count)
  (if (zp count)
      nil
    (append (fq468-projection-emit-row-prefix (1- count)) (list (1- count)))))

(defun fq468-projection-emit-token-rows (tokens)
  (if (endp tokens)
      nil
    (cons (cadar tokens) (fq468-projection-emit-token-rows (cdr tokens)))))

(defun fq468-projection-emit-observed-rows (records)
  (if (endp records)
      nil
    (cons (caar records) (fq468-projection-emit-observed-rows (cdr records)))))

(local (defthm fq468-projection-emit-token-rows-append
  (equal (fq468-projection-emit-token-rows (append a b))
         (append (fq468-projection-emit-token-rows a) (fq468-projection-emit-token-rows b)))))

(local (defthm fq468-projection-emit-observed-rows-of-token-results
  (equal (fq468-projection-emit-observed-rows (fq468-projection-scale-token-results tokens))
         (fq468-projection-emit-token-rows tokens))))

(local (defthm fq468-projection-emit-length-of-row-prefix
  (equal (len (fq468-projection-emit-row-prefix count)) (nfix count))))

(local (defthm fq468-projection-emit-nth-of-row-prefix
  (implies (and (natp index) (natp count) (< index count))
           (equal (nth index (fq468-projection-emit-row-prefix count)) index))
  :hints (("Goal" :induct (fq468-projection-emit-row-prefix count)))))

(local (defthm fq468-projection-emit-length-of-token-rows
  (equal (len (fq468-projection-emit-token-rows tokens)) (len tokens))))

(local (defthm fq468-projection-emit-nonempty-pending-has-positive-length
  (implies (consp tokens) (< 0 (len tokens)))
  :hints (("Goal" :expand ((len tokens))))
  :rule-classes :linear))

(local (defthm fq468-projection-emit-empty-true-list
  (implies (and (true-listp tokens) (equal (len tokens) 0))
           (equal tokens nil))
  :hints (("Goal" :cases ((consp tokens))
           :in-theory (enable len true-listp)))
  :rule-classes nil))

(local (defthm fq468-projection-emit-nth-after-prefix
  (equal (nth (len a) (append a b)) (car b))
  :hints (("Goal" :induct (append a b)))))

(local (defthm fq468-projection-emit-append-equality-fixes-length
  (implies (equal (append a b) c)
           (equal (+ (len a) (len b)) (len c)))
  :hints (("Goal" :use ((:instance acl2::len-of-append (acl2::x a) (acl2::y b)))
           :in-theory (disable acl2::len-of-append)))
  :rule-classes nil))

(local (defthm fq468-projection-emit-next-row-starts-after-the-retired-prefix
  (implies (and (consp pending) (natp count)
                (equal (fq468-projection-emit-token-rows (append retired pending))
                       (fq468-projection-emit-row-prefix count)))
           (and (equal (cadar pending) (len retired))
                (< (len retired) count)))
  :hints (("Goal"
           :use ((:instance fq468-projection-emit-length-of-token-rows (tokens (append retired pending)))
                 (:instance fq468-projection-emit-length-of-token-rows (tokens retired))
                 (:instance fq468-projection-emit-length-of-token-rows (tokens pending))
                 (:instance fq468-projection-emit-append-equality-fixes-length
                            (a (fq468-projection-emit-token-rows retired))
                            (b (fq468-projection-emit-token-rows pending))
                            (c (fq468-projection-emit-row-prefix count)))
                 (:instance fq468-projection-emit-nth-of-row-prefix (index (len retired)))
                 (:instance fq468-projection-emit-nth-after-prefix
                            (a (fq468-projection-emit-token-rows retired))
                            (b (fq468-projection-emit-token-rows pending))))
           :in-theory (disable fq468-projection-emit-nth-of-row-prefix
                               fq468-projection-emit-length-of-token-rows
                               fq468-projection-emit-nth-after-prefix nth)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-prefix-adds-its-next-row
  (implies (natp count)
           (equal (fq468-projection-emit-row-prefix (+ 1 count))
                  (append (fq468-projection-emit-row-prefix count) (list count))))
  :hints (("Goal" :expand ((fq468-projection-emit-row-prefix (+ 1 count)))))))

(local (defthm fq468-projection-emit-issue-carries-the-preincrement-row
  (let ((record (fq468-projection-scale-issued-data engine tiles k outs))
        (count (fq468-projection-emit-count engine k outs)))
    (implies (and (posp lanes) (<= lanes 64) (fq468-projection-emit-clock lanes engine k outs) record)
             (equal (car record) count)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-scale-issued-data
                            fq468-projection-scale-tile-data fq468-projection-emit-count
                            acl2::loghead-identity unsigned-byte-p integer-range-p)
                           (logext loghead logtail nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-issue-count-is-the-rank-of-the-next-admission
  (let* ((clock (+ k (* 2 (1- n))))
         (prior (fq468-projection-scale-admissions (1- n) k engine tiles outs))
         (count (fq468-projection-emit-count engine clock outs)))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (fq468-projection-emit-clock lanes engine clock outs)
                  (equal (fq468-projection-emit-token-rows prior) (fq468-projection-emit-row-prefix count)))
             (equal (fq468-projection-emit-token-rows
                     (fq468-projection-scale-admissions n k engine tiles outs))
                    (fq468-projection-emit-row-prefix
                     (fq468-projection-emit-count engine (+ k (* 2 n)) outs)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-emit-issue-carries-the-preincrement-row (k (+ k (* 2 (1- n)))))
                 (:instance fq468-projection-emit-prefix-adds-its-next-row
                            (count (fq468-projection-emit-count engine (+ k (* 2 (1- n))) outs))))
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-scale-issued-data)
                           (fq468-projection-emit-row-prefix))
           :expand ((fq468-projection-scale-admissions n k engine tiles outs))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-emit-admissions-have-consecutive-rows
  (implies (and (natp k) (natp n) (posp lanes) (<= lanes 64)
                (equal (fq468-projection-emit-count engine k outs) 0)
                (fq468-projection-emit-window n k lanes engine outs))
           (equal (fq468-projection-emit-token-rows
                   (fq468-projection-scale-admissions n k engine tiles outs))
                  (fq468-projection-emit-row-prefix
                   (fq468-projection-emit-count engine (+ k (* 2 n)) outs))))
  :hints (("Goal" :induct (fq468-projection-emit-window n k lanes engine outs))
          ("Subgoal *1/2" :use fq468-projection-emit-issue-count-is-the-rank-of-the-next-admission))
  :rule-classes nil)

(local (defthm fq468-projection-emit-count-is-in-range
  (implies (and (natp k) (natp n) (posp lanes)
                (equal (fq468-projection-emit-count engine k outs) 0)
                (fq468-projection-emit-window n k lanes engine outs))
           (and (natp (fq468-projection-emit-count engine (+ k (* 2 n)) outs))
                (<= (fq468-projection-emit-count engine (+ k (* 2 n)) outs) lanes)))
  :hints (("Goal" :cases ((zp n))
           :expand ((fq468-projection-emit-window n k lanes engine outs))
           :in-theory (e/d (fq468-projection-emit-clock) (fq468-projection-emit-window))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-sampled-slot-three-retains-its-issue-row
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-valid 3 engine (+ k (* 2 n)) outs))
           (equal (fq468-projection-tile-pin 'row-3 engine (+ k (* 2 n)) outs)
                  (cadr (nth 3 (fq468-projection-scale-history n k engine tiles outs)))))
  :hints (("Goal"
           :use fq468-projection-scale-published-slot-follows-the-issue-history
           :in-theory (disable fq468-projection-sampled-postscale-follows-the-issue-history
                               fq468-projection-scale-history fq468-projection-scale-window
                               fq468-projection-scale-token-stages fq468-projection-scale-captured-stages
                               nth logext)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-pending-head-is-valid-slot-three
  (implies (nth 3 slots)
           (and (consp (fq468-projection-scale-pending slots))
                (equal (car (fq468-projection-scale-pending slots)) (nth 3 slots))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-pending)))))

(defthm fq468-projection-emit-each-offered-row-is-the-next-retirement
  (let* ((clock (+ k (* 2 n)))
         (retired (fq468-projection-scale-retired-tokens (fq468-projection-scale-events n k engine tiles outs))))
    (implies (and (natp k) (natp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine k outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1))
             (and (equal (fq468-projection-tile-pin 'row-3 engine clock outs) (len retired))
                  (< (len retired) lanes))))
  :hints (("Goal"
           :use (fq468-projection-emit-admissions-have-consecutive-rows
                 fq468-projection-emit-count-is-in-range
                 fq468-projection-live-emit-retires-the-ordered-prefix-of-admitted-tokens
                 fq468-projection-offered-postscale-result-is-from-its-original-issue
                 fq468-projection-emit-final-slot-is-valid-exactly-when-pending
                 fq468-projection-emit-sampled-slot-three-retains-its-issue-row
                 (:instance fq468-projection-emit-next-row-starts-after-the-retired-prefix
                            (count (fq468-projection-emit-count engine (+ k (* 2 n)) outs))
                            (pending (fq468-projection-scale-pending (fq468-projection-scale-history n k engine tiles outs)))
                            (retired (fq468-projection-scale-retired-tokens
                                      (fq468-projection-scale-events n k engine tiles outs)))))
           :in-theory (disable fq468-projection-scale-history fq468-projection-scale-events
                               fq468-projection-scale-admissions fq468-projection-scale-window
                               fq468-projection-emit-window nth logext)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-emit-last-handshake-adds-one-retirement
  (let* ((clock (+ k (* 2 (1- n))))
         (old (fq468-projection-scale-events (1- n) k engine tiles outs)))
    (implies (and (natp k) (posp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window (1- n) k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs)
                  (not (fq468-projection-scale-flush engine clock outs))
                  (fq468-projection-scale-takes-result engine clock outs))
             (equal (len (fq468-projection-scale-retired-tokens
                          (fq468-projection-scale-events n k engine tiles outs)))
                    (+ 1 (len (fq468-projection-scale-retired-tokens old))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-scale-handshake-requires-a-valid-slot-and-advance (n (1- n))))
           :expand ((fq468-projection-scale-events n k engine tiles outs))
           :in-theory (e/d (fq468-projection-scale-exit-events)
                           (fq468-projection-scale-history fq468-projection-scale-window
                            fq468-projection-scale-events nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-done-counts-all-lanes
  (let ((end (+ k (* 2 n))))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine k outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs)
                  (equal (fq468-projection-engine-phase engine end outs) 5))
             (and (natp (fq468-projection-emit-count engine end outs))
                  (<= (fq468-projection-emit-count engine end outs) lanes)
                  (equal (len (fq468-projection-scale-retired-tokens
                               (fq468-projection-scale-events n k engine tiles outs)))
                         lanes))))
  :hints (("Goal"
           :use ((:instance fq468-projection-emit-each-offered-row-is-the-next-retirement (n (1- n)))
                 fq468-projection-emit-last-handshake-adds-one-retirement)
           :expand ((fq468-projection-emit-window n k lanes engine outs)
                    (fq468-projection-scale-window n k engine tiles outs)
                    (fq468-projection-scale-retirement-window n k engine outs))
           :in-theory (e/d (fq468-projection-emit-clock fq468-projection-scale-takes-result)
                           (fq468-projection-scale-history fq468-projection-scale-events
                            fq468-projection-scale-window fq468-projection-scale-retirement-window
                            fq468-projection-emit-window nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-emit-complete-ledger-has-no-pending-rows
  (implies (and (natp count) (natp lanes) (<= count lanes)
                (equal (fq468-projection-emit-token-rows (append retired pending))
                       (fq468-projection-emit-row-prefix count))
                (true-listp pending)
                (equal (len retired) lanes))
           (and (not pending)
                (equal (fq468-projection-emit-token-rows retired) (fq468-projection-emit-row-prefix lanes))))
  :hints (("Goal"
           :use ((:instance fq468-projection-emit-length-of-token-rows (tokens retired))
                 (:instance fq468-projection-emit-length-of-token-rows (tokens pending))
                 (:instance fq468-projection-emit-append-equality-fixes-length
                            (a (fq468-projection-emit-token-rows retired))
                            (b (fq468-projection-emit-token-rows pending))
                            (c (fq468-projection-emit-row-prefix count)))
                 (:instance fq468-projection-emit-empty-true-list (tokens pending)))
           :in-theory (disable fq468-projection-emit-length-of-token-rows
                               fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-done-retires-all-expected-rows
  (let* ((end (+ k (* 2 n)))
         (slots (fq468-projection-scale-history n k engine tiles outs))
         (observed (fq468-projection-scale-observed-results n k engine outs)))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine k outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs)
                  (equal (fq468-projection-engine-phase engine end outs) 5))
             (and (equal (fq468-projection-emit-observed-rows observed)
                         (fq468-projection-emit-row-prefix lanes))
                  (not (fq468-projection-scale-pending slots)))))
  :hints (("Goal"
           :use (fq468-projection-emit-done-counts-all-lanes
                 fq468-projection-emit-admissions-have-consecutive-rows
                 fq468-projection-live-emit-retires-the-ordered-prefix-of-admitted-tokens
                 fq468-projection-scale-physical-results-are-the-ordered-retirements
                 (:instance fq468-projection-emit-complete-ledger-has-no-pending-rows
                            (count (fq468-projection-emit-count engine (+ k (* 2 n)) outs))
                            (pending (fq468-projection-scale-pending (fq468-projection-scale-history n k engine tiles outs)))
                            (retired (fq468-projection-scale-retired-tokens
                                      (fq468-projection-scale-events n k engine tiles outs)))))
           :in-theory (disable fq468-projection-scale-history fq468-projection-scale-admissions
                               fq468-projection-scale-events fq468-projection-emit-row-prefix
                               fq468-projection-scale-observed-results fq468-projection-scale-window
                               fq468-projection-scale-retirement-window fq468-projection-emit-window nth)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-emit-length-of-token-results
  (equal (len (fq468-projection-scale-token-results tokens)) (len tokens))))

(local (defthm fq468-projection-emit-offered-index-and-last-are-the-captured-fields
  (let ((row (fq468-projection-tile-pin 'row-3 engine k outs)))
    (implies (and (fq468-projection-emit-clock lanes engine k outs)
                  (fq468-projection-scale-output-clock engine k outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1))
             (and (equal (fq468-projection-tile-pin 'result-row engine k outs)
                         (+ (fq468-projection-tile-pin 'row-base engine k outs) row))
                  (equal (fq468-projection-tile-pin 'result-last engine k outs)
                         (if (equal row (1- lanes)) 1 0)))))
  :hints (("Goal" :in-theory (enable fq468-projection-emit-clock fq468-projection-scale-output-clock)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-emit-ordered-offer-passes-the-wrapper-row-guard
  (let* ((clock (+ k (* 2 n)))
         (base (fq468-projection-tile-pin 'row-base engine clock outs))
         (total (fq468-projection-tile-pin 'rows wrapper clock outs)))
    (implies (and (natp k) (natp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine k outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs)
                  (fq468-projection-emit-clock lanes engine clock outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-wrapper-result-window n k engine wrapper outs)
                  (fq468-projection-wrapper-result-counter-window n k wrapper outs)
                  (fq468-projection-result-wrapper-clock engine wrapper clock outs)
                  (natp base) (natp total) (<= (+ base lanes) total)
                  (equal (fq468-projection-tile-pin 'expected-row wrapper k outs) base)
                  (equal (fq468-projection-tile-pin 'group-last-row wrapper clock outs) (+ base (1- lanes)))
                  (equal (fq468-projection-tile-pin 'phase wrapper clock outs) 3)
                  (equal (fq468-projection-tile-pin 'integrated-fail wrapper clock outs) 0)
                  (equal (fq468-projection-tile-pin 'clear wrapper clock outs) 0)
                  (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1))
             (and (equal (fq468-projection-tile-pin 'result-error wrapper clock outs) 0)
                  (equal (fq468-projection-tile-pin 'result-valid wrapper clock outs) 1)
                  (equal (fq468-projection-tile-pin 'result-ready engine clock outs)
                         (if (equal (fq468-projection-tile-pin 'result-ready wrapper clock outs) 1) 1 0)))))
  :hints (("Goal"
           :use (fq468-projection-emit-each-offered-row-is-the-next-retirement
                 fq468-projection-scale-physical-results-are-the-ordered-retirements
                 fq468-projection-wrapper-expected-row-follows-its-accepted-count
                 (:instance fq468-projection-wrapper-admits-a-live-ordered-offer (k (+ k (* 2 n))))
                 (:instance fq468-projection-emit-offered-index-and-last-are-the-captured-fields (k (+ k (* 2 n)))))
           :in-theory (disable fq468-projection-emit-window fq468-projection-scale-retirement-window
                               fq468-projection-scale-window fq468-projection-wrapper-result-window
                               fq468-projection-wrapper-result-counter-window fq468-projection-scale-events
                               fq468-projection-scale-observed-results
                               fq468-projection-scale-token-results fq468-projection-scale-retired-tokens)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-wrapper-has-received-the-complete-group-at-done
  (let ((end (+ k (* 2 n))))
    (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                  (equal (fq468-projection-emit-count engine k outs) 0)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-emit-window n k lanes engine outs)
                  (fq468-projection-wrapper-result-window n k engine wrapper outs)
                  (equal (fq468-projection-engine-phase engine end outs) 5))
             (equal (fq468-projection-emit-observed-rows
                     (fq468-projection-wrapper-observed-results n k engine wrapper outs))
                    (fq468-projection-emit-row-prefix lanes))))
  :hints (("Goal"
           :use (fq468-projection-done-retires-all-expected-rows
                 fq468-projection-wrapper-publishes-the-same-ordered-result-records)
           :in-theory (disable fq468-projection-scale-window fq468-projection-emit-window
                               fq468-projection-scale-retirement-window fq468-projection-wrapper-result-window
                               fq468-projection-wrapper-observed-results fq468-projection-scale-observed-results
                               fq468-projection-emit-row-prefix)
           :do-not-induct t))
  :rule-classes nil)
