(in-package "ACL2")
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun s03-reference-released-prefix-length (pins edge rom reference budget)
  (declare (xargs :measure (len pins)))
  (if (or (endp pins) (zp budget) (not (equal (caar pins) 1))
          (s03-sampled-reference-receives-clear-p reference))
      0
    (mv-let (next effects commit) (ts-cycle (car pins) edge rom reference)
      (declare (ignore effects commit))
      (1+ (s03-reference-released-prefix-length (cdr pins) (1+ edge) rom next (1- budget))))))

(defthmd s03-the-bounded-reference-release-prefix-fits-the-history-and-clock-budget
  (let ((count (s03-reference-released-prefix-length pins edge rom reference budget)))
    (and (natp count) (<= count (len pins)) (<= count (nfix budget))))
  :hints (("Goal"
           :induct (s03-reference-released-prefix-length pins edge rom reference budget)
           :in-theory (e/d (s03-reference-released-prefix-length len natp nfix zp)
                           (ts-cycle s03-sampled-reference-receives-clear-p mv-nth)))))

(defthmd s03-the-bounded-reference-release-prefix-keeps-every-selected-clock-uncancelled
  (let* ((count (s03-reference-released-prefix-length pins edge rom reference budget))
         (prefix (take count pins)))
    (s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom reference))
  :hints (("Goal"
           :induct (s03-reference-released-prefix-length pins edge rom reference budget)
           :in-theory (e/d (s03-reference-released-prefix-length s03-reference-service-prefix-is-released-and-uncancelled-p
                            take zp)
                           (ts-cycle s03-sampled-reference-receives-clear-p mv-nth)))))

(defthmd s03-the-next-reference-pin-is-reset-or-clear-when-release-stops-before-the-budget
  (let* ((count (s03-reference-released-prefix-length pins edge rom reference budget))
         (prefix (take count pins))
         (suffix (nthcdr count pins))
         (next (s03-sampled-reference-after-pins prefix edge rom reference)))
    (implies (and (< count (nfix budget)) (< count (len pins)))
      (and (consp suffix)
           (or (not (equal (caar suffix) 1))
               (s03-sampled-reference-receives-clear-p next)))))
  :hints (("Goal"
           :induct (s03-reference-released-prefix-length pins edge rom reference budget)
           :in-theory (e/d (s03-reference-released-prefix-length s03-sampled-reference-after-pins
                            len nthcdr take natp nfix zp)
                           (ts-cycle s03-sampled-reference-receives-clear-p mv-nth)))))
