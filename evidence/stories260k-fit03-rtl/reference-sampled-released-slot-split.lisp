(in-package "ACL2")
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Keep the first interrupted pin in the suffix. The reference receiver
; determines whether that pin would see CLEAR using its actual prior state.
(defun s03-split-released-slot-pins (count pins edge rom s)
  (if (or (zp count) (endp pins) (not (equal (caar pins) 1))
          (s03-sampled-reference-receives-clear-p s))
      (mv nil pins)
    (b* (((mv next & &) (ts-cycle (car pins) edge rom s))
         ((mv prefix suffix)
          (s03-split-released-slot-pins (1- count) (cdr pins) (1+ edge) rom next)))
      (mv (cons (car pins) prefix) suffix))))

(defthm s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
  (b* (((mv prefix suffix) (s03-split-released-slot-pins count pins edge rom s))
       (next (s03-sampled-reference-after-pins prefix edge rom s)))
    (and (true-listp prefix)
         (equal (append prefix suffix) pins)
         (<= (len prefix) (nfix count))
         (s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom s)
         (implies (and (consp suffix) (< (len prefix) (nfix count)))
           (or (not (equal (caar suffix) 1))
               (s03-sampled-reference-receives-clear-p next)))))
  :rule-classes nil
  :hints (("Goal"
           :induct (s03-split-released-slot-pins count pins edge rom s)
           :in-theory (e/d (s03-split-released-slot-pins s03-sampled-reference-after-pins
                            s03-reference-service-prefix-is-released-and-uncancelled-p
                            mv-nth len binary-append nfix)
                           (ts-cycle s03-sampled-reference-receives-clear-p)))))
