(in-package "ACL2")
(include-book "reference-sampled-normalization-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-reference-remaining-prefix-ram (prefix index ram rom tape)
  (if (consp prefix)
      (tp-run-plan (cdr prefix)
                   (tp-run-block (- (tp-count (car prefix)) (nfix index))
                                 (car prefix) ram rom tape)
                   rom tape)
    ram))

(local (defthmd s03-the-next-index-skips-the-transaction-just-written
  (implies (and (natp index) (< index (tp-count block)))
    (equal (tp-run-block (- (tp-count block) index) block ram rom tape)
           (let* ((tx (tp-transaction (tp-decode block index) ram rom tape))
                  (next (tp-write (nth 2 tx) (nth 3 tx) ram)))
             (tp-run-block (- (tp-count block) (1+ index)) block next rom tape))))
  :hints (("Goal"
           :expand ((tp-run-block (- (tp-count block) index) block ram rom tape))
           :in-theory (disable tp-decode tp-transaction tp-write tp-count tp-run-block)
           :do-not-induct t))))

(defthmd s03-a-reference-prefix-computation-starting-at-instruction-zero-is-the-plan-execution
  (equal (s03-reference-remaining-prefix-ram prefix 0 ram rom tape)
         (tp-run-plan prefix ram rom tape))
  :hints (("Goal"
           :expand ((tp-run-plan prefix ram rom tape))
           :in-theory (e/d (s03-reference-remaining-prefix-ram)
                           (tp-run-plan tp-run-block tp-count))
           :do-not-induct t)))

(defthmd stories260k-fit03-writing-the-next-reference-instruction-preserves-its-completed-prefix-ram
  (let* ((block (car prefix))
         (tx (tp-transaction (tp-decode block index) ram rom tape))
         (next (tp-write (nth 2 tx) (nth 3 tx) ram))
         (last (equal (1+ index) (tp-count block))))
    (implies (and (consp prefix) (natp index) (< index (tp-count block)))
      (equal (s03-reference-remaining-prefix-ram prefix index ram rom tape)
             (s03-reference-remaining-prefix-ram
               (if last (cdr prefix) prefix) (if last 0 (1+ index)) next rom tape))))
  :hints (("Goal"
           :use ((:instance s03-the-next-index-skips-the-transaction-just-written (block (car prefix))))
           :in-theory (e/d (s03-reference-remaining-prefix-ram
                            s03-a-reference-prefix-computation-starting-at-instruction-zero-is-the-plan-execution)
                           (tp-run-plan tp-decode tp-transaction tp-write tp-count
                            tp-get assoc-equal (tau-system)))
           :do-not-induct t)))
