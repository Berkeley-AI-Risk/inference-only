(in-package "ACL2")
(include-book "projection-output" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cache-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-count tp-run-plan tp-run-block tp-decode tp-write tp-transaction
                   s14-reference-span m5d-run-plan-append m5d-positions (tau-system))))

(defund m5d-fresh-block-prefix-ram (rom tape full block index)
  (let ((start (tp-run-plan (take block full) nil rom tape)))
    (s14-reference-span index 0 (nth block full) start rom tape)))

(local
 (defthmd m5d-take-one-more-includes-the-next-literal-block
  (implies (and (natp n) (< n (len blocks)))
    (equal (take (1+ n) blocks) (append (take n blocks) (list (nth n blocks)))))
  :hints (("Goal" :induct (nth n blocks)
       :in-theory (enable take nth) :do-not '(generalize)))))

(local
 (defthmd m5d-reference-span-one-clock-writes-the-current-literal-transaction
  (equal (s14-reference-span 1 index block ram rom tape)
         (let ((tx (tp-transaction (tp-decode block index) ram rom tape)))
           (tp-write (nth 2 tx) (nth 3 tx) ram)))
  :hints (("Goal" :expand ((s14-reference-span 1 index block ram rom tape))))))

(defthmd m5d-fresh-reference-prefix-extends-by-the-literal-transaction
  (implies (and (natp block) (natp index))
    (let* ((old (m5d-fresh-block-prefix-ram rom tape full block index))
           (tx (tp-transaction (tp-decode (nth block full) index) old rom tape)))
      (equal (m5d-fresh-block-prefix-ram rom tape full block (1+ index))
             (tp-write (nth 2 tx) (nth 3 tx) old))))
  :hints (("Goal"
    :use ((:instance s14-reference-span-split
            (n index) (m 1) (i 0)
            (block (nth block full)) (ram (tp-run-plan (take block full) nil rom tape))))
    :in-theory (enable m5d-fresh-block-prefix-ram
                      m5d-reference-span-one-clock-writes-the-current-literal-transaction)
    :do-not-induct t)))

(defthmd m5d-completing-one-reference-block-aligns-with-the-next-zero-offset
  (implies (and (natp block) (< block (len full)) (natp (tp-count (nth block full))))
    (equal (m5d-fresh-block-prefix-ram rom tape full block (tp-count (nth block full)))
           (m5d-fresh-block-prefix-ram rom tape full (1+ block) 0)))
  :hints (("Goal"
   :use ((:instance s14-reference-span-is-the-m1-block-suffix
            (n (tp-count (nth block full))) (block (nth block full))
            (ram (tp-run-plan (take block full) nil rom tape)))
         (:instance m5d-run-plan-append (a (take block full))
                    (b (list (nth block full))) (ram nil)))
   :expand ((:free (ram) (tp-run-plan (list (nth block full)) ram rom tape))
            (:free (ram) (tp-run-plan nil ram rom tape)))
   :in-theory (enable m5d-fresh-block-prefix-ram m5d-take-one-more-includes-the-next-literal-block)
   :do-not-induct t)))

(defthmd m5d-fresh-reference-prefix-starts-with-the-earlier-complete-blocks
  (equal (m5d-fresh-block-prefix-ram rom tape full block 0)
         (tp-run-plan (take block full) nil rom tape))
  :hints (("Goal" :in-theory (enable m5d-fresh-block-prefix-ram))))
