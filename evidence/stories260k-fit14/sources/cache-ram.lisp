(in-package "ACL2")
(include-book "cache-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (in-theory (disable tp-run-plan tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan
                           tp-layers tp-position tp-head m5d-plan-split (tau-system))))
(defun m5d-key (addr)
  (cons (butlast addr 1) (car (last addr))))
(defun m5d-lookup (key ram)
  (tp-get (cdr key) (tp-get (car key) ram)))
(defun-sk m5d-agree (dirty a b)
  (forall key
    (implies (and (consp key) (not (member-equal key dirty)))
             (equal (m5d-lookup key a) (m5d-lookup key b)))))
(in-theory (disable m5d-agree m5d-agree-necc))
(defthm m5d-agree-self (m5d-agree dirty ram ram)
  :hints (("Goal" :in-theory (enable m5d-agree))))
(local (defthm m5d-get-put
  (equal (tp-get k (put-assoc-equal j v ram)) (if (equal k j) v (tp-get k ram)))
  :hints (("Goal" :in-theory (enable tp-get)))))
(local (defthm m5d-lookup-write
  (implies (consp key)
           (equal (m5d-lookup key (tp-write addr v ram))
                  (if (equal key (m5d-key addr)) v (m5d-lookup key ram))))
  :hints (("Goal" :in-theory (enable tp-write)))))
(local (defthm m5d-member-remove
 (iff (member-equal k (remove-equal j xs))
      (and (not (equal k j)) (member-equal k xs)))))
(local (in-theory (disable m5d-key m5d-lookup remove-equal member-equal)))
(defthm m5d-same-write-kills-difference
  (implies (m5d-agree dirty a b)
           (m5d-agree (remove-equal (m5d-key addr) dirty)
                      (tp-write addr v a) (tp-write addr v b)))
  :hints (("Goal" :expand ((m5d-agree (remove-equal (m5d-key addr) dirty)
                                      (tp-write addr v a) (tp-write addr v b)))
                  :use ((:instance m5d-agree-necc
                         (key (m5d-agree-witness (remove-equal (m5d-key addr) dirty)
                                                (tp-write addr v a) (tp-write addr v b))))))))
(defthm m5d-head-only-write
  (implies (and (member-equal (m5d-key addr) dirty) (m5d-agree dirty a b))
           (m5d-agree dirty (tp-write addr v a) b))
  :hints (("Goal" :expand ((m5d-agree dirty (tp-write addr v a) b))
                  :use ((:instance m5d-agree-necc
                         (key (m5d-agree-witness dirty (tp-write addr v a) b)))))))
(defthm m5d-equal-read
 (implies (and (m5d-agree dirty a b) (not (member-equal (m5d-key addr) dirty)))
          (equal (tp-read addr a rom tape) (tp-read addr b rom tape)))
 :hints (("Goal" :use ((:instance m5d-agree-necc (key (m5d-key addr))))
          :in-theory (enable tp-read m5d-lookup m5d-key)))
 :rule-classes nil)

(defun m5d-dest-key (decoded)
  (m5d-key (tp-address (cadar decoded) (cadr decoded))))
(defun m5d-clean-inputs (args env dirty)
  (if (atom args) t
    (let ((x (car args)))
      (and (or (atom x) (member-eq (car x) '(:rom :tape))
               (not (member-equal (m5d-key (tp-address x env)) dirty)))
           (m5d-clean-inputs (cdr args) env dirty)))))
(local (defthm m5d-keyspace (equal (car (tp-address spec env)) (car spec))
          :hints (("Goal" :in-theory (enable tp-address)))))
(local (defthm m5d-immutable-read
  (implies (and (syntaxp (not (equal ram ''nil))) (member-eq (car addr) '(:rom :tape)))
           (equal (tp-read addr ram rom tape) (tp-read addr nil rom tape)))
  :hints (("Goal" :in-theory (enable tp-read member-equal)))))
(local (defthm m5d-clean-args-agree
 (implies (and (m5d-clean-inputs args env dirty) (m5d-agree dirty a b))
          (equal (tp-args args env a rom tape) (tp-args args env b rom tape)))
 :hints (("Goal" :induct (m5d-clean-inputs args env dirty) :in-theory (e/d (tp-args) (m5d-agree-self m5d-head-only-write m5d-same-write-kills-difference)))
         ("Subgoal *1/2" :use ((:instance m5d-equal-read (addr (tp-address (car args) env))))))))
(local (defthm m5d-tx-destination
  (equal (m5d-key (nth 2 (tp-transaction decoded a rom tape))) (m5d-dest-key decoded))
  :hints (("Goal" :in-theory (enable tp-transaction m5d-dest-key)))))
(local (defthm m5d-tx-clean
 (implies (and (m5d-clean-inputs (cddar decoded) (cadr decoded) dirty)
               (m5d-agree dirty a b))
          (equal (tp-transaction decoded a rom tape) (tp-transaction decoded b rom tape)))
 :hints (("Goal" :in-theory (enable tp-transaction member-equal)))))
(local (defthm m5d-write-clean-transaction
  (implies (and (m5d-clean-inputs (cddar dec) (cadr dec) dirty) (m5d-agree dirty a b))
           (let ((x (tp-transaction dec a rom tape)) (y (tp-transaction dec b rom tape)))
             (m5d-agree (remove-equal (m5d-dest-key dec) dirty)
                        (tp-write (nth 2 x) (nth 3 x) a) (tp-write (nth 2 y) (nth 3 y) b))))
  :hints (("Goal" :use ((:instance m5d-tx-clean (decoded dec))
                         (:instance m5d-same-write-kills-difference
                                    (addr (nth 2 (tp-transaction dec b rom tape)))
                                    (v (nth 3 (tp-transaction dec b rom tape))))
                         (:instance m5d-tx-destination (decoded dec) (a b)))
                    :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))))))
; Compute the read-before-write check for precisely the M1 counted block.
; A successful pass returns the remaining dirty locations after its writes.
(defun m5d-block-transfer (remaining block dirty)
  (if (zp remaining) (cons t dirty)
    (let* ((dec (tp-decode block (- (tp-count block) remaining)))
           (ok (m5d-clean-inputs (cddar dec) (cadr dec) dirty)))
      (if ok (m5d-block-transfer (1- remaining) block (remove-equal (m5d-dest-key dec) dirty))
        nil))))
(defun m5d-block-transfer-ind (n block dirty a b rom tape)
 (declare (xargs :measure (nfix n)))
 (if (zp n) (list dirty a b)
   (let* ((dec (tp-decode block (- (tp-count block) n)))
          (x (tp-transaction dec a rom tape)) (y (tp-transaction dec b rom tape)))
     (m5d-block-transfer-ind (1- n) block (remove-equal (m5d-dest-key dec) dirty)
       (tp-write (nth 2 x) (nth 3 x) a) (tp-write (nth 2 y) (nth 3 y) b) rom tape))))
(defthm m5d-block-read-before-write
 (implies (and (m5d-agree dirty a b) (car (m5d-block-transfer n block dirty)))
   (m5d-agree (cdr (m5d-block-transfer n block dirty))
              (tp-run-block n block a rom tape) (tp-run-block n block b rom tape)))
 :hints (("Goal" :induct (m5d-block-transfer-ind n block dirty a b rom tape)
                 :expand ((m5d-block-transfer n block dirty) (tp-run-block n block a rom tape) (tp-run-block n block b rom tape)) :in-theory (e/d (tp-run-block) (m5d-dest-key m5d-clean-inputs m5d-tx-clean m5d-head-only-write m5d-same-write-kills-difference))))
 :rule-classes nil)
