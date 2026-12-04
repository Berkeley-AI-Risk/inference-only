(in-package "ACL2")
(include-book "engine-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-engine tp-reply tp-slot tp-get tp-set tp-write tp-read
                   tp-decode tp-transaction tp-args tp-count m5d-block-transfer m5d-plan-transfer
                   m5d-inflight m5d-engine-valid m5d-agree m5d-agree-necc
                   m5d-clean-inputs m5d-key m5d-dest-key (tau-system))))

(defund m5d-cache-tail-check (plan index dirty)
 (if (atom plan) (cons t dirty)
   (let ((result (m5d-block-transfer (- (tp-count (car plan)) (nfix index))
                                      (car plan) dirty)))
     (and (car result) (m5d-plan-transfer (cdr plan) (cdr result))))))

(defthmd m5d-cache-tail-at-instruction-zero-is-the-checked-plan
 (equal (m5d-cache-tail-check plan 0 dirty) (m5d-plan-transfer plan dirty))
 :hints (("Goal" :in-theory (enable m5d-cache-tail-check m5d-plan-transfer)
                 :do-not-induct t)))

(local
 (defthmd m5d-cache-block-transfer-unroll-once
   (implies (posp n)
     (let ((decoded (tp-decode block (- (tp-count block) n))))
       (equal (m5d-block-transfer n block dirty)
              (and (m5d-clean-inputs (cddar decoded) (cadr decoded) dirty)
                   (m5d-block-transfer (1- n) block
                                        (remove-equal (m5d-dest-key decoded) dirty))))))
   :hints (("Goal" :expand ((m5d-block-transfer n block dirty))
                   :do-not-induct t))))

(local
 (defthmd m5d-cache-single-checked-instruction
   (implies (and (natp index) (posp (tp-count block)) (< index (tp-count block)))
     (let ((decoded (tp-decode block index)))
       (equal (m5d-block-transfer (- (tp-count block) index) block dirty)
              (and (m5d-clean-inputs (cddar decoded) (cadr decoded) dirty)
                   (m5d-block-transfer (- (tp-count block) (1+ index)) block
                                        (remove-equal (m5d-dest-key decoded) dirty))))))
   :hints (("Goal"
      :use ((:instance m5d-cache-block-transfer-unroll-once
               (n (- (tp-count block) index))))
      :do-not-induct t))))

(defthmd m5d-cache-tail-check-exposes-the-current-clean-read-and-the-next-tail
 (implies (and (consp plan) (natp index) (posp (tp-count (car plan)))
               (< index (tp-count (car plan))) (car (m5d-cache-tail-check plan index dirty)))
   (let* ((decoded (tp-decode (car plan) index))
          (next-dirty (remove-equal (m5d-dest-key decoded) dirty))
          (end (equal (1+ index) (tp-count (car plan)))))
     (and
       (m5d-clean-inputs (cddar decoded) (cadr decoded) dirty)
       (car (m5d-cache-tail-check (if end (cdr plan) plan)
                                  (if end 0 (1+ index)) next-dirty)))))
 :hints (("Goal"
   :use ((:instance m5d-cache-single-checked-instruction (block (car plan))))
   :expand ((:free (block keys) (m5d-block-transfer 0 block keys)))
   :in-theory (enable m5d-cache-tail-check m5d-cache-tail-at-instruction-zero-is-the-checked-plan)
   :do-not-induct t)))

(local
 (defthm m5d-cache-immutable-operand-ignores-ram
  (implies (and (syntaxp (not (equal ram ''nil))) (member-eq (car addr) '(:rom :tape)))
    (equal (tp-read addr ram rom tape) (tp-read addr nil rom tape)))
  :hints (("Goal" :in-theory (enable tp-read)))))

(local
 (defthm m5d-cache-address-retains-its-bank
  (equal (car (tp-address operand env)) (car operand))
  :hints (("Goal" :in-theory (enable tp-address)))))

(local
 (defthm m5d-clean-clock-operands-agree
  (implies (and (m5d-clean-inputs operands env dirty) (m5d-agree dirty a b))
    (equal (tp-args operands env a rom tape) (tp-args operands env b rom tape)))
  :hints (("Goal" :induct (m5d-clean-inputs operands env dirty)
     :in-theory (e/d (tp-args m5d-clean-inputs)
       (m5d-agree-self m5d-same-write-kills-difference m5d-head-only-write)))
    ("Subgoal *1/2" :use ((:instance m5d-equal-read (addr (tp-address (car operands) env))))))))

(defthmd m5d-cache-shadow-current-transaction-agrees-with-the-checked-ram
 (implies (and (m5d-clean-inputs (cddar decoded) (cadr decoded) dirty)
               (m5d-agree dirty a b))
  (equal (tp-transaction decoded a rom tape) (tp-transaction decoded b rom tape)))
 :hints (("Goal" :in-theory (enable tp-transaction)
     :do-not-induct t)))

(defund m5d-cache-shadow-step (rom s shadow dirty)
  (let* ((decoded (tp-decode (car (tp-get :plan s)) (tp-get :index s)))
         (tx (tp-transaction decoded shadow rom (tp-get :tape s)))
         (age (nfix (tp-get :age s))))
    (if (equal (1+ age) (tp-slot (car tx)))
        (list (tp-write (nth 2 tx) (nth 3 tx) shadow)
              (remove-equal (m5d-dest-key decoded) dirty))
      (list shadow dirty))))

(defund m5d-cache-shadow-p (s shadow dirty)
 (and (m5d-agree dirty (tp-get :ram s) shadow)
      (car (m5d-cache-tail-check (tp-get :plan s) (tp-get :index s) dirty))))

(local
 (defthm m5d-cached-reference-state-field-after-set
  (equal (tp-get a (tp-set b value s)) (if (equal a b) value (tp-get a s)))
  :hints (("Goal" :induct (put-assoc-equal b value s) :in-theory (enable tp-get tp-set)))))

(local
 (defthmd m5d-cached-reference-reply-retains-the-state-fields
  (and (equal (tp-get :plan (tp-reply kind word s)) (tp-get :plan s))
       (equal (tp-get :index (tp-reply kind word s)) (tp-get :index s))
       (equal (tp-get :ram (tp-reply kind word s)) (tp-get :ram s)))
  :hints (("Goal" :in-theory (enable tp-reply)))))

(local
 (defthmd m5d-shadow-valid-engine-exposes-the-real-control
  (implies (m5d-engine-valid rom s)
   (let ((plan (tp-get :plan s)) (ix (tp-get :index s)) (age (tp-get :age s)))
    (and (consp plan) (natp ix) (natp age) (< ix (tp-count (car plan)))
         (posp (tp-count (car plan)))
         (implies (not (zp age)) (equal (tp-get :txn s) (m5d-inflight rom s))))))
  :hints (("Goal" :in-theory (enable m5d-engine-valid m5d-positive-blocks)))))

(defthmd m5d-original-active-inflight-transaction-is-the-fresh-prefix-transaction
 (implies (and (m5d-engine-valid rom s) (m5d-cache-shadow-p s shadow dirty))
   (equal (m5d-inflight rom s)
          (tp-transaction (tp-decode (car (tp-get :plan s)) (tp-get :index s))
                          shadow rom (tp-get :tape s))))
 :hints (("Goal"
   :use (m5d-shadow-valid-engine-exposes-the-real-control
     (:instance m5d-cache-tail-check-exposes-the-current-clean-read-and-the-next-tail
        (plan (tp-get :plan s)) (index (tp-get :index s)))
     (:instance m5d-cache-shadow-current-transaction-agrees-with-the-checked-ram
        (decoded (tp-decode (car (tp-get :plan s)) (tp-get :index s)))
        (a (tp-get :ram s)) (b shadow) (tape (tp-get :tape s))))
   :in-theory (enable m5d-cache-shadow-p m5d-inflight)
   :do-not-induct t)))

(local
 (defthmd m5d-shadow-transaction-store-key
  (equal (m5d-key (nth 2 (tp-transaction decoded ram rom tape))) (m5d-dest-key decoded))
  :hints (("Goal" :in-theory (enable tp-transaction m5d-dest-key)))))

(defthmd m5d-original-engine-and-fresh-cache-shadow-remain-aligned-at-every-active-clock
 (implies (and (m5d-engine-valid rom s) (m5d-cache-shadow-p s shadow dirty))
   (let ((next-shadow (m5d-cache-shadow-step rom s shadow dirty)))
     (m5d-cache-shadow-p (mv-nth 0 (tp-engine rom s))
                         (car next-shadow) (cadr next-shadow))))
 :hints (("Goal"
   :use (m5d-shadow-valid-engine-exposes-the-real-control
         m5d-original-active-inflight-transaction-is-the-fresh-prefix-transaction
         (:instance m5d-cache-tail-check-exposes-the-current-clean-read-and-the-next-tail
           (plan (tp-get :plan s)) (index (tp-get :index s)))
         (:instance m5d-shadow-transaction-store-key
          (decoded (tp-decode (car (tp-get :plan s)) (tp-get :index s))) (ram shadow)
          (tape (tp-get :tape s))))
   :in-theory (e/d (tp-engine m5d-cache-shadow-p m5d-cache-shadow-step m5d-inflight
                     m5d-cached-reference-reply-retains-the-state-fields)
                   (m5d-agree-self m5d-head-only-write))
   :do-not-induct t)))
