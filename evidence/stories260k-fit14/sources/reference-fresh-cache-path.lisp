(in-package "ACL2")
(include-book "reference-fresh-block-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-cache-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable m5d-positions tp-plan tp-count tp-decode tp-run-plan tp-transaction
                         m5d-plan-split tp-engine tp-get tp-set tp-args tp-reads tp-address tp-value tp-reply m5d-prefix-ram m5d-engine-valid m5d-cache-shadow-p
                         m5d-cache-shadow-step m5d-inflight (tau-system))))

(defund m5d-canonical-active-block (s)
  (nfix (- (len (tp-plan 0 (len (tp-get :tape s)))) (len (tp-get :plan s)))))

(defund m5d-canonical-prefix-p (rom s shadow)
  (let* ((tape (tp-get :tape s))
         (plan (tp-get :plan s))
         (full (tp-plan 0 (len tape)))
         (block (m5d-canonical-active-block s))
         (index (tp-get :index s)))
    (and (consp plan)
         (< block (len full))
         (equal plan (nthcdr block full))
         (natp index)
         (equal shadow (m5d-fresh-block-prefix-ram rom tape full block index)))))

(local
 (defthm m5d-canonical-ref-selected-key-after-write
  (equal (tp-get k (tp-set h v s)) (if (equal k h) v (tp-get k s)))
  :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))

(local
 (defthmd m5d-canonical-entry-has-the-literal-split
  (let ((start (nfix cached)))
    (implies (<= start (len tape))
      (equal (tp-plan 0 (len tape))
        (append (m5d-positions 0 start) (tp-plan start (- (len tape) start))))))
  :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (nfix cached))
                                      (more (- (len tape) (nfix cached)))))
                   :in-theory (disable m5d-plan-split)
                   :do-not-induct t))))

(local
 (defthmd m5d-canonical-plan-rejoins-the-two-tape-pieces
  (implies (and (true-listp tape) (natp cached) (<= cached (len tape)))
    (equal (tp-run-plan (m5d-positions 0 cached) nil rom tape)
           (m5d-prefix-ram rom (take cached tape))))
  :hints (("Goal"
     :use ((:instance m5d-compute-on-prefix (plan (m5d-positions 0 cached)) (ram nil)
                     (tape (take cached tape)) (suffix (nthcdr cached tape))))
     :in-theory (e/d (m5d-prefix-ram) (m5d-compute-on-prefix))
     :do-not-induct t))))

(local
 (defthmd m5d-canonical-take-exactly-the-first-listed-blocks
  (implies (true-listp a) (equal (take (len a) (append a b)) a))
  :hints (("Goal" :induct (len a) :in-theory (enable take len append)))))

(local
 (defthmd m5d-canonical-drop-exactly-the-first-listed-blocks
  (equal (nthcdr (len a) (append a b)) b)
  :hints (("Goal" :induct (len a) :in-theory (enable nthcdr len append)))))

(local
 (defthm m5d-canonical-positions-are-proper
   (true-listp (m5d-positions pos n))
   :hints (("Goal" :induct (m5d-positions pos n) :in-theory (enable m5d-positions)))))

(local
 (defthm m5d-canonical-suffix-has-positive-length
   (consp (tp-plan pos n))
   :hints (("Goal" :induct (tp-plan pos n)
        :in-theory (enable tp-plan tp-head tp-position)))))

(local
 (defthm m5d-canonical-nonempty-plan-has-positive-length
   (< 0 (len (tp-plan pos n)))
   :rule-classes (:rewrite :linear)
   :hints (("Goal" :use (m5d-canonical-suffix-has-positive-length)
                   :expand ((len (tp-plan pos n)))))))

(local
 (defthm m5d-canonical-zero-prefix-has-initial-ram
   (and (equal (m5d-positions pos 0) nil)
        (equal (m5d-prefix-ram rom nil) nil)
        (equal (tp-run-plan nil ram rom tape) ram))
   :hints (("Goal" :expand ((m5d-positions pos 0) (m5d-prefix-ram rom nil)
                             (tp-run-plan nil nil rom nil) (tp-run-plan nil ram rom tape))))))

(local
 (defthm m5d-canonical-nfix-nat-is-itself
   (implies (natp x) (equal (nfix x) x))))

(local
 (defthm m5d-canonical-length-subtracts-existing-suffix
   (equal (nfix (- (len (append a b)) (len b))) (len a))))

(defthmd m5d-cached-acceptance-begins-at-the-fresh-canonical-block
 (let* ((tape (tp-get :tape s))
        (cached (nfix (tp-get :cached s)))
        (plan (tp-plan cached (- (len tape) cached))))
   (implies (and (true-listp tape) (<= cached (len tape)))
     (m5d-canonical-prefix-p rom (m5d-start-engine plan owner s)
                             (m5d-prefix-ram rom (take cached tape)))))
 :hints (("Goal"
   :use ((:instance m5d-canonical-entry-has-the-literal-split
             (cached (tp-get :cached s)) (tape (tp-get :tape s)))
         (:instance m5d-canonical-plan-rejoins-the-two-tape-pieces
             (cached (nfix (tp-get :cached s))) (tape (tp-get :tape s))))
   :in-theory (e/d (m5d-canonical-prefix-p m5d-canonical-active-block
       m5d-start-engine m5d-fresh-reference-prefix-starts-with-the-earlier-complete-blocks
       m5d-canonical-take-exactly-the-first-listed-blocks
       m5d-canonical-drop-exactly-the-first-listed-blocks)
       (m5d-agree m5d-full-ram m5d-plan-split nfix))
   :do-not-induct t)))

(defthmd m5d-canonical-prefix-head-is-the-current-literal-block
  (implies (m5d-canonical-prefix-p rom s shadow)
    (equal (car (tp-get :plan s))
           (nth (m5d-canonical-active-block s) (tp-plan 0 (len (tp-get :tape s)))) ))
  :hints (("Goal" :in-theory (enable m5d-canonical-prefix-p))))

(local
 (defthmd m5d-canonical-drop-the-next-block
  (implies (natp n)
     (equal (nthcdr (1+ n) a) (cdr (nthcdr n a))))
  :hints (("Goal" :induct (nthcdr n a) :in-theory (enable nthcdr)))))

(local
 (defthm m5d-canonical-positive-plan-is-a-proper-list
   (implies (m5d-positive-blocks p) (true-listp p))
   :hints (("Goal" :induct (m5d-positive-blocks p)))))

(local
 (defthmd m5d-canonical-engine-types-and-uses-the-literal-transaction
   (implies (m5d-engine-valid rom s)
     (let* ((plan (tp-get :plan s)) (index (tp-get :index s)) (age (tp-get :age s)))
       (and (consp plan) (true-listp plan) (natp index) (natp age) (< index (tp-count (car plan)))
            (posp (tp-count (car plan)))
            (implies (not (zp age)) (equal (tp-get :txn s) (m5d-inflight rom s))))))
   :hints (("Goal" :in-theory (enable m5d-engine-valid m5d-positive-blocks)))))

(local
 (defthmd m5d-canonical-last-clock-equality
   (implies (acl2-numberp a)
     (equal (equal (+ 1 a) (tp-slot op))
            (equal a (+ -1 (tp-slot op)))))
   :hints (("Goal" :in-theory (enable tp-slot)))))

(local
 (defthmd m5d-canonical-reply-frames-the-four-needed-fields
   (implies (member-eq k '(:plan :tape :index :age))
      (equal (tp-get k (tp-reply op val s)) (tp-get k s)))
   :hints (("Goal" :in-theory (enable tp-reply)))))

(local
 (defthmd m5d-canonical-literal-engine-view
   (let* ((next (mv-nth 0 (tp-engine rom s)))
          (plan (tp-get :plan s))
          (index (tp-get :index s))
          (age (tp-get :age s))
          (tx (m5d-inflight rom s))
          (retire (equal (1+ age) (tp-slot (car tx))))
          (end-block (equal (1+ index) (tp-count (car plan)))))
     (implies (and (m5d-engine-valid rom s) (tp-get :plan next))
       (and (equal (tp-get :tape next) (tp-get :tape s))
            (equal (tp-get :plan next) (if (and retire end-block) (cdr plan) plan))
            (equal (tp-get :index next) (if retire (if end-block 0 (1+ index)) index)))))
   :hints (("Goal"
     :use (m5d-canonical-engine-types-and-uses-the-literal-transaction
          (:instance m5d-canonical-last-clock-equality
                (a (tp-get :age s)) (op (car (m5d-inflight rom s)))))
     :in-theory (e/d (tp-engine m5d-inflight m5d-canonical-reply-frames-the-four-needed-fields)
                    (tp-reads tp-transaction tp-slot tp-reply tp-get tp-set tp-read tp-write butlast m5d-engine-valid))
     :do-not-induct t))))

(local
 (defthmd m5d-canonical-advance-drops-one-plan-block
  (implies (and (natp block) (consp (cdr plan)) (equal plan (nthcdr block full)) (< block (len full)))
      (and (< (1+ block) (len full))
           (equal (cdr plan) (nthcdr (1+ block) full))
           (equal (nfix (- (len full) (len (cdr plan)))) (1+ block))))
  :hints (("Goal"
    :use ((:instance m5d-canonical-drop-the-next-block (n block) (a full))
          (:instance len-of-nthcdr (n block) (l full)))
    :in-theory (disable nthcdr nthcdr-of-cdr)
    :expand ((:free (a) (len (cons a (cdr plan)))))
    :do-not-induct t))))

(local
 (defthmd m5d-canonical-last-instruction-enters-the-next-block
  (let* ((old (m5d-fresh-block-prefix-ram rom tape full block index))
         (blk (nth block full))
         (tx (tp-transaction (tp-decode blk index) old rom tape)))
    (implies (and (natp block) (natp index) (< block (len full))
                  (equal (tp-count blk) (1+ index)))
       (equal (tp-write (nth 2 tx) (nth 3 tx) old)
              (m5d-fresh-block-prefix-ram rom tape full (1+ block) 0))))
  :hints (("Goal"
    :use (m5d-fresh-reference-prefix-extends-by-the-literal-transaction
          m5d-completing-one-reference-block-aligns-with-the-next-zero-offset)
    :in-theory (disable tp-count tp-write tp-transaction tp-decode)
    :do-not-induct t))))

(defthmd m5d-canonical-shadow-preserves-exact-prefix-on-a-live-clock
  (let ((next (mv-nth 0 (tp-engine rom s))))
    (implies (and (m5d-canonical-prefix-p rom s shadow)
                  (m5d-engine-valid rom s)
                  (m5d-cache-shadow-p s shadow dirty)
                  (tp-get :plan next))
      (m5d-canonical-prefix-p rom next (car (m5d-cache-shadow-step rom s shadow dirty)))))
  :hints (("Goal"
     :use (m5d-original-active-inflight-transaction-is-the-fresh-prefix-transaction
           m5d-canonical-prefix-head-is-the-current-literal-block
           m5d-canonical-literal-engine-view
           m5d-canonical-engine-types-and-uses-the-literal-transaction
           (:instance m5d-canonical-last-instruction-enters-the-next-block
              (tape (tp-get :tape s)) (full (tp-plan 0 (len (tp-get :tape s))))
              (block (m5d-canonical-active-block s)) (index (tp-get :index s)))
           (:instance m5d-canonical-advance-drops-one-plan-block
              (plan (tp-get :plan s)) (block (m5d-canonical-active-block s))
              (full (tp-plan 0 (len (tp-get :tape s)))) ))
     :in-theory (e/d (m5d-cache-shadow-step m5d-inflight
                m5d-canonical-prefix-p m5d-canonical-active-block
                m5d-fresh-reference-prefix-extends-by-the-literal-transaction
                m5d-completing-one-reference-block-aligns-with-the-next-zero-offset)
              (tp-read tp-write tp-slot open-small-nthcdr nthcdr nthcdr-of-cdr nthcdr-when-zp
               m5d-plan-split tp-engine len-of-nthcdr))
     :do-not-induct t)))
