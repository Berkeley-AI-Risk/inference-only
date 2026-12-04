(in-package "ACL2")
(include-book "reference-cache-live" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-count tp-get tp-set tp-run-plan tp-run-block tp-decode tp-write
                   tp-transaction m5d-agree m5d-agree-necc m5d-plan-transfer m5d-block-transfer
                   m5d-canonicalizable m5d-canonical-plan m5d-outside-plan
                   m5d-banksetp m5d-entry m5d-remainder tp-head tp-position tp-layer
                   tp-layers tp-plan m5d-key m5d-cache-shadow-p (tau-system))))

(local
 (defthm m5d-transfer-consecutive-plans
   (equal (m5d-plan-transfer (append a b) dirty)
          (let ((middle (m5d-plan-transfer a dirty)))
            (and (car middle) (m5d-plan-transfer b (cdr middle)))))
   :hints (("Goal" :induct (m5d-plan-transfer a dirty)
                    :in-theory (enable m5d-plan-transfer)))))

(local
 (defthmd m5d-initial-position-is-the-entry-and-tail
   (equal (append (m5d-entry pos) (m5d-remainder pos)) (tp-position pos))
   :hints (("Goal" :in-theory (enable m5d-entry m5d-remainder tp-position
                                     tp-layers tp-layer tp-rms tp-block)))))

(local
 (defthmd m5d-reference-launch-entry-has-the-canonical-footprint
   (and (m5d-canonicalizable (m5d-entry pos))
        (equal (m5d-canonical-plan (m5d-entry pos)) (m5d-entry 0)))
   :hints (("Goal" :in-theory (enable m5d-entry tp-position tp-layers tp-layer tp-rms
                 tp-block m5d-canonicalizable m5d-canonical-plan)))))

(local
 (defthmd m5d-checked-reference-entry-erases-every-early-head-key
   (equal (m5d-plan-transfer (m5d-entry pos) *m5d-head-writes*) (cons t *m5d-private*))
   :hints (("Goal" :use (m5d-reference-launch-entry-has-the-canonical-footprint
          (:instance m5d-canonical-transfer (plan (m5d-entry pos)) (dirty *m5d-head-writes*)))
      :in-theory (union-theories '((:e m5d-plan-transfer) (:e m5d-entry))
                     (theory 'minimal-theory))))))

(local
 (defthmd m5d-original-layer-ignores-private-logit-maximum-and-winner
   (m5d-outside-plan (tp-layer layer pos) *m5d-private-banks*)
   :hints (("Goal" :in-theory (enable tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                                     m5d-outside-plan)))))

(local
 (defthm m5d-all-original-layers-ignore-final-private-head-words
   (m5d-outside-plan (tp-layers count pos) *m5d-private-banks*)
   :hints (("Goal" :induct (tp-layers count pos)
                    :in-theory (enable tp-layers m5d-original-layer-ignores-private-logit-maximum-and-winner)))))

(local
 (defthmd m5d-full-position-does-not-reference-final-private-head-words
   (m5d-outside-plan (tp-position pos) *m5d-private-banks*)
   :hints (("Goal" :in-theory (enable tp-position tp-block m5d-outside-plan)))))

(local
 (defthm m5d-tail-blocks-retain-excluded-banks
   (implies (m5d-outside-plan plan banks) (m5d-outside-plan (nthcdr index plan) banks))
   :hints (("Goal" :induct (nthcdr index plan) :in-theory (enable m5d-outside-plan)))))

(local
 (defthmd m5d-first-position-check-erases-its-prior-rms-work
  (equal (m5d-plan-transfer (tp-position pos) *m5d-head-writes*) (cons t *m5d-private*))
  :hints (("Goal"
    :use (m5d-checked-reference-entry-erases-every-early-head-key
          m5d-initial-position-is-the-entry-and-tail
          (:instance m5d-transfer-consecutive-plans (a (m5d-entry pos)) (b (m5d-remainder pos))
                    (dirty *m5d-head-writes*))
          (:instance m5d-outside-plan-preserves (plan (m5d-remainder pos))
                      (dirty *m5d-private*) (banks *m5d-private-banks*))
          (:instance m5d-tail-blocks-retain-excluded-banks (plan (tp-position pos))
                     (index 6) (banks *m5d-private-banks*))
          m5d-full-position-does-not-reference-final-private-head-words)
    :in-theory (union-theories '(m5d-remainder
                  (:e m5d-banksetp) (:e true-listp) (:e member-equal)
                  car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd m5d-fresh-head-check-clears-every-final-private-word
  (and (equal (m5d-plan-transfer (tp-head pos) *m5d-private*) '(t))
       (equal (m5d-plan-transfer (tp-head pos) *m5d-head-writes*) '(t)))
  :hints (("Goal"
    :use ((:instance m5d-canonical-transfer (plan (tp-head pos)) (dirty *m5d-private*))
          (:instance m5d-canonical-transfer (plan (tp-head pos)) (dirty *m5d-head-writes*)))
    :in-theory (e/d (tp-head tp-rms tp-block m5d-canonical-plan m5d-canonicalizable (:e m5d-plan-transfer))
                     (m5d-plan-transfer))
    :do-not-induct t))))

(local
 (defthmd m5d-canonical-tail-positions-and-final-head-clear-private-words
   (equal (m5d-plan-transfer (tp-plan pos count) *m5d-private*) '(t))
   :hints (("Goal" :induct (tp-plan pos count)
         :in-theory (enable tp-plan m5d-fresh-head-check-clears-every-final-private-word))
       ("Subgoal *1/2" :use ((:instance m5d-outside-plan-preserves (plan (tp-position pos))
                    (dirty *m5d-private*) (banks *m5d-private-banks*))
                   m5d-full-position-does-not-reference-final-private-head-words)
           :expand ((tp-plan pos count))
           :in-theory (enable tp-plan m5d-transfer-consecutive-plans (:e m5d-banksetp))))))

(defthmd m5d-checked-original-step-plan-has-no-stale-head-scratch-reads
 (equal (m5d-cache-tail-check (tp-plan start count) 0 *m5d-head-writes*) '(t))
 :hints (("Goal"
    :use ((:instance m5d-canonical-tail-positions-and-final-head-clear-private-words
                     (pos (1+ start)) (count (1- count)))
          (:instance m5d-fresh-head-check-clears-every-final-private-word (pos (1- start)))
          (:instance m5d-first-position-check-erases-its-prior-rms-work (pos start)))
    :in-theory (enable tp-plan m5d-cache-tail-at-instruction-zero-is-the-checked-plan)
    :cases ((zp count)) :do-not-induct t)))

(local
 (defthmd m5d-full-reference-prefix-is-positions-followed-by-head
   (equal (m5d-full-ram rom tape)
          (tp-run-plan (tp-head (1- (len tape))) (m5d-prefix-ram rom tape) rom tape))
   :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (len tape)) (more 0)))
        :expand ((tp-plan (len tape) 0))
        :in-theory (enable m5d-full-ram m5d-prefix-ram)))))

(local
 (defthmd m5d-fresh-prefix-agreement-transitive
   (implies (and (m5d-agree dirty a b) (m5d-agree dirty b c)) (m5d-agree dirty a c))
   :hints (("Goal" :expand ((m5d-agree dirty a c))
     :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty a c)))
           (:instance m5d-agree-necc (a b) (b c) (key (m5d-agree-witness dirty a c))))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd m5d-cached-ref-start-agrees-with-positions-before-the-old-head
   (implies (m5d-agree *m5d-head-writes* ram (m5d-full-ram rom prefix))
      (m5d-agree *m5d-head-writes* ram (m5d-prefix-ram rom prefix)))
   :hints (("Goal"
     :use ((:instance m5d-full-reference-prefix-is-positions-followed-by-head (tape prefix))
           (:instance m5d-fresh-prefix-agreement-transitive
             (dirty *m5d-head-writes*) (a ram) (b (m5d-full-ram rom prefix))
             (c (m5d-prefix-ram rom prefix)))
           (:instance m5d-old-head-preserves-nonhead-cells
               (pos (1- (len prefix))) (ram (m5d-prefix-ram rom prefix)) (tape prefix)))
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm m5d-cached-ref-launch-keeps-unrelated-state-fields
   (equal (tp-get k (tp-set h v s)) (if (equal h k) v (tp-get k s)))
   :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))

(defthmd m5d-an-original-step-starts-with-a-fresh-reference-shadow
  (let* ((tape (tp-get :tape s))
         (cached (nfix (tp-get :cached s)))
         (plan (tp-plan cached (- (len tape) cached)))
         (next (m5d-start-engine plan owner s)))
    (implies (m5d-idle-numerical-p s rom)
      (m5d-cache-shadow-p next (m5d-prefix-ram rom (take cached tape)) *m5d-head-writes*)))
  :hints (("Goal"
    :use ((:instance m5d-cached-ref-start-agrees-with-positions-before-the-old-head
             (ram (tp-get :ram s)) (prefix (take (nfix (tp-get :cached s)) (tp-get :tape s))))
         (:instance m5d-checked-original-step-plan-has-no-stale-head-scratch-reads
                    (start (nfix (tp-get :cached s)))
                    (count (- (len (tp-get :tape s)) (nfix (tp-get :cached s))))))
    :in-theory (enable m5d-idle-numerical-p m5d-cache-shadow-p m5d-start-engine)
    :do-not-induct t)))
