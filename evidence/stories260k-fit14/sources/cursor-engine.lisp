(in-package "ACL2")
(include-book "cursor-cost" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-slot tp-get tp-set tp-engine tp-reply tp-reads tp-frame tp-crc tp-crc-bits tp-read tp-write tp-value tp-transaction tp-decode
                 tp-run-block tp-run-plan tp-plan tp-position tp-layer tp-head tp-layers m5d-index-clocks
                 m5d-slot-for-index m5d-clock-budget m5d-positive-blocks m5d-engine-rank m5d-final-ram)))
(local (defthm m5d-cursor-get-set
 (equal (tp-get k (tp-set h v s)) (if (equal k h) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))
(local (defthm m5d-transaction-operation-is-decoded
 (equal (car (tp-transaction dec ram rom tape)) (caar dec))
 :hints (("Goal" :in-theory (enable tp-transaction)))))
(local (defthm m5d-observed-slot-size
 (equal (tp-slot (car (m5d-inflight rom s)))
        (m5d-slot-for-index (car (tp-get :plan s)) (tp-get :index s)))
 :hints (("Goal" :in-theory (enable m5d-inflight tp-decode m5d-slot-for-index)))))
(local (defthm m5d-operation-slot-at-coordinate
 (equal (tp-slot (car (tp-transaction (tp-decode b (nfix index)) ram rom tape))) (m5d-slot-for-index b index))
 :hints (("Goal" :in-theory (enable tp-decode m5d-slot-for-index)))))
(defun m5d-reference-cursor (s) (list (tp-get :plan s) (tp-get :index s) (tp-get :age s)))
(defthm m5d-good-engine-has-legal-program-cursor
 (implies (m5d-engine-valid rom s) (m5d-program-cursor-p (m5d-reference-cursor s)))
 :hints (("Goal" :in-theory (enable m5d-engine-valid m5d-program-cursor-p))))
(local (defthm m5d-registered-slot-size
 (implies (and (m5d-engine-valid rom s) (< 0 (tp-get :age s)))
   (equal (tp-slot (car (tp-get :txn s))) (m5d-slot-for-index (car (tp-get :plan s)) (tp-get :index s))))
 :hints (("Goal" :use (m5d-observed-slot-size) :in-theory (e/d (m5d-engine-valid) (m5d-inflight m5d-observed-slot-size))))
 :rule-classes nil))
(defthm m5d-actual-engine-projected-one-clock
 (implies (m5d-engine-valid rom s)
  (equal (m5d-reference-cursor (mv-nth 0 (tp-engine rom s)))
         (m5d-next-program-cursor (m5d-reference-cursor s))))
 :hints (("Goal" :use (m5d-registered-slot-size (:instance m5d-operation-slot-at-coordinate (b (car (tp-get :plan s))) (index (tp-get :index s)) (ram (tp-get :ram s)) (tape (tp-get :tape s)))) :in-theory (e/d (tp-engine tp-reply m5d-engine-valid m5d-reference-cursor
                  m5d-next-program-cursor m5d-inflight)
                  (tp-transaction tp-decode tp-slot m5d-slot-for-index tp-read tp-write tp-frame tp-reads m5d-operation-slot-at-coordinate m5d-transaction-operation-is-decoded)) :do-not-induct t)))
(defthm m5d-exact-clock-left-of-the-actual-engine
 (implies (m5d-engine-valid rom s)
   (equal (m5d-clock-budget (m5d-reference-cursor (mv-nth 0 (tp-engine rom s))))
          (1- (m5d-clock-budget (m5d-reference-cursor s)))))
 :hints (("Goal" :use ((:instance m5d-exact-program-clock-decreases-by-one (p (tp-get :plan s))
                          (n (tp-get :index s)) (age (tp-get :age s)))
                       m5d-actual-engine-projected-one-clock m5d-good-engine-has-legal-program-cursor)
          :in-theory (union-theories '(m5d-reference-cursor) (theory 'minimal-theory)))) :rule-classes nil)
(defun m5d-first-commit-clock (fuel rom s)
 (if (zp fuel) 0
   (mv-let (next effects commit) (tp-engine rom s)
     (declare (ignore effects))
     (if commit 1
       (let ((later (m5d-first-commit-clock (1- fuel) rom next))) (if (zp later) 0 (1+ later)))))))
(local (defthm m5d-budget-on-finished-plan
 (implies (not (tp-get :plan s)) (equal (m5d-clock-budget (m5d-reference-cursor s)) 0))
 :hints (("Goal" :in-theory (enable m5d-reference-cursor m5d-clock-budget)))))
(local (in-theory (disable m5d-reference-cursor m5d-engine-valid)))
(defthm m5d-first-service-commit-is-at-the-exact-remaining-clock
 (implies (and (m5d-engine-valid rom s) (natp fuel) (<= (m5d-engine-rank s) fuel))
   (and (posp (m5d-first-commit-clock fuel rom s))
        (equal (m5d-first-commit-clock fuel rom s) (m5d-clock-budget (m5d-reference-cursor s)))))
 :hints (("Goal" :induct (m5d-first-commit-clock fuel rom s))
         ("Subgoal *1/4" :use (m5d-pipeline-numerical-step m5d-exact-clock-left-of-the-actual-engine))
         ("Subgoal *1/3" :use (m5d-pipeline-numerical-step m5d-exact-clock-left-of-the-actual-engine))
         ("Subgoal *1/2" :use (m5d-pipeline-numerical-step m5d-exact-clock-left-of-the-actual-engine))
         ("Subgoal *1/1" :use (m5d-pipeline-numerical-step m5d-exact-clock-left-of-the-actual-engine)))
 :rule-classes nil)
(local (defthm m5d-exact-start-valid
 (implies (and (consp plan) (m5d-positive-blocks plan)) (m5d-engine-valid rom (m5d-start-engine plan edge s)))
 :hints (("Goal" :expand ((m5d-positive-blocks plan)) :in-theory (enable m5d-engine-valid m5d-start-engine m5d-inflight tp-slot)))))
(local (defthm m5d-started-rank
 (equal (m5d-engine-rank (m5d-start-engine plan edge s)) (* 128 (m5d-instructions-left plan)))
 :hints (("Goal" :in-theory (enable m5d-engine-rank m5d-start-engine)))))
(local (defthm m5d-started-clock
 (equal (m5d-clock-budget (m5d-reference-cursor (m5d-start-engine plan edge s))) (tp-plan-clocks plan))
 :hints (("Goal" :in-theory (enable m5d-reference-cursor m5d-start-engine)))))
(defthm m5d-actual-service-cached-request-has-exact-finite-deadline
 (implies (and (natp pos) (natp count))
  (let* ((plan (tp-plan pos count)) (initial (m5d-start-engine plan edge s))
         (fuel (* 128 (m5d-instructions-left plan))))
    (equal (m5d-first-commit-clock fuel rom initial)
           (+ 284832 (* 2656040 count) (* 12160 pos count) (* 6080 count (1- count))))))
 :hints (("Goal" :use ((:instance m5d-first-service-commit-is-at-the-exact-remaining-clock
                    (s (m5d-start-engine (tp-plan pos count) edge s))
                    (fuel (* 128 (m5d-instructions-left (tp-plan pos count))))))
           :in-theory (disable m5d-engine-rank m5d-reference-cursor m5d-clock-budget m5d-engine-valid m5d-start-engine m5d-first-commit-clock)))
 :rule-classes nil)
