(in-package "ACL2")
(include-book "engine-numerical" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cache-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-plan tp-position tp-head tp-run-plan tp-run-block tp-count tp-read tp-write
                  tp-transaction tp-decode tp-value tp-cycle tp-dispatch tp-engine tp-reply tp-rx tp-packet
                  tp-kind tp-token tp-greedy tp-get tp-set m5d-inflight m5d-final-ram m5d-engine-valid
                  m5d-key m5d-lookup m5d-agree m5d-agree-necc m5d-full-ram m5d-resume-ram m5d-full-extension-by-positions)))
(local (defthm m5d-source-get-set
 (equal (tp-get k (tp-set h v s)) (if (equal k h) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))
(local (defthm m5d-source-get-nil (equal (tp-get k nil) nil) :hints (("Goal" :in-theory (enable tp-get)))))
; For an idle service, the unprocessed tail may include pushes and the previous
; generated token. During a run, the eventual RAM is linked to this input tape.
(defun m5d-idle-numerical-p (s rom)
 (let* ((tape (tp-get :tape s)) (start (nfix (tp-get :cached s))))
   (and (true-listp tape) (<= start (len tape))
        (m5d-agree *m5d-head-writes* (tp-get :ram s) (m5d-full-ram rom (take start tape))))))
(defun m5d-busy-numerical-p (s rom)
 (let ((tape (tp-get :tape s)))
   (and (true-listp tape) (m5d-engine-valid rom s)
        (m5d-agree nil (m5d-final-ram rom s) (m5d-full-ram rom tape)))))
(defun m5d-source-invariant (s rom)
 (if (tp-get :plan s) (m5d-busy-numerical-p s rom) (m5d-idle-numerical-p s rom)))
(local (defthm m5d-ram-agree-symmetric
 (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
 :hints (("Goal" :expand ((m5d-agree dirty b a)) :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))))))
(local (defthm m5d-source-empty-ram
 (m5d-agree *m5d-head-writes* nil (m5d-full-ram rom nil))
 :hints (("Goal" :use ((:instance m5d-old-head-preserves-nonhead-cells (pos -1) (ram nil) (tape nil))
                       (:instance m5d-ram-agree-symmetric (dirty *m5d-head-writes*) (b nil)
                           (a (tp-run-plan (tp-head -1) nil rom nil))))
          :in-theory (e/d (m5d-full-ram tp-plan) (m5d-ram-agree-symmetric))))))
(local (defthm m5d-source-init (m5d-source-invariant nil rom)))
(local (defthm m5d-source-independent-key
 (implies (not (member-eq k '(:plan :index :age :ram :tape :cached :txn)))
   (equal (m5d-source-invariant (tp-set k v s) rom) (m5d-source-invariant s rom)))
 :hints (("Goal" :in-theory (enable m5d-engine-valid m5d-inflight m5d-final-ram)))))
(local (defthm m5d-source-reset
 (m5d-source-invariant (tp-reset) rom)
 :hints (("Goal" :in-theory (enable tp-reset tp-get)))))
(local (defthm m5d-source-reply
 (equal (m5d-source-invariant (tp-reply kind tok s) rom) (m5d-source-invariant s rom))
 :hints (("Goal" :in-theory (e/d (tp-reply) (m5d-source-invariant))))))
(local (defthm m5d-prefix-stable-after-push
 (implies (and (true-listp tape) (natp n) (<= n (len tape)))
     (equal (take n (append tape extension)) (take n tape)))
 :hints (("Goal" :in-theory (enable take)))))
(local (defthm m5d-take-whole
 (implies (true-listp tape) (equal (take (len tape) tape) tape))
 :hints (("Goal" :induct (len tape) :in-theory (enable take)))))
(local (defthm m5d-source-push
 (implies (and (not (tp-get :plan s)) (m5d-source-invariant s rom))
          (m5d-source-invariant (tp-set :tape (append (tp-get :tape s) (list tok)) s) rom))))
(local (defthm m5d-enter-run-agrees
 (implies (and (true-listp tape) (natp start) (<= start (len tape))
               (m5d-agree *m5d-head-writes* ram (m5d-full-ram rom (take start tape))))
  (m5d-agree nil
    (tp-run-plan (tp-plan start (- (len tape) start)) ram rom tape)
    (m5d-full-ram rom tape)))
 :hints (("Goal" :use ((:instance m5d-cached-extension-agrees-at-every-cell (prefix (take start tape))
                  (suffix (nthcdr start tape)) (retained ram)))
           :in-theory (e/d (m5d-resume-ram) (m5d-cached-extension-agrees-at-every-cell m5d-ram-agree-symmetric))))))
(local (defthm m5d-source-start-final
 (equal (m5d-final-ram rom (m5d-start-engine plan owner s))
        (tp-run-plan plan (tp-get :ram s) rom (tp-get :tape s)))
 :hints (("Goal" :expand ((:free (ram tape) (tp-run-plan plan ram rom tape)))
          :in-theory (enable m5d-final-ram m5d-start-engine)))))
(local (defthm m5d-source-start-field
 (equal (tp-get k (m5d-start-engine plan owner s))
        (cond ((eq k :plan) plan) ((or (eq k :age) (eq k :index)) 0) ((eq k :owner) owner) (t (tp-get k s))))
 :hints (("Goal" :in-theory (enable m5d-start-engine)))))
(local (defthm m5d-source-start-valid
 (implies (and (consp plan) (m5d-positive-blocks plan)) (m5d-engine-valid rom (m5d-start-engine plan owner s)))
 :hints (("Goal" :expand ((m5d-positive-blocks plan))
          :in-theory (enable m5d-engine-valid m5d-start-engine m5d-inflight)))))
(local (defthm m5d-source-launch
 (implies (and (not (tp-get :plan s)) (m5d-source-invariant s rom))
  (let* ((start (nfix (tp-get :cached s))) (plan (tp-plan start (- (len (tp-get :tape s)) start))))
    (m5d-source-invariant (m5d-start-engine plan owner s) rom)))
 :hints (("Goal" :use ((:instance m5d-enter-run-agrees (tape (tp-get :tape s)) (ram (tp-get :ram s))
                              (start (nfix (tp-get :cached s)))))
          :in-theory (disable m5d-enter-run-agrees m5d-ram-agree-symmetric m5d-positive-blocks m5d-start-engine)))))
(local (defthm m5d-source-read-winner
 (implies (m5d-agree nil ram (m5d-full-ram rom tape))
          (equal (tp-read '(:winner) ram rom tape) (tp-greedy rom tape)))
 :hints (("Goal" :use ((:instance m5d-equal-read (dirty nil) (addr '(:winner)) (a ram)
                         (b (m5d-full-ram rom tape))))
          :in-theory (e/d (m5d-full-ram tp-greedy) (m5d-key m5d-ram-agree-symmetric))
          :do-not-induct t))))
(local (defthm m5d-final-ram-agree-monotone
 (implies (m5d-agree nil x y) (m5d-agree *m5d-head-writes* x y))
 :hints (("Goal" :use ((:instance m5d-agreement-monotone (dirty nil) (larger *m5d-head-writes*) (a x) (b y)))
          :in-theory (disable m5d-ram-agree-symmetric)))))
(local (defthm m5d-valid-implies-busy
 (implies (m5d-engine-valid rom s) (consp (tp-get :plan s)))
 :hints (("Goal" :in-theory (enable m5d-engine-valid))) :rule-classes :forward-chaining))
(defthm m5d-source-engine-step-commits-fresh-greedy
 (implies (and (tp-get :plan s) (m5d-source-invariant s rom))
  (let ((next (mv-nth 0 (tp-engine rom s))) (commit (mv-nth 2 (tp-engine rom s))))
    (and (m5d-source-invariant next rom)
         (implies commit (equal (cadr commit) (tp-greedy rom (car commit)))))))
 :hints (("Goal" :use (m5d-pipeline-numerical-step)
          :in-theory (disable m5d-engine-valid m5d-final-ram m5d-ram-agree-symmetric tp-engine)
          :do-not-induct t))
 :rule-classes nil)


(local (defthm m5d-start-lookup-for-dispatch
 (equal (tp-set :plan plan (tp-set :index 0 (tp-set :age 0 (tp-set :owner edge s))))
        (m5d-start-engine plan edge s))
 :hints (("Goal" :in-theory (enable m5d-start-engine)))))
(local (defthm m5d-source-dispatch
 (implies (m5d-source-invariant s rom)
  (let ((next (mv-nth 0 (tp-dispatch rom packet edge s)))
        (commit (mv-nth 2 (tp-dispatch rom packet edge s))))
   (and (m5d-source-invariant next rom)
        (implies commit (equal (cadr commit) (tp-greedy rom (car commit)))))))
 :hints (("Goal" :use (m5d-source-engine-step-commits-fresh-greedy (:instance m5d-source-launch (owner edge)))
          :in-theory (e/d (tp-dispatch)
              (m5d-source-launch m5d-source-invariant m5d-start-engine tp-get tp-set tp-reply tp-kind tp-token tp-engine))
          :do-not-induct t))
 :rule-classes nil))
(defthm m5d-reference-one-clock-preserves-numerical-invariant
 (implies (m5d-source-invariant s rom)
  (let ((next (mv-nth 0 (tp-cycle pins edge rom s))) (commit (mv-nth 2 (tp-cycle pins edge rom s))))
   (and (m5d-source-invariant next rom)
        (implies commit (equal (cadr commit) (tp-greedy rom (car commit)))))))
 :hints (("Goal"
    :use (m5d-source-reset (:instance m5d-source-dispatch
      (s (tp-set :partial (mv-nth 1 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s)))
                 (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))
      (packet (mv-nth 0 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s))))))
    :in-theory (e/d (tp-cycle) (m5d-source-reset m5d-source-invariant tp-reset (:e tp-reset) tp-packet tp-rx tp-dispatch tp-tx-advance))
    :do-not-induct t))
 :rule-classes nil)
; This observation traverses the real reference pin/packet/engine cycles.
; It checks every commit, including histories that cancel in-flight work,
; push further tokens, or cleanly complete several requests.
(defun m5d-reference-history-commits-fresh-p (history edge rom s)
 (if (endp history) t
   (mv-let (next effects commit) (tp-cycle (car history) edge rom s)
     (declare (ignore effects))
     (and (or (not commit) (equal (cadr commit) (tp-greedy rom (car commit))))
          (m5d-reference-history-commits-fresh-p (cdr history) (1+ edge) rom next)))))
(local (defthm m5d-source-history-from-invariant
 (implies (m5d-source-invariant s rom) (m5d-reference-history-commits-fresh-p history edge rom s))
 :hints (("Goal" :induct (m5d-reference-history-commits-fresh-p history edge rom s)
           :in-theory (disable m5d-source-invariant tp-cycle))
         ("Subgoal *1/3" :use ((:instance m5d-reference-one-clock-preserves-numerical-invariant (pins (car history)))))
         ("Subgoal *1/2" :use ((:instance m5d-reference-one-clock-preserves-numerical-invariant (pins (car history))))))))
(defthm m5d-all-service-commits-from-reset-are-fresh-greedy
 (m5d-reference-history-commits-fresh-p history 1 rom (tp-reset))
 :hints (("Goal" :use (m5d-source-reset (:instance m5d-source-history-from-invariant (s (tp-reset)) (edge 1)))
          :in-theory (theory 'minimal-theory)))
 :rule-classes nil)

