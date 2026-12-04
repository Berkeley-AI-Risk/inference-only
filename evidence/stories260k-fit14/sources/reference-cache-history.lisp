(in-package "ACL2")
(include-book "reference-cache-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (in-theory (disable tp-cycle tp-dispatch tp-engine tp-reply tp-read tp-write
                   tp-packet tp-kind tp-token tp-get tp-set tp-plan tp-reset
                   m5d-engine-valid m5d-inflight m5d-cache-shadow-p m5d-cache-shadow-step
                   m5d-idle-numerical-p m5d-busy-numerical-p m5d-source-invariant (tau-system))))

(defund m5d-reference-cache-ghost-next (rom prior next shadow dirty)
  (cond ((not (tp-get :plan next)) nil)
        ((not (tp-get :plan prior))
          (list (m5d-prefix-ram rom (take (nfix (tp-get :cached prior)) (tp-get :tape prior)))
                *m5d-head-writes*))
        ((tp-get :tx prior) (list shadow dirty))
        (t (m5d-cache-shadow-step rom prior shadow dirty))))

(defund m5d-reference-cache-history-state-p (rom reference shadow dirty)
  (and (m5d-source-invariant reference rom)
       (or (not (tp-get :plan reference))
           (m5d-cache-shadow-p reference shadow dirty))))

(local
 (defthm m5d-refcache-observed-key-after-write
  (equal (tp-get h (tp-set k v s)) (if (equal h k) v (tp-get h s)))
  :hints (("Goal" :induct (put-assoc-equal k v s) :in-theory (enable tp-get tp-set)))))

(local
 (defthmd m5d-refcache-reply-frames-nonserial-fields
  (implies (not (member-eq k '(:tx :partial)))
    (equal (tp-get k (tp-reply op val s)) (tp-get k s)))
  :hints (("Goal" :in-theory (enable tp-reply)))))

(local
 (defthmd m5d-refcache-m1-start-actually-sets-the-literal-plan-index-and-owner
  (equal (tp-set :plan plan (tp-set :index 0
                (tp-set :age 0 (tp-set :owner edge s))))
         (m5d-start-engine plan edge s))
  :hints (("Goal" :in-theory (enable m5d-start-engine)))))

(local
 (defthmd m5d-refcache-source-invariant-survives-unrelated-fields
  (implies (not (member-eq k '(:tx :plan :index :age :txn :ram :tape :cached)))
    (equal (m5d-source-invariant (tp-set k v s) rom) (m5d-source-invariant s rom)))
  :hints (("Goal" :in-theory (enable m5d-source-invariant m5d-idle-numerical-p
                     m5d-busy-numerical-p m5d-engine-valid m5d-inflight m5d-final-ram)))))

(local
 (defthmd m5d-refcache-source-pause-has-the-same-shadow-relation
  (implies (not (member-eq k '(:plan :index :ram)))
    (equal (m5d-cache-shadow-p (tp-set k v s) shadow dirty)
           (m5d-cache-shadow-p s shadow dirty)))
  :hints (("Goal" :in-theory (enable m5d-cache-shadow-p)))))

(local
 (defthmd m5d-refcache-ghost-model-writeback-frames-unrelated-fields
  (implies (not (member-eq k '(:plan :index :age :tape)))
    (equal (m5d-cache-shadow-step rom (tp-set k v s) shadow dirty)
           (m5d-cache-shadow-step rom s shadow dirty)))
  :hints (("Goal" :in-theory (enable m5d-cache-shadow-step)))))

(local
 (defthmd m5d-refcache-dispatch-keeps-the-original-running-or-fresh-shadow
  (let* ((next (mv-nth 0 (tp-dispatch rom packet edge s)))
         (ghost (m5d-reference-cache-ghost-next rom s next shadow dirty)))
    (implies (and (m5d-reference-cache-history-state-p rom s shadow dirty)
                  (not (tp-get :tx s)) (tp-get :plan next))
      (m5d-cache-shadow-p next (car ghost) (cadr ghost))))
  :hints (("Goal"
    :use (m5d-original-engine-and-fresh-cache-shadow-remain-aligned-at-every-active-clock
          (:instance m5d-an-original-step-starts-with-a-fresh-reference-shadow (owner edge)))
    :in-theory (e/d (tp-dispatch m5d-reference-cache-history-state-p m5d-reference-cache-ghost-next
                     m5d-source-invariant m5d-busy-numerical-p m5d-refcache-reply-frames-nonserial-fields
                     m5d-refcache-m1-start-actually-sets-the-literal-plan-index-and-owner)
                    (m5d-engine-valid m5d-start-engine m5d-cache-shadow-p m5d-cache-shadow-step))
    :do-not-induct t))))

(defthmd m5d-original-pin-clock-keeps-the-fresh-reference-cache-shadow
  (let* ((next (mv-nth 0 (tp-cycle pins edge rom s)))
         (ghost (m5d-reference-cache-ghost-next rom s next shadow dirty)))
    (implies (m5d-reference-cache-history-state-p rom s shadow dirty)
      (m5d-reference-cache-history-state-p rom next (car ghost) (cadr ghost))))
  :hints (("Goal"
    :use (m5d-reference-one-clock-preserves-numerical-invariant
          (:instance m5d-refcache-dispatch-keeps-the-original-running-or-fresh-shadow
            (s (tp-set :partial (mv-nth 1 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s)))
                       (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))
            (packet (mv-nth 0 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s))))))
    :in-theory (e/d (tp-cycle m5d-reference-cache-history-state-p m5d-reference-cache-ghost-next
               m5d-refcache-source-invariant-survives-unrelated-fields
               m5d-refcache-source-pause-has-the-same-shadow-relation
               m5d-refcache-ghost-model-writeback-frames-unrelated-fields)
              (m5d-cache-shadow-p m5d-cache-shadow-step m5d-source-invariant tp-tx-advance tp-rx))
    :do-not-induct t)))

(defun m5d-reference-cache-shadows-through (history edge rom reference shadow dirty)
  (if (endp history) (list reference shadow dirty)
    (mv-let (next effects commit) (tp-cycle (car history) edge rom reference)
      (declare (ignore effects commit))
      (let ((ghost (m5d-reference-cache-ghost-next rom reference next shadow dirty)))
        (m5d-reference-cache-shadows-through (cdr history) (1+ (nfix edge)) rom
                                             next (car ghost) (cadr ghost))))))

(defthmd m5d-every-finite-original-pin-prefix-has-the-aligned-fresh-cache-shadow
  (implies (m5d-reference-cache-history-state-p rom reference shadow dirty)
    (let ((view (m5d-reference-cache-shadows-through history edge rom reference shadow dirty)))
      (m5d-reference-cache-history-state-p rom (car view) (cadr view) (caddr view))))
  :hints (("Goal" :induct (m5d-reference-cache-shadows-through history edge rom reference shadow dirty))
          ("Subgoal *1/2" :use ((:instance m5d-original-pin-clock-keeps-the-fresh-reference-cache-shadow
                                             (pins (car history)) (s reference))))))

(local
 (defthmd m5d-refcache-initial-agreement-symmetry
   (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
   :hints (("Goal" :expand ((m5d-agree dirty b a))
                    :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))))))

(local
 (defthmd m5d-fresh-reference-empty-head-is-the-original-final-plan
   (equal (m5d-full-ram rom nil) (tp-run-plan (tp-head -1) nil rom nil))
   :hints (("Goal" :expand ((tp-plan 0 0))
               :in-theory (e/d (m5d-full-ram tp-plan)
                                ((:e tp-plan) tp-head (:e tp-head) tp-run-plan))))))

(local
 (defthmd m5d-empty-original-service-has-a-correct-fresh-reference-shadow
   (m5d-reference-cache-history-state-p rom (tp-reset) nil nil)
   :hints (("Goal" :use (m5d-fresh-reference-empty-head-is-the-original-final-plan
                         (:instance m5d-old-head-preserves-nonhead-cells
                              (pos -1) (ram nil) (tape nil))
                         (:instance m5d-refcache-initial-agreement-symmetry
                              (dirty *m5d-head-writes*) (a (tp-run-plan (tp-head -1) nil rom nil))
                              (b nil)))
      :in-theory (e/d (m5d-reference-cache-history-state-p m5d-source-invariant
                      m5d-idle-numerical-p tp-reset tp-get)
                     (tp-head (:e tp-head) tp-run-plan m5d-agree m5d-full-ram))
      :do-not-induct t))))

(defthmd m5d-cached-reference-from-reset-uses-the-fresh-transaction-after-every-pin-prefix
  (let* ((r (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))
         (s (car r)) (shadow (cadr r)))
    (implies (tp-get :plan s)
      (equal (m5d-inflight rom s)
             (tp-transaction (tp-decode (car (tp-get :plan s)) (tp-get :index s))
                             shadow rom (tp-get :tape s)))))
  :hints (("Goal"
    :use (m5d-empty-original-service-has-a-correct-fresh-reference-shadow
          (:instance m5d-every-finite-original-pin-prefix-has-the-aligned-fresh-cache-shadow
              (reference (tp-reset)) (shadow nil) (dirty nil))
          (:instance m5d-original-active-inflight-transaction-is-the-fresh-prefix-transaction
              (s (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
              (shadow (cadr (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
              (dirty (caddr (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))
    :in-theory (union-theories '(m5d-reference-cache-history-state-p m5d-source-invariant
                 m5d-busy-numerical-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
