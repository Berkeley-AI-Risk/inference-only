(in-package "ACL2")
(include-book "reference-fresh-cache-path" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (in-theory (disable tp-cycle tp-dispatch tp-engine tp-reply tp-read tp-write
                   tp-packet tp-kind tp-token tp-get tp-set tp-plan tp-reset
                   tp-run-plan tp-run-block tp-transaction tp-slot m5d-positive-blocks
                   m5d-cache-tail-check m5d-agree m5d-full-ram m5d-prefix-ram
                   m5d-cache-shadow-step m5d-cache-shadow-p m5d-inflight
                   m5d-engine-valid m5d-source-invariant m5d-idle-numerical-p
                   m5d-busy-numerical-p m5d-canonical-prefix-p
                   m5d-plan-split (tau-system))))

(local
 (defthm m5d-fresh-history-observes-the-written-field
  (equal (tp-get k (tp-set h v s)) (if (equal k h) v (tp-get k s)))
  :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))

(local
 (defthmd m5d-fresh-history-reply-retains-state
  (implies (not (member-eq k '(:tx :partial)))
    (equal (tp-get k (tp-reply op val s)) (tp-get k s)))
  :hints (("Goal" :in-theory (enable tp-reply)))))

(local
 (defthmd m5d-fresh-history-original-launch-is-start-engine
  (equal (tp-set :plan plan (tp-set :index 0 (tp-set :age 0 (tp-set :owner edge s))))
         (m5d-start-engine plan edge s))
  :hints (("Goal" :in-theory (enable m5d-start-engine)))))

(local
 (defthmd m5d-fresh-history-canonical-prefix-survives-unrelated-fields
  (implies (not (member-eq k '(:plan :tape :index)))
    (equal (m5d-canonical-prefix-p rom (tp-set k v s) shadow)
           (m5d-canonical-prefix-p rom s shadow)))
  :hints (("Goal" :in-theory (enable m5d-canonical-prefix-p m5d-canonical-active-block)))))

(local
 (defthmd m5d-fresh-history-shadow-step-survives-unrelated-fields
  (implies (not (member-eq k '(:plan :tape :index :age)))
    (equal (m5d-cache-shadow-step rom (tp-set k v s) shadow dirty)
           (m5d-cache-shadow-step rom s shadow dirty)))
  :hints (("Goal" :in-theory (enable m5d-cache-shadow-step)
                   :do-not-induct t))))

(local
 (defthmd m5d-fresh-history-cache-shadow-survives-unrelated-fields
  (implies (not (member-eq k '(:plan :index :ram)))
    (equal (m5d-cache-shadow-p (tp-set k v s) shadow dirty)
           (m5d-cache-shadow-p s shadow dirty)))
  :hints (("Goal" :in-theory (enable m5d-cache-shadow-p)))))

(local
 (defthmd m5d-fresh-history-source-state-survives-unrelated-fields
  (implies (member-eq k '(:partial :rx))
    (equal (m5d-reference-cache-history-state-p rom (tp-set k v s) shadow dirty)
           (m5d-reference-cache-history-state-p rom s shadow dirty)))
  :hints (("Goal" :in-theory (enable m5d-reference-cache-history-state-p
                     m5d-source-invariant m5d-busy-numerical-p m5d-idle-numerical-p
                     m5d-fresh-history-cache-shadow-survives-unrelated-fields
                     m5d-engine-valid m5d-inflight m5d-final-ram) :do-not-induct t))))

(defund m5d-fresh-canonical-history-state-p (rom s shadow dirty)
  (and (m5d-reference-cache-history-state-p rom s shadow dirty)
       (implies (tp-get :plan s) (m5d-canonical-prefix-p rom s shadow))))

(local
 (defthmd m5d-fresh-history-dispatch-keeps-the-canonical-shadow
  (let* ((next (mv-nth 0 (tp-dispatch rom packet edge s)))
         (ghost (m5d-reference-cache-ghost-next rom s next shadow dirty)))
    (implies (and (m5d-fresh-canonical-history-state-p rom s shadow dirty)
                  (not (tp-get :tx s)) (tp-get :plan next))
      (m5d-canonical-prefix-p rom next (car ghost))))
  :hints (("Goal"
    :use (m5d-canonical-shadow-preserves-exact-prefix-on-a-live-clock
          (:instance m5d-cached-acceptance-begins-at-the-fresh-canonical-block (owner edge)))
    :in-theory (e/d (tp-dispatch m5d-fresh-canonical-history-state-p
                     m5d-reference-cache-history-state-p m5d-reference-cache-ghost-next
                     m5d-fresh-history-original-launch-is-start-engine
                     m5d-fresh-history-reply-retains-state
                     m5d-source-invariant m5d-busy-numerical-p m5d-idle-numerical-p)
                    (m5d-start-engine m5d-canonical-prefix-p m5d-engine-valid))
    :do-not-induct t))))

(defthmd m5d-literal-pin-clock-retains-the-fresh-canonical-reference-prefix
  (let* ((next (mv-nth 0 (tp-cycle pins edge rom s)))
         (ghost (m5d-reference-cache-ghost-next rom s next shadow dirty)))
    (implies (m5d-fresh-canonical-history-state-p rom s shadow dirty)
      (m5d-fresh-canonical-history-state-p rom next (car ghost) (cadr ghost))))
  :hints (("Goal"
    :use (m5d-original-pin-clock-keeps-the-fresh-reference-cache-shadow
          (:instance m5d-fresh-history-dispatch-keeps-the-canonical-shadow
              (s (tp-set :partial (mv-nth 1 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s)))
                         (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))
              (packet (mv-nth 0 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s))))))
    :in-theory (e/d (tp-cycle m5d-fresh-canonical-history-state-p
                     m5d-reference-cache-ghost-next
                     m5d-fresh-history-canonical-prefix-survives-unrelated-fields
                     m5d-fresh-history-shadow-step-survives-unrelated-fields
                     m5d-fresh-history-source-state-survives-unrelated-fields)
                    (m5d-reference-cache-history-state-p m5d-canonical-prefix-p
                      m5d-cache-shadow-step m5d-source-invariant tp-tx-advance tp-rx))
    :do-not-induct t)))

(defthmd m5d-every-original-finite-pin-history-has-the-canonical-prefix
  (implies (m5d-fresh-canonical-history-state-p rom reference shadow dirty)
    (let ((view (m5d-reference-cache-shadows-through history edge rom reference shadow dirty)))
      (m5d-fresh-canonical-history-state-p rom (car view) (cadr view) (caddr view))))
  :hints (("Goal" :induct (m5d-reference-cache-shadows-through history edge rom reference shadow dirty))
          ("Subgoal *1/2" :use ((:instance m5d-literal-pin-clock-retains-the-fresh-canonical-reference-prefix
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

(local
 (defthmd m5d-original-reset-has-the-fresh-canonical-invariant
   (m5d-fresh-canonical-history-state-p rom (tp-reset) nil nil)
   :hints (("Goal"
     :use (m5d-empty-original-service-has-a-correct-fresh-reference-shadow)
     :in-theory (e/d (m5d-fresh-canonical-history-state-p tp-reset tp-get)
                     (m5d-reference-cache-history-state-p m5d-canonical-prefix-p))
     :do-not-induct t))))

(defthmd m5d-literal-active-transaction-from-reset-is-the-exact-canonical-model-prefix
  (let* ((view (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))
         (s (car view)) (tape (tp-get :tape s)) (index (tp-get :index s))
         (full (tp-plan 0 (len tape))) (block (m5d-canonical-active-block s)))
    (implies (tp-get :plan s)
      (let ((decoded (tp-decode (nth block full) index)))
         (equal (m5d-inflight rom s)
                (tp-transaction decoded (m5d-fresh-block-prefix-ram rom tape full block index)
                                rom tape)))))
  :hints (("Goal"
     :use (m5d-original-reset-has-the-fresh-canonical-invariant
           m5d-cached-reference-from-reset-uses-the-fresh-transaction-after-every-pin-prefix
           (:instance m5d-every-original-finite-pin-history-has-the-canonical-prefix
                      (reference (tp-reset)) (shadow nil) (dirty nil))
           (:instance m5d-canonical-prefix-head-is-the-current-literal-block
                   (s (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
                   (shadow (cadr (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))))
     :in-theory (enable m5d-fresh-canonical-history-state-p m5d-canonical-prefix-p)
     :do-not-induct t)))
