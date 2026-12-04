(in-package "ACL2")
(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-run-plan tp-run-block tp-read tp-write tp-decode
             tp-count tp-transaction s14-reference-span s14-reference-span-is-the-m1-block-suffix
             m5d-computational-prefix-at-site m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-head tp-position tp-plan
             m5d-source-invariant tp-cycle tp-get tp-set tp-engine tp-rx tp-packet tp-kind tp-token tp-greedy
             m5ds-next m5ds-phase m5ds-commit m5ds-frame m5ds-serial-prepared tp-reset (tau-system))))
(defun m5dp-token-list-p (xs)
 (if (endp xs) (equal xs nil) (and (unsigned-byte-p 9 (car xs)) (m5dp-token-list-p (cdr xs)))))
(local (defthmd m5dp-token-list-appends-valid-tokens
 (implies (and (m5dp-token-list-p xs) (unsigned-byte-p 9 tok))
           (m5dp-token-list-p (append xs (list tok))))
 :hints (("Goal" :induct (m5dp-token-list-p xs) :in-theory (enable m5dp-token-list-p append)))))
(defthmd m5dp-the-fresh-model-always-returns-an-actual-vocabulary-token
 (unsigned-byte-p 9 (tp-greedy (stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance s14-token-prefix-is-the-real-plan-before-its-final-head (pos 0) (n (len tape)))
         (:instance s14-real-trained-head-publishes-the-first-index-attaining-the-maximum-over-all-512-logits
             (pos (1- (len tape))) (ram (tp-run-plan (s14-token-prefix-plan (len tape) 0) nil (stories260k-fixed-rom) tape)) (q 0)))
   :in-theory (e/d (tp-greedy m5d-run-plan-append) (s14-token-prefix-plan unsigned-byte-p s14-trained-logit-state signed-byte-p)) :do-not-induct t)))
(local (defthm m5dp-service-key-after-set
 (equal (tp-get k (tp-set h v s)) (if (equal k h) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get tp-set)))))
(local (defthmd m5dp-the-running-tape-commit-is-the-original-pin-cycle-commit
 (implies (equal (m5ds-phase pins s) :run)
    (equal (m5ds-commit rom (m5ds-serial-prepared (cadr pins) s)) (mv-nth 2 (tp-cycle pins edge rom s))))
 :hints (("Goal" :in-theory (e/d (m5ds-commit m5ds-phase m5ds-frame m5ds-serial-prepared tp-cycle tp-dispatch)
    (tp-packet tp-engine tp-tx-advance tp-rx tp-kind tp-token tp-get tp-set tp-reply tp-plan)) :do-not-induct t))))
(local (defthmd m5dp-an-accepted-model-append-has-a-vocabulary-token
 (implies (equal (m5ds-phase pins s) :append) (unsigned-byte-p 9 (tp-token (m5ds-frame s))))
 :hints (("Goal" :in-theory (e/d (m5ds-phase tp-token unsigned-byte-p) (tp-get m5ds-frame tp-kind)) :do-not-induct t))))
(defthmd m5dp-every-true-model-step-preserves-the-vocabulary-token-list
 (let* ((rom (stories260k-fixed-rom)) (next (mv-nth 0 (tp-cycle pins edge rom s))))
   (implies (and (m5d-source-invariant s rom) (m5dp-token-list-p (tp-get :tape s)))
      (and (m5d-source-invariant next rom) (m5dp-token-list-p (tp-get :tape next)))))
 :hints (("Goal" :use ((:instance m5d-reference-one-clock-preserves-numerical-invariant (rom (stories260k-fixed-rom)))
           (:instance m5ds-reference-append-and-running-commit-are-the-only-new-tape-words (rom (stories260k-fixed-rom)))
           (:instance m5dp-the-running-tape-commit-is-the-original-pin-cycle-commit (rom (stories260k-fixed-rom)))
           m5dp-an-accepted-model-append-has-a-vocabulary-token
           (:instance m5dp-the-fresh-model-always-returns-an-actual-vocabulary-token
               (tape (car (mv-nth 2 (tp-cycle pins edge (stories260k-fixed-rom) s))))))
   :in-theory (union-theories '(m5ds-next m5dp-token-list-appends-valid-tokens (:e m5dp-token-list-p) (:e mv-nth) (:e member-equal))
                               (theory 'minimal-theory)) :do-not-induct t)))
(local
 (defthmd m5dp-reset-agreement-symmetry
   (implies (m5d-agree dirty a b) (m5d-agree dirty b a))
   :hints (("Goal" :expand ((m5d-agree dirty b a))
                    :use ((:instance m5d-agree-necc (key (m5d-agree-witness dirty b a))))))))

(local
 (defthmd m5dp-reset-empty-fresh-plan
   (equal (m5d-full-ram rom nil) (tp-run-plan (tp-head -1) nil rom nil))
   :hints (("Goal" :expand ((tp-plan 0 0))
               :in-theory (e/d (m5d-full-ram tp-plan)
                                ((:e tp-plan) tp-head (:e tp-head) tp-run-plan))))))

(local
 (defthmd m5dp-source-invariant-at-reset
   (m5d-source-invariant (tp-reset) rom)
   :hints (("Goal" :use (m5dp-reset-empty-fresh-plan
                         (:instance m5d-old-head-preserves-nonhead-cells
                              (pos -1) (ram nil) (tape nil))
                         (:instance m5dp-reset-agreement-symmetry
                              (dirty *m5d-head-writes*) (a (tp-run-plan (tp-head -1) nil rom nil))
                              (b nil)))
      :in-theory (e/d (m5d-reference-cache-history-state-p m5d-source-invariant
                      m5d-idle-numerical-p tp-reset tp-get)
                     (tp-head (:e tp-head) tp-run-plan m5d-agree m5d-full-ram))
      :do-not-induct t))))

(local (defthmd m5dp-source-history-keeps-the-complete-tape-in-the-vocabulary
 (let* ((rom (stories260k-fixed-rom)) (view (m5d-reference-cache-shadows-through history edge rom reference shadow dirty)))
  (implies (and (m5d-source-invariant reference rom) (m5dp-token-list-p (tp-get :tape reference)))
     (m5dp-token-list-p (tp-get :tape (car view)))))
 :hints (("Goal" :induct (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom) reference shadow dirty)
    :in-theory (e/d (m5d-reference-cache-shadows-through) (m5d-reference-cache-ghost-next)))
        ("Subgoal *1/2" :use ((:instance m5dp-every-true-model-step-preserves-the-vocabulary-token-list (pins (car history)) (s reference)))))))
(defthmd m5dp-original-tape-from-reset-contains-only-9-bit-vocabulary-tokens
 (let* ((rom (stories260k-fixed-rom)) (view (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
     (m5dp-token-list-p (tp-get :tape (car view))))
 :hints (("Goal" :use ((:instance m5dp-source-invariant-at-reset (rom (stories260k-fixed-rom)))
                 (:instance m5dp-source-history-keeps-the-complete-tape-in-the-vocabulary (reference (tp-reset)) (shadow nil) (dirty nil)))
    :in-theory (e/d (tp-reset tp-get) (m5d-reference-cache-shadows-through m5d-source-invariant)) :do-not-induct t)))

