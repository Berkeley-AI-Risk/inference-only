(in-package "SV")
(include-book "source-sampled-clear-observed-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-reusable-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-two-binary-contacts-determine-the-pin-list
  (implies (and (true-listp pin) (equal (len pin) 2))
    (equal (list (car pin) (cadr pin)) pin))
  :hints (("Goal" :cases ((consp pin)) :in-theory (enable true-listp len))
          ("Subgoal 1" :cases ((consp (cdr pin)) (consp (cddr pin)))))
  :rule-classes nil))

(local (defthmd s03-a-one-clock-binary-history-with-asserted-reset-has-the-exact-reset-pin
  (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
    (equal (list 0 (cadr pin)) pin))
  :hints (("Goal" :use s03-two-binary-contacts-determine-the-pin-list
           :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(defthmd stories260k-fit03-a-binary-asserted-reset-matches-and-restores-the-reusable-parked-state
  (b* (((mv source & owner) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv sampled & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
      (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost rom reference)
           (s03-reusable-sampled-parked-state-p source owner sampled nil rom))))
  :hints (("Goal"
           :use (s03-a-one-clock-binary-history-with-asserted-reset-has-the-exact-reset-pin
                 (:instance stories260k-fit03-the-actual-reset-pin-matches-and-establishes-the-restartable-sampled-service
                            (rx (cadr pin)))
                 (:instance s03-the-restart-state-from-reset-has-the-reusable-parked-invariants
                            (source (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
                            (ghost (mv-nth 2 (s03-observe-sampled-source-edge prior pin edge ghost)))
                            (reference (mv-nth 0 (acl2::ts-cycle pin edge rom reference))) (cursor nil)))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (clock '(s03-observe-sampled-source-edge prior pin edge ghost))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pin)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (frame '(list prior edge ghost reference nil nil nil cursor))
       (matches `(s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost ,rom reference))
       (reusable `(s03-reusable-sampled-reply-p (mv-nth 0 ,clock) (mv-nth 2 ,clock) ,reference-next ,after ,rom)))
    `(progn
       (defthmd stories260k-fit03-any-matched-released-clear-with-a-parked-successor-starts-a-reusable-reply
         (implies (and (equal (car pin) 1) (not (acl2::tp-get :tx reference))
                       (acl2::s03-sampled-reference-receives-clear-p reference)
                       ,matches (s03-matched-pre-head-interruption-successor-p ,frame pin))
           ,reusable)
         :hints (("Goal"
                  :use (stories260k-fit03-a-matching-released-clear-record-establishes-that-the-actual-clear-pin-was-high
                        stories260k-fit03-a-matching-physical-clear-reestablishes-the-reusable-reply-from-the-actual-clock)
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-a-related-active-clear-matches-and-starts-a-reusable-reply
         (implies (and (equal (car pin) 1) (acl2::tp-pins-p (list pin))
                       (s03-related-active-clear-entry-p prior reference cursor)
                       (acl2::s03-sampled-reference-receives-clear-p reference))
           (and ,matches ,reusable))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-binary-reset-or-related-clear-matches-and-enters-the-parked-boundary
                                   (frame ,frame))
                        stories260k-fit03-any-matched-released-clear-with-a-parked-successor-starts-a-reusable-reply)
                  :in-theory (union-theories '(s03-related-active-clear-entry-p car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
