(in-package "ACL2")
(include-book "service" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund m5ds-exclusive-reference-owner-p (s)
  (and (true-listp (tp-get :plan s))
       (not (and (tp-get :plan s) (tp-get :tx s)))))

(local
 (defthmd m5ds-owner-get-of-set
   (equal (tp-get key (tp-set updated value s))
          (if (equal key updated) value (tp-get key s)))
   :hints (("Goal" :induct (put-assoc-equal updated value s)
                  :in-theory (enable tp-get tp-set)))))

(local
 (defthmd m5ds-engine-plan-is-proper-and-its-reply-releases-the-owner
   (implies (and (true-listp (tp-get :plan s)) (not (tp-get :tx s)))
     (m5ds-exclusive-reference-owner-p (mv-nth 0 (tp-engine rom s))))
   :hints (("Goal" :in-theory (e/d (m5ds-exclusive-reference-owner-p tp-engine tp-reply
                                    m5ds-owner-get-of-set)
                                   (tp-get tp-set tp-plan tp-decode tp-transaction tp-write tp-read))
                   :do-not-induct t))))

(local
 (defthmd m5ds-new-plan-is-a-proper-list
   (true-listp (tp-plan pos remaining))
   :hints (("Goal" :induct (tp-plan pos remaining)
                  :in-theory (enable tp-plan tp-head tp-position tp-layer)))))

(local
 (defthmd m5ds-dispatch-preserves-the-exclusive-owner
   (implies (and (true-listp (tp-get :plan s)) (not (tp-get :tx s)))
     (m5ds-exclusive-reference-owner-p (mv-nth 0 (tp-dispatch rom frame edge s))))
   :hints (("Goal"
     :use (m5ds-engine-plan-is-proper-and-its-reply-releases-the-owner)
     :in-theory (e/d (m5ds-exclusive-reference-owner-p tp-dispatch tp-reply
                       m5ds-owner-get-of-set m5ds-new-plan-is-a-proper-list)
                     (tp-get tp-set tp-kind tp-token tp-plan tp-engine))
     :do-not-induct t))))

(defthmd m5ds-reset-establishes-exclusive-reference-service-ownership
  (m5ds-exclusive-reference-owner-p (tp-reset))
  :hints (("Goal" :in-theory (enable m5ds-exclusive-reference-owner-p tp-reset tp-get))))

(defthmd m5ds-each-original-service-clock-preserves-exclusive-ownership
  (implies (m5ds-exclusive-reference-owner-p s)
    (m5ds-exclusive-reference-owner-p (mv-nth 0 (tp-cycle pins edge rom s))))
  :hints (("Goal"
    :use ((:instance m5ds-dispatch-preserves-the-exclusive-owner
              (frame (mv-nth 0 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s))))
              (s (tp-set :partial
                    (mv-nth 1 (tp-packet (nth 6 (tp-get :rx s)) (tp-get :partial s)))
                    (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))
    :in-theory (e/d (m5ds-exclusive-reference-owner-p tp-cycle m5ds-owner-get-of-set
                      m5ds-reset-establishes-exclusive-reference-service-ownership)
                    (tp-get tp-set tp-packet tp-dispatch tp-tx-advance tp-rx tp-reset))
    :do-not-induct t)))

(defthmd m5ds-reference-transmission-excludes-a-live-plan
  (implies (and (m5ds-exclusive-reference-owner-p s) (tp-get :tx s))
    (not (tp-get :plan s)))
  :hints (("Goal" :in-theory (union-theories '(m5ds-exclusive-reference-owner-p)
                                             (theory 'minimal-theory)))))

(defthmd m5ds-reference-transmit-clock-cannot-commit
  (implies (tp-get :tx s)
    (not (mv-nth 2 (tp-cycle pins edge rom s))))
  :hints (("Goal" :in-theory (e/d (tp-cycle m5ds-owner-get-of-set)
                                  (tp-get tp-set tp-reset tp-dispatch tp-rx tp-tx-advance))
                   :do-not-induct t)))

(defthmd m5ds-reference-clock-without-a-plan-cannot-commit
  (implies (not (tp-get :plan s))
     (not (mv-nth 2 (tp-cycle pins edge rom s))))
  :hints (("Goal"
    :in-theory (e/d (tp-cycle tp-dispatch m5ds-owner-get-of-set)
                    (tp-get tp-set tp-reset tp-packet tp-engine tp-rx tp-tx-advance
                     tp-kind tp-token tp-plan tp-reply))
    :do-not-induct t)))
