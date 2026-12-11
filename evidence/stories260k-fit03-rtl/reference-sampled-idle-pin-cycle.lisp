(in-package "SV")
(include-book "reference-sampled-command-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-updated-packet-state-retains-all-unrelated-service-fields
  (equal (acl2::tp-get key (acl2::tp-set field value sampled))
         (if (equal key field) value (acl2::tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-the-idle-released-reference-pin-clock-exposes-the-packet-reply-and-command-effects
  (b* ((rx (acl2::tp-get :rx sampled))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) (acl2::tp-get :partial sampled)
                                        (acl2::tp-get :wait sampled)))
       (tape (acl2::tp-get :tape sampled))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       ((mv next effects commit) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled)) (true-listp tape)
                  (implies (and packet (not (eq packet :timeout)))
                    (unsigned-byte-p 8 (cadr packet))))
      (and (equal (acl2::tp-get :tx next) (s03-reference-command-reply actions))
           (equal effects (s03-reference-idle-command-events packet edge sampled actions))
           (equal commit nil))))
  :hints (("Goal"
           :use ((:instance s03-the-idle-reference-dispatch-reply-and-effects-are-the-packet-control-actions
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                            (sampled (acl2::ts-update
                                      (list :partial
                                            (mv-nth 1 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                       (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))
                                            :wait
                                            (mv-nth 2 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                       (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                                      (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx sampled)) sampled)))))
           :in-theory (union-theories '(acl2::ts-cycle acl2::ts-update s03-the-updated-packet-state-retains-all-unrelated-service-fields
                                        s03-reference-idle-command-events mv-nth car-cons cdr-cons
                                        (:e endp) (:e equal) (:e eql) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
