(in-package "SV")
(include-book "reference-sampled-idle-pin-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local (defthmd s03-a-reference-idle-field-projection-commutes-with-an-unrelated-update
  (equal (acl2::tp-get key (acl2::tp-set field value sampled))
         (if (equal key field) value (acl2::tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-a-reference-idle-reply-leaves-all-computation-fields
  (implies (not (member-equal key '(:tx :partial)))
    (equal (acl2::tp-get key (acl2::tp-reply kind token sampled))
           (acl2::tp-get key sampled)))
  :hints (("Goal" :in-theory (enable acl2::tp-reply member-equal
                                     s03-a-reference-idle-field-projection-commutes-with-an-unrelated-update)))))

(local (defthmd s03-an-idle-reference-dispatch-with-no-command-keeps-every-computational-field
  (b* ((tape (acl2::tp-get :tape sampled))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       ((mv next & &) (acl2::ts-dispatch rom packet edge sampled)))
    (implies (and (true-listp tape) (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :phase sampled))
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0)
                  (equal (nth 3 actions) 0) (equal (nth 4 actions) 0)
                  (not (member-equal key '(:tx :partial))))
      (equal (acl2::tp-get key next) (acl2::tp-get key sampled))))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-dispatch acl2::tp-dispatch acl2::ts-update
                            s03-reference-packet-command-effects
                            s03-a-reference-idle-reply-leaves-all-computation-fields
                            s03-a-reference-idle-field-projection-commutes-with-an-unrelated-update
                            nth member-equal len acl2::len-when-atom car-cons cdr-cons)
                           (acl2::tp-get acl2::tp-set acl2::tp-kind acl2::tp-token acl2::tp-reply
                            acl2::ts-core-plan acl2::tp-plan acl2::ts-core-clock acl2::ts-sample-clock
                            acl2::tp-engine acl2::ts-initial acl2::ts-seed-bytes acl2::tp-crc logior))
           :do-not-induct t))))

(defthmd s03-the-released-idle-reference-clock-without-a-command-keeps-every-computational-field
  (b* ((rx (acl2::tp-get :rx sampled))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) (acl2::tp-get :partial sampled)
                                        (acl2::tp-get :wait sampled)))
       (tape (acl2::tp-get :tape sampled))
       (actions (s03-reference-packet-command-effects packet (len tape) 0 0 0 0))
       ((mv next & &) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (true-listp tape)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled))
                  (equal (nth 1 actions) 0) (equal (nth 2 actions) 0)
                  (equal (nth 3 actions) 0) (equal (nth 4 actions) 0)
                  (not (member-equal key '(:rx :tx :partial :wait))))
      (equal (acl2::tp-get key next) (acl2::tp-get key sampled))))
  :hints (("Goal"
           :use ((:instance s03-an-idle-reference-dispatch-with-no-command-keeps-every-computational-field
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
           :in-theory (union-theories '(acl2::ts-cycle acl2::ts-update member-equal
                                        s03-a-reference-idle-field-projection-commutes-with-an-unrelated-update
                                        car-cons cdr-cons mv-nth (:e equal) (:e eql) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
