(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-idle-reference-field-update-preserves-each-other-raw-pair
  (equal (assoc-equal key (acl2::tp-set field value reference))
         (if (equal key field) (cons field value) (assoc-equal key reference)))
  :hints (("Goal" :induct (put-assoc-equal field value reference)
           :in-theory (enable acl2::tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-an-idle-reference-field-update-preserves-each-other-value
  (equal (acl2::tp-get key (acl2::tp-set field value reference))
         (if (equal key field) value (acl2::tp-get key reference)))
  :hints (("Goal" :in-theory (enable acl2::tp-get s03-an-idle-reference-field-update-preserves-each-other-raw-pair)))))

(local (defthmd s03-a-reference-parser-event-has-no-unconsumed-prefix-or-deadline
  (b* (((mv packet partial wait) (acl2::ts-parse byte prefix deadline)))
    (implies packet (and (equal partial nil) (equal wait 0))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-parse mv-nth car-cons cdr-cons
                                        (:e eql) (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-an-idle-reference-dispatch-without-clear-retains-the-parser-pairs
  (b* ((output (mv-nth 0 (acl2::ts-dispatch rom packet edge reference)))
       (actions (s03-reference-packet-command-effects packet (len (acl2::tp-get :tape reference)) 0 0 0 0)))
    (implies (and (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))
                  (not (acl2::tp-get :tx reference)) (equal (nth 1 actions) 0)
                  (implies packet (equal (assoc-equal :partial reference) (cons :partial nil))))
      (and (equal (assoc-equal :rx output) (assoc-equal :rx reference))
           (equal (assoc-equal :partial output) (assoc-equal :partial reference))
           (equal (assoc-equal :wait output) (assoc-equal :wait reference))
           (implies (acl2::tp-get :tx output) (not (null packet))))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-dispatch acl2::tp-dispatch acl2::ts-update acl2::tp-reply
                                        s03-reference-packet-command-effects
                                        s03-an-idle-reference-field-update-preserves-each-other-raw-pair
                                        s03-an-idle-reference-field-update-preserves-each-other-value
                                        acl2::tp-get mv-nth nth car-cons cdr-cons
                                        (:e eql) (:e equal) (:e eq) (:e endp) (:e zp) (:e binary-+)
                                        (:e acl2::tp-kind))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((parsed '(acl2::ts-parse (nth 6 (acl2::tp-get :rx reference))
                    (acl2::tp-get :partial reference) (acl2::tp-get :wait reference)))
       (packet `(mv-nth 0 ,parsed)) (partial `(mv-nth 1 ,parsed)) (wait `(mv-nth 2 ,parsed))
       (next-rx '(acl2::tp-rx (cadr pins) (acl2::tp-get :rx reference)))
       (assembled `(acl2::ts-update (list :partial ,partial :wait ,wait) (acl2::tp-set :rx ,next-rx reference)))
       (next '(mv-nth 0 (acl2::ts-cycle pins edge rom reference))))
    `(defthmd s03-a-released-idle-reference-clock-without-clear-saves-the-exact-receiver-prefix-and-deadline
       (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx reference))
                     (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))
                     (equal (nth 1 (s03-sampled-idle-command-actions reference)) 0))
         (and (equal (assoc-equal :rx ,next) (cons :rx ,next-rx))
              (equal (assoc-equal :partial ,next) (cons :partial ,partial))
              (equal (acl2::tp-get :partial ,next) ,partial)
              (equal (acl2::tp-get :wait ,next) ,wait)
              (implies (acl2::tp-get :tx ,next) (and (not ,partial) (equal ,wait 0)))))
       :hints (("Goal"
                :use ((:instance s03-an-idle-reference-dispatch-without-clear-retains-the-parser-pairs
                                 (reference ,assembled) (packet ,packet))
                      (:instance s03-a-reference-parser-event-has-no-unconsumed-prefix-or-deadline
                                 (byte (nth 6 (acl2::tp-get :rx reference)))
                                 (prefix (acl2::tp-get :partial reference)) (deadline (acl2::tp-get :wait reference))))
                :in-theory (union-theories '(acl2::ts-cycle acl2::ts-update acl2::tp-get s03-sampled-idle-command-actions
                                             s03-an-idle-reference-field-update-preserves-each-other-raw-pair
                                             s03-an-idle-reference-field-update-preserves-each-other-value
                                             mv-nth car-cons cdr-cons (:e eql) (:e equal) (:e endp) (:e zp) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
