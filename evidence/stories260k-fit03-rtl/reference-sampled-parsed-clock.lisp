(in-package "SV")
(include-book "reference-sampled-packet-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-reference-packet-field-update-keeps-the-unrelated-fields
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal" :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-a-reference-core-clock-keeps-the-prefix-and-does-not-commit
  (b* (((mv next & commit) (acl2::ts-core-clock rom sampled)))
    (and (equal (acl2::tp-get :partial next) (acl2::tp-get :partial sampled))
         (not commit)))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-core-clock acl2::ts-score acl2::ts-write-row acl2::ts-update
                            s03-a-reference-packet-field-update-keeps-the-unrelated-fields)
                           (acl2::tp-get acl2::tp-set acl2::tp-write acl2::tp-transaction
                            acl2::tp-decode acl2::tp-count))
           :do-not-induct t))))

(local (defthmd s03-a-reference-sampler-clock-clears-the-parser-prefix-exactly-on-commit
  (b* (((mv next & commit) (acl2::ts-sample-clock rom sampled)))
    (equal (acl2::tp-get :partial next)
           (if commit nil (acl2::tp-get :partial sampled))))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-sample-clock acl2::ts-write-row acl2::ts-update acl2::tp-reply
                            s03-a-reference-packet-field-update-keeps-the-unrelated-fields)
                           (acl2::tp-get acl2::tp-set acl2::tp-frame acl2::tp-write acl2::ts-product-step
                            acl2::ts-cdf-cross-p acl2::ts-row mod acl2::ts-advance acl2::ts-u64 acl2::ts-rotl))
           :do-not-induct t))))

(local (defthmd s03-an-absent-reference-frame-cannot-be-a-clear-command
  (implies (not (consp packet))
    (not (equal (acl2::tp-kind packet) 2)))
  :hints (("Goal" :in-theory (enable acl2::tp-kind len)))))

(local (defthmd s03-a-reference-idle-fallback-clock-keeps-the-parser-result
  (b* (((mv next & commit) (acl2::tp-dispatch rom packet edge sampled)))
    (implies (and (not (acl2::tp-get :plan sampled))
                  (or (not packet) (not (acl2::tp-get :partial sampled))))
      (and (equal (acl2::tp-get :partial next) (acl2::tp-get :partial sampled))
           (not commit))))
  :hints (("Goal"
           :use s03-an-absent-reference-frame-cannot-be-a-clear-command
           :in-theory (e/d (acl2::tp-dispatch acl2::tp-reply
                            s03-a-reference-packet-field-update-keeps-the-unrelated-fields)
                           (acl2::tp-get acl2::tp-set acl2::tp-frame acl2::tp-kind acl2::tp-token
                            acl2::tp-plan acl2::tp-engine))
           :cases ((equal packet nil))
           :do-not-induct t))))

(local (defthmd s03-reference-dispatch-keeps-the-parser-result-unless-the-sampler-commits
  (b* (((mv next & commit) (acl2::ts-dispatch rom packet edge sampled)))
    (implies (or (not packet) (not (acl2::tp-get :partial sampled)))
      (equal (acl2::tp-get :partial next)
             (if commit nil (acl2::tp-get :partial sampled)))))
  :hints (("Goal"
           :use (s03-a-reference-core-clock-keeps-the-prefix-and-does-not-commit
                 s03-a-reference-sampler-clock-clears-the-parser-prefix-exactly-on-commit
                 s03-a-reference-idle-fallback-clock-keeps-the-parser-result
                 s03-an-absent-reference-frame-cannot-be-a-clear-command)
           :in-theory (e/d (acl2::ts-dispatch acl2::ts-update acl2::tp-reply
                            s03-a-reference-packet-field-update-keeps-the-unrelated-fields)
                           (acl2::tp-dispatch acl2::ts-core-clock acl2::ts-sample-clock acl2::tp-get
                            acl2::tp-set acl2::tp-frame acl2::tp-kind acl2::tp-token acl2::ts-core-plan
                            acl2::ts-initial acl2::ts-seed-bytes acl2::tp-crc))
           :do-not-induct t))))

(local (defthmd s03-a-reference-parser-event-has-consumed-or-expired-the-partial-packet
  (b* (((mv packet next &) (acl2::ts-parse byte partial wait)))
    (implies packet (equal next nil)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-parse mv-nth car-cons cdr-cons
                                        (:e consp) (:e equal) (:e eql) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-reference-cycle-saves-the-parser-result-unless-the-sampler-commits
  (b* ((byte (nth 6 (acl2::tp-get :rx sampled)))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       ((mv & parsed &) (acl2::ts-parse byte partial wait))
       ((mv next & commit) (acl2::ts-cycle pins edge rom sampled)))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)))
      (equal (acl2::tp-get :partial next) (if commit nil parsed))))
  :hints (("Goal"
           :use ((:instance s03-a-reference-parser-event-has-consumed-or-expired-the-partial-packet
                            (byte (nth 6 (acl2::tp-get :rx sampled)))
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled)))
                 (:instance s03-reference-dispatch-keeps-the-parser-result-unless-the-sampler-commits
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                              (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                            (sampled (acl2::ts-update
                                      (list :partial (mv-nth 1 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))
                                            :wait (mv-nth 2 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                            (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                                      (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx sampled)) sampled)))))
           :in-theory (union-theories '(acl2::ts-cycle acl2::ts-update mv-nth car-cons cdr-cons
                                        s03-a-reference-packet-field-update-keeps-the-unrelated-fields
                                        (:e eql) (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
