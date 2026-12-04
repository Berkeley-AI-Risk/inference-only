(in-package "ACL2")
(include-book "routed-service-tape-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local
 (defthm m5ds-commit-get-set
   (equal (tp-get key (tp-set changed value s))
          (if (equal key changed) value (tp-get key s)))
   :hints (("Goal" :induct (put-assoc-equal changed value s)
                   :in-theory (enable tp-get tp-set)))))

(defthmd m5ds-original-cycle-commits-exactly-its-running-engine
  (equal (mv-nth 2 (tp-cycle pins edge rom s))
         (and (equal (m5ds-phase pins s) :run)
              (m5ds-commit rom (m5ds-serial-prepared (cadr pins) s))))
  :hints (("Goal"
    :in-theory (e/d (m5ds-phase m5ds-frame m5ds-serial-prepared m5ds-commit tp-cycle tp-dispatch)
                    (tp-packet tp-engine tp-tx-advance tp-rx tp-kind tp-token tp-get tp-set
                     tp-reply tp-plan))
    :do-not-induct t)))
