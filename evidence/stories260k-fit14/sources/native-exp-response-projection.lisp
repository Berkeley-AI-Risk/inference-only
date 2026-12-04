(in-package "SV")
(include-book "native-exp-rom-selected-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-engine-health" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-exp-registered-lane-forms (lane count)
  (if (zp count) nil
      (cons (s14-exp-lane-prior-term 4 lane "bp_reg_sync")
            (s14-exp-registered-lane-forms (1+ lane) (1- count)))))

(defun s14-exp-rom-pack-lane-forms (forms)
  (if (endp forms) 0
      (svex-call 'concat (list 4 (car forms)
                              (s14-exp-rom-pack-lane-forms (cdr forms))))))

(defund s14-exp-rom-concatenated-latches ()
  (s14-public-limit-term 31
     (s14-exp-rom-pack-lane-forms (s14-exp-registered-lane-forms 0 8))))

(local
 (defthmd s14-exp-unrestricted-registered-projection-requires-no-boolean-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(make-event
  (b* ((actual (m5d-vg-pack (m5d-vg-exp-contacts 31)))
       (word (s14-exp-rom-concatenated-latches))
       (error (s14-slow-direct-error 1 actual word))
       (proof (s14-snapshot-checked-region-certificate error nil)))
    (value
      `(defthmd s14-the-31-actual-exponential-response-contacts-are-the-concatenated-rom-latches
        (equal (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) env)
               (svex-eval (s14-exp-rom-concatenated-latches) env))
        :hints (("Goal"
          :use ((:instance s14-native-verified-live-clock-word-agreement
                          (bools nil) (guard 1) (proof ',proof)
                          (actual (m5d-vg-pack (m5d-vg-exp-contacts 31)))
                          (expected (s14-exp-rom-concatenated-latches))))
          :in-theory (union-theories '(s14-exp-unrestricted-registered-projection-requires-no-boolean-masks
             svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e svar-boolmasks-p)
             (:e m5d-vg-pack) (:e m5d-vg-exp-contacts) (:e s14-exp-rom-concatenated-latches)
             (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof))
             (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
