(in-package "SV")
(include-book "native-effect-launch-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defund s14-native-busy-clock-pair (kind)
  (let* ((next (s14-public-control-word '("busy" "busy_Z" 1) :high))
         (old (s14-public-control-word '("busy" "busy_Z" 1) :old)))
    (if (eq kind :post)
      (list next (s14-effect-post-contact "chip/service/busy_Z"))
      (let* ((rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
             (permit (s14-public-limit-term 1 (s14-public-pre-contact "chip/service/n216_7")))
             (done (s14-public-limit-term 1 (s14-public-pre-contact "chip/service/done_Z")))
             (retained (svex-call '? (list rst
                (svex-call '? (list permit (svex-call '? (list done 0 1)) 0)) 0))))
        (list (s14-effect-when-equal old 1 next 0)
              (s14-effect-when-equal old 1 retained 0))))))

(defun s14-native-busy-equation-event (kind theorem)
  (declare (xargs :mode :program))
  (b* ((pair (s14-native-busy-clock-pair kind))
       (proof (s14-public-proof-for-difference
                (s14-public-bit-difference (car pair) (cadr pair))
                *s14-fitted-completion-inputs*)))
    `(defthmd ,theorem
       (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
         (equal (svex-eval (car (s14-native-busy-clock-pair ,kind)) env)
                (svex-eval (cadr (s14-native-busy-clock-pair ,kind)) env)))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                  (lhs (car (s14-native-busy-clock-pair ,kind)))
                  (rhs (cadr (s14-native-busy-clock-pair ,kind)))
                  (masks *s14-fitted-completion-inputs*) (proof ',proof)))
         :in-theory (union-theories '((:e s14-native-busy-clock-pair) (:e car) (:e cdr)
                     (:e s14-public-bit-difference) (:e svar-boolmasks-p)
                     (:e s14-snapshot-verified-proof))
                    (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-native-busy-equation-event :post
  's14-fitted-post-busy-contact-equals-the-actual-successor-register)))
(make-event (value (s14-native-busy-equation-event :held
  's14-owned-fitted-busy-register-releases-on-reset-clear-or-done)))
