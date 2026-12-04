(in-package "SV")
(include-book "native-cursor-parked-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-scoped-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exact-parked-cursor-branch ()
 (b* ((rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
      (permit (s14-public-pre-contact "chip/service/n216_7"))
      (busy (s14-public-previous-term (car *m5d-vg-cursor-fields*))))
   (svex-call '?
     (list (m5d-vg-test '=== rst 1)
       (svex-call '? (list (m5d-vg-test '=== permit 1)
         (svex-call '? (list (m5d-vg-test '=== busy 1) 0 1)) 1)) 1))))

(make-event
 (b* ((lhs (s14-parked-cursor-guard)) (rhs (s14-exact-parked-cursor-branch))
      (diff (s14-public-bit-difference lhs rhs))
      (proof (s14-public-proof-for-difference diff *s14-native-cursor-non-exp-mask*)))
   (value
    `(defthmd s14-exact-parked-branch-equals-the-real-clock-guard
       (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                    (s14-native-non-exp-cursor-status-state-known prior))
         (equal (svex-eval (s14-parked-cursor-guard) (s14-public-native-base rst rx prior))
                (svex-eval (s14-exact-parked-cursor-branch) (s14-public-native-base rst rx prior))))
       :hints (("Goal"
        :use (s14-non-exp-cursor-mask-follows-from-fitted-prior-state
              (:instance s14-public-verified-outputs-agree
                 (lhs (s14-parked-cursor-guard)) (rhs (s14-exact-parked-cursor-branch))
                 (env (s14-public-native-base rst rx prior))
                 (masks *s14-native-cursor-non-exp-mask*) (proof ',proof)))
        :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
                      (:e s14-parked-cursor-guard) (:e s14-exact-parked-cursor-branch)
                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))

(local (defthmd s14-parked-choice-means-test-failed
 (equal (svex-eval (svex-call '? (list (m5d-vg-test '=== a 1) yes no)) env)
        (if (equal (svex-eval a env) 1) (svex-eval yes env) (svex-eval no env)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                       svex-apply 4vec-? 3vec-? 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd s14-parked-reset-in-generic-env
 (implies (bitp rst)
   (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply s14-public-limit-term
                         s14-public-base-env svex-env-lookup)))))

(local (defthmd s14-parked-service-reset-sample
 (implies (bitp rst)
   (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance s14-parked-reset-in-generic-env (params (cadddr (s14-machine-tables)))))
            :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-parked-busy-sample-is-the-actual-cursor
 (equal (svex-eval (s14-public-previous-term (car *m5d-vg-cursor-fields*))
                   (s14-public-native-base rst rx prior))
        (car (m5d-vg-cursor-view prior)))
 :hints (("Goal" :use (m5d-vg-view-reads-the-actual-prior-registers)
   :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields car-cons)
                    (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-physical-cursor-is-parked-exactly-on-reset-clear-or-idle
 (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
               (s14-native-non-exp-cursor-status-state-known prior))
   (equal (s14-parked-cursor-edge-p prior rst rx)
     (not (and (equal rst 1) (equal (s14-public-real-permit prior rst rx) 1)
               (equal (car (m5d-vg-cursor-view prior)) 1)))))
 :hints (("Goal"
  :use (s14-exact-parked-branch-equals-the-real-clock-guard
        (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7")))
  :in-theory (union-theories '(s14-parked-cursor-edge-p s14-exact-parked-cursor-branch
                 s14-parked-choice-means-test-failed s14-parked-service-reset-sample
                 s14-parked-busy-sample-is-the-actual-cursor s14-public-real-permit
                 (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr)
                 (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
               (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
