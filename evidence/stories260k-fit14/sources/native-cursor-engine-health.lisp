(in-package "SV")
(include-book "native-cursor-health-quiet" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-cursor-engine-health-term (age op div-busy div-valid div-fault root-busy
                                        root-valid exp-valid exp-range exp-endpoint exp-data)
  (b* ((issue (m5d-vg-test '=== age 2))
       (retire (m5d-vg-test '=== age 127))
       (divide (m5d-vg-test '=== op 9))
       (root (m5d-vg-test '=== op 11))
       (lut (m5d-vg-test '=== op 2))
       (exp-legal
        (svex-call '? (list exp-endpoint 1
          (m5d-vg-all (list (m5d-vg-test '< 0 exp-data)
                            (m5d-vg-test '< exp-data 1073741825)))))))
    (m5d-vg-all
     (list
      (m5d-vg-imp (m5d-vg-all (list divide issue))
        (m5d-vg-all (list (m5d-vg-test '=== div-busy 0) (m5d-vg-test '=== div-valid 0))))
      (m5d-vg-imp (m5d-vg-all (list root issue))
        (m5d-vg-all (list (m5d-vg-test '=== root-busy 0) (m5d-vg-test '=== root-valid 0))))
      (m5d-vg-imp (m5d-vg-all (list divide retire))
        (m5d-vg-all (list (m5d-vg-test '=== div-valid 1) (m5d-vg-test '=== div-fault 0))))
      (m5d-vg-imp (m5d-vg-all (list root retire)) (m5d-vg-test '=== root-valid 1))
      (m5d-vg-imp (m5d-vg-all (list lut issue))
        (m5d-vg-all (list exp-valid (m5d-vg-test '=== exp-range 0) exp-legal)))))))

(defund s14-cursor-engine-health-clauses (age op div-busy div-valid div-fault root-busy
                                            root-valid exp-valid exp-range exp-endpoint exp-data)
  (and (implies (and (equal age 2) (equal op 9))
                (and (equal div-busy 0) (equal div-valid 0)))
       (implies (and (equal age 2) (equal op 11))
                (and (equal root-busy 0) (equal root-valid 0)))
       (implies (and (equal age 127) (equal op 9))
                (and (equal div-valid 1) (equal div-fault 0)))
       (implies (and (equal age 127) (equal op 11)) (equal root-valid 1))
       (implies (and (equal age 2) (equal op 2))
                (and (equal exp-valid 1) (equal exp-range 0)
                     (or (equal exp-endpoint 1)
                         (and (equal exp-endpoint 0) (integerp exp-data)
                              (< 0 exp-data) (<= exp-data 1073741824)))))))

(local (defthmd s14-engine-health-case-eval
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                    svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd s14-engine-health-compare-eval
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-test '< a b) env)
         (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                    svex-apply 4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower
                                    4vec-concat bool->vec)))))

(local (defthmd s14-engine-health-and-eval
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
   (equal (svex-eval (svex-call 'bitand (list a b)) env)
          (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))

(local (defthmd s14-engine-health-if-eval
 (implies (bitp (svex-eval flag env))
   (equal (svex-eval (svex-call '? (list flag yes no)) env)
          (if (equal (svex-eval flag env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))

(local (defthmd s14-cursor-engine-status-certifies-the-health-term
  (implies (s14-cursor-engine-health-clauses
              (svex-eval age env) (svex-eval op env)
              (svex-eval div-busy env) (svex-eval div-valid env) (svex-eval div-fault env)
              (svex-eval root-busy env) (svex-eval root-valid env)
              (svex-eval exp-valid env) (svex-eval exp-range env)
              (svex-eval exp-endpoint env) (svex-eval exp-data env))
    (equal (svex-eval (s14-cursor-engine-health-term age op div-busy div-valid div-fault
                            root-busy root-valid exp-valid exp-range exp-endpoint exp-data) env)
           1))
  :hints (("Goal"
    :in-theory (union-theories '(s14-cursor-engine-health-clauses s14-cursor-engine-health-term
       m5d-vg-all m5d-vg-imp s14-engine-health-case-eval s14-engine-health-compare-eval
       s14-engine-health-and-eval s14-engine-health-if-eval
       bitp (:e bitp) (:e endp) (:e equal) car-cons cdr-cons
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defund s14-cursor-physical-engine-health (prior rx)
  (b* ((env (s14-public-native-base 1 rx prior)))
    (s14-cursor-engine-health-clauses
     (svex-eval (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env)
     (svex-eval (car (m5d-vg-decoder)) env)
     (svex-eval (m5d-vg-status-bit "busy_q") env)
     (svex-eval (m5d-vg-status-bit "div_valid") env)
     (svex-eval (m5d-vg-status-bit "div_fault") env)
     (svex-eval (m5d-vg-status-bit "busy_q_0") env)
     (svex-eval (m5d-vg-status-bit "root_valid") env)
     (svex-eval (m5d-vg-status-bit "exp_valid") env)
     (svex-eval (m5d-vg-status-bit "exp_range") env)
     (svex-eval (m5d-vg-status-bit "endpoint_select_q") env)
     (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) env))))

(assert-event
 (equal (m5d-vg-arithmetic-healthy)
    (s14-cursor-engine-health-term
        (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (car (m5d-vg-decoder))
        (m5d-vg-status-bit "busy_q") (m5d-vg-status-bit "div_valid")
        (m5d-vg-status-bit "div_fault") (m5d-vg-status-bit "busy_q_0")
        (m5d-vg-status-bit "root_valid") (m5d-vg-status-bit "exp_valid")
        (m5d-vg-status-bit "exp_range") (m5d-vg-status-bit "endpoint_select_q")
        (m5d-vg-pack (m5d-vg-exp-contacts 31)))))

(defthmd s14-delayed-physical-engine-status-clauses-imply-the-cursor-health-guard
 (implies (s14-cursor-physical-engine-health prior rx)
   (m5d-vg-healthy-contacts prior rx))
 :hints (("Goal"
    :use ((:instance s14-cursor-engine-status-certifies-the-health-term
           (env (s14-public-native-base 1 rx prior))
           (age (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*))) (op (car (m5d-vg-decoder)))
           (div-busy (m5d-vg-status-bit "busy_q")) (div-valid (m5d-vg-status-bit "div_valid"))
           (div-fault (m5d-vg-status-bit "div_fault")) (root-busy (m5d-vg-status-bit "busy_q_0"))
           (root-valid (m5d-vg-status-bit "root_valid")) (exp-valid (m5d-vg-status-bit "exp_valid"))
           (exp-range (m5d-vg-status-bit "exp_range")) (exp-endpoint (m5d-vg-status-bit "endpoint_select_q"))
           (exp-data (m5d-vg-pack (m5d-vg-exp-contacts 31)))))
    :in-theory (union-theories '(m5d-vg-healthy-contacts s14-cursor-physical-engine-health
      (:e m5d-vg-arithmetic-healthy) (:e s14-cursor-engine-health-term)
      (:e m5d-vg-prior-terms) (:e m5d-vg-decoder) (:e m5d-vg-status-bit)
      (:e m5d-vg-pack) (:e m5d-vg-exp-contacts) (:e nth) (:e car))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
