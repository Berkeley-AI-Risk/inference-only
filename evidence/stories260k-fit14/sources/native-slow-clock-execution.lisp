(in-package "SV")
(include-book "native-slow-clock-meaning" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-slow-clock-argument-environment (rootp env)
  (svex-alist-eval (s14-slow-clock-control-map rootp) env))

(defund s14-slow-clock-control-inputs-typed (rootp args)
 (b* ((busy (svex-env-lookup "busy" args))
      (valid (svex-env-lookup "valid" args))
      (count (svex-env-lookup "iteration" args)))
   (and (bitp (svex-env-lookup "reset" args))
        (bitp (svex-env-lookup "permit" args))
        (bitp (svex-env-lookup "live" args))
        (unsigned-byte-p 7 (svex-env-lookup "age" args))
        (bitp busy)
        (bitp valid)
        (not (and (equal busy 1) (equal valid 1)))
        (unsigned-byte-p (if rootp 5 6) count)
        (implies (equal busy 1) (<= count (if rootp 22 63))))))

(defund s14-slow-clock-literal-next (rootp args)
 (b* ((reset (svex-env-lookup "reset" args))
      (permit (svex-env-lookup "permit" args))
      (live (svex-env-lookup "live" args))
      (age (svex-env-lookup "age" args))
      (busy (svex-env-lookup "busy" args))
      (valid (svex-env-lookup "valid" args))
      (count (svex-env-lookup "iteration" args)))
   (if (and (equal reset 1) (equal permit 1))
     (acl2::m5d-slow-age-clock (if rootp 22 63) busy valid count
       (and (equal live 1) (equal age 2))
       (and (equal live 1) (equal age 127)))
     '(0 0 0))))

(local
 (defthmd s14-numerical-slow-clock-uses-the-same-svex-parameter-word
  (equal (list (cons "reset" (svex-env-lookup "reset" a))
               (cons "permit" (svex-env-lookup "permit" a))
               (cons "live" (svex-env-lookup "live" a))
               (cons "age" (svex-env-lookup "age" a))
               (cons "busy" (svex-env-lookup "busy" a))
               (cons "valid" (svex-env-lookup "valid" a))
               (cons "iteration" (svex-env-lookup "iteration" a)))
         (svex-alist-eval '(("reset" . "reset") ("permit" . "permit") ("live" . "live")
                           ("age" . "age") ("busy" . "busy") ("valid" . "valid")
                           ("iteration" . "iteration")) a))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval)))))

(local
 (defthmd s14-seven-slow-list-bindings-are-the-explicit-extract
   (equal (svex-alist-eval '(("reset" . "reset") ("permit" . "permit") ("live" . "live")
                           ("age" . "age") ("busy" . "busy") ("valid" . "valid")
                           ("iteration" . "iteration")) args)
          (svex-env-extract '("reset" "permit" "live" "age" "busy" "valid" "iteration") args))
   :hints (("Goal" :use ((:instance s14-numerical-slow-clock-uses-the-same-svex-parameter-word (a args)))
     :in-theory (enable svex-env-extract svarlist-fix)))))

(local
 (defthmd s14-slow-template-sees-only-the-seven-list-arguments
   (implies (booleanp rootp)
    (equal (svexlist-eval (s14-slow-clock-control-template rootp)
             (svex-alist-eval '(("reset" . "reset") ("permit" . "permit") ("live" . "live")
                               ("age" . "age") ("busy" . "busy") ("valid" . "valid")
                               ("iteration" . "iteration")) args))
          (svexlist-eval (s14-slow-clock-control-template rootp) args)))
   :hints (("Goal"
     :use ((:instance svexlist-eval-extract-var-superset
               (x (s14-slow-clock-control-template rootp))
               (vars '("reset" "permit" "live" "age" "busy" "valid" "iteration"))
               (env args)))
     :in-theory (union-theories '(s14-seven-slow-list-bindings-are-the-explicit-extract booleanp
                  (:e svexlist-vars) (:e svarlist-fix) (:e subsetp-equal)
                  (:e s14-slow-clock-control-template))
                   (theory 'minimal-theory))
     :cases ((equal rootp nil)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-numerical-slow-clock-template-correct
   (implies (and (booleanp rootp) (s14-slow-clock-control-inputs-typed rootp args))
     (equal (svexlist-eval (s14-slow-clock-control-template rootp) args)
            (s14-slow-clock-literal-next rootp args)))
   :hints (("Goal"
    :use ((:instance s14-small-slow-clock-formula-is-the-program-age-clock
              (reset (svex-env-lookup "reset" args))
              (permit (svex-env-lookup "permit" args))
              (live (svex-env-lookup "live" args))
              (age (svex-env-lookup "age" args))
              (busy (svex-env-lookup "busy" args))
              (valid (svex-env-lookup "valid" args))
              (count (svex-env-lookup "iteration" args))))
    :in-theory (union-theories '(s14-slow-clock-control-inputs-typed
              s14-slow-clock-literal-next s14-eval-slow-clock-template
              s14-numerical-slow-clock-uses-the-same-svex-parameter-word
              s14-slow-template-sees-only-the-seven-list-arguments)
            (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fitted-slow-expectation-is-the-instantiated-clock-template
   (implies (booleanp rootp)
     (equal (s14-fitted-slow-control-expectation rootp env)
            (svexlist-eval (s14-slow-clock-control-template rootp)
                        (s14-slow-clock-argument-environment rootp env))))
   :hints (("Goal"
    :use ((:instance svexlist-eval-of-svexlist-subst
            (pat (s14-slow-clock-control-template rootp)) (al (s14-slow-clock-control-map rootp))))
    :in-theory (union-theories '(s14-fitted-slow-control-expectation
          s14-slow-clock-argument-environment booleanp svexlist-eval car-cons cdr-cons (:e svexlist-subst)
          (:e s14-slow-clock-control-map) (:e s14-slow-clock-control-template)
          (:e s14-slow-projected-control-next) (:e svex-kind) (:e svex-call->args)) (theory 'minimal-theory))
    :cases ((equal rootp nil)) :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-slow-controls-advance-the-literal-program-age
 (b* ((env (s14-public-native-base rst rx prior))
      (args (s14-slow-clock-argument-environment rootp env)))
   (implies (and (booleanp rootp) (bitp rst) (bitp rx)
                 (s14-cursor-slow-control-inputs-known env)
                 (s14-slow-clock-control-inputs-typed rootp args)
                 (equal (svex-eval (s14-slow-projected-control-guard rootp) env) 1))
    (equal (s14-fitted-slow-control-view rootp (s14-public-native-high prior rst rx))
           (s14-slow-clock-literal-next rootp args))))
 :hints (("Goal"
    :use ((:instance s14-numerical-slow-clock-template-correct
                           (args (s14-slow-clock-argument-environment rootp (s14-public-native-base rst rx prior))))
          (:instance s14-fitted-slow-expectation-is-the-instantiated-clock-template
                           (env (s14-public-native-base rst rx prior)))
          s14-actual-root-successor-is-the-fitted-control-clock
          s14-actual-divider-successor-is-the-fitted-control-clock)
    :in-theory (union-theories '(booleanp) (theory 'minimal-theory))
    :cases ((equal rootp nil)) :do-not '(preprocess) :do-not-induct t)))
