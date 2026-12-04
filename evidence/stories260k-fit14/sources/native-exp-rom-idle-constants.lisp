(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-exp-grstn-name (lane)
  (list* "core" "exponential"
         (concatenate 'string "value_mem_value_mem_0_" (str::natstr (nfix lane)) "_s")
         "grstn"))

(local
 (defthmd s14-low-clock-reads-the-actual-sequential-equation
  (let* ((seq (car (s14-machine-tables))) (term (svex-lookup key seq))
         (env (cons '("core_clk" . 0) (s14-public-native-base rst rx prior))))
   (implies term
     (equal (svex-env-lookup key (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil)))
            (svex-eval term env))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-native-half-clock s14-public-native-base
                 s14-public-base-env svex-env-lookup-of-svex-alist-eval
                 mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-native-exp-lane-global-reset-is-a-constant-equation
  (implies (and (natp lane) (< lane 8))
    (equal (svex-lookup (s14-public-register-key (s14-exp-grstn-name lane))
                        (car (s14-machine-tables)))
           (svex-quote 1)))
  :hints (("Goal"
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (union-theories '(natp (:e s14-exp-grstn-name) (:e s14-public-register-key)
                (:e s14-machine-tables) (:e svex-lookup) (:e svex-quote)
                (:e car) (:e cdr) (:e equal))
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-low-clock-drives-exp-ground-and-each-global-reset-contact
  (let ((low (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil))))
    (and (equal (svex-env-lookup (s14-public-register-key '("core" "exponential" . "GND")) low) 0)
         (implies (and (natp lane) (< lane 8))
           (equal (svex-env-lookup (s14-public-register-key (s14-exp-grstn-name lane)) low) 1))))
  :hints (("Goal"
    :use ((:instance s14-low-clock-reads-the-actual-sequential-equation
             (key (s14-public-register-key '("core" "exponential" . "GND"))))
          (:instance s14-low-clock-reads-the-actual-sequential-equation
             (key (s14-public-register-key (s14-exp-grstn-name lane))))
          s14-native-exp-lane-global-reset-is-a-constant-equation)
    :in-theory (union-theories '(svex-eval-of-quoted (:e s14-public-register-key)
                  (:e s14-machine-tables) (:e svex-lookup) (:e svex-quote)
                  (:e svex-kind) (:e svex-quote->val) (:e car) (:e cdr))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
