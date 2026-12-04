; The selected fast register is clocked by 64 DFFREs in fit14. Resolve their
; formal D and CE pins in the frozen two-phase machine. The nonselected
; payload and the old register on a capture edge are unconstrained.
(in-package "SV")
(include-book "native-public-rx" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "issue-contacts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-fast-q-field* '(unused ("core" . "simple_value") 64))

(defun s14-fast-formal-names (name)
  (cadr (assoc-equal name acl2::*s14-physical-issue-pins*)))

(assert-event
 (let ((d (s14-fast-formal-names "formal/simple-D"))
       (ce (s14-fast-formal-names "formal/simple-issue-enable"))
       (table (svex-alist-keys (cadr (s14-machine-tables)))))
   (and (equal (len d) 64) (equal (len ce) 64)
        (no-duplicatesp-equal d) (no-duplicatesp-equal ce)
        (subsetp-equal d table) (subsetp-equal ce table)
        (svex-lookup (s14-public-register-key (cadr *s14-fast-q-field*))
                     (car (s14-machine-tables))))))

(defun s14-arithmetic-pre-contact (name)
  (let ((term (svex-lookup name (cadr (s14-machine-tables)))))
    (svex-rewrite-top (svex-compose (or term (svex-quote (4vec-x)))
                                   '(("core_clk" . 0))))))

(defun s14-arithmetic-contact-word (names)
  (if (endp names) 0
    (svex-call 'concat
               (list 1 (s14-arithmetic-pre-contact (car names))
                     (s14-arithmetic-contact-word (cdr names))))))

(defund s14-fast-formal-word (name)
  (svex-rewrite-top (s14-arithmetic-contact-word (s14-fast-formal-names name))))

(defun s14-arithmetic-case-equal (a b)
  (s14-public-limit-term 1 (svex-call '=== (list a b))))

(defun s14-arithmetic-and (terms)
  (if (endp terms) 1
    (svex-call 'bitand (list (car terms) (s14-arithmetic-and (cdr terms))))))

(defun s14-arithmetic-select (guard set unset)
  (svex-call '?* (list guard set unset)))

(defun s14-arithmetic-known-word (term)
  (s14-arithmetic-case-equal (svex-call '< (list term term)) 0))

(defund s14-fast-clock-source (capturep)
  (if capturep (s14-fast-formal-word "formal/simple-D")
    (s14-public-previous-term *s14-fast-q-field*)))

; On a hold, only the retained value must be binary. On a capture, only the
; sampled D pins must be binary. The comparison is unknown on X/Z data.
(defund s14-fast-clock-guard (capturep)
  (s14-arithmetic-and
    (list (s14-arithmetic-case-equal (s14-fast-formal-word "formal/simple-issue-enable")
                                    (if capturep (logmask 64) 0))
          (s14-arithmetic-known-word (s14-fast-clock-source capturep)))))

(defund s14-fast-guarded-term (capturep nextp)
  (let ((x (if nextp (s14-public-risen-term *s14-fast-q-field*)
             (s14-fast-clock-source capturep))))
    (svex-rewrite-top (svex-call '?* (list (s14-fast-clock-guard capturep) x 0)))))

(local (defthmd s14-fast-empty-source-mask
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (enable svex-env-check-boolmasks)))))

(defun s14-fast-clock-certificate (capturep name)
  (declare (xargs :mode :program))
  (let* ((a (s14-fast-guarded-term capturep t))
         (b (s14-fast-guarded-term capturep nil))
         (proof (s14-public-proof-for-difference (s14-public-bit-difference a b) nil)))
    `(defthmd ,name
       (equal (svex-eval (s14-fast-guarded-term ,capturep t) env)
              (svex-eval (s14-fast-guarded-term ,capturep nil) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                               (lhs (s14-fast-guarded-term ,capturep t))
                               (rhs (s14-fast-guarded-term ,capturep nil))
                               (proof ',proof) (masks nil)))
               :in-theory (union-theories '(s14-fast-empty-source-mask (:e svar-boolmasks-p)
                        (:e s14-fast-guarded-term) (:e s14-public-bit-difference)
                        (:e s14-snapshot-verified-proof)) (theory 'minimal-theory))
               :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-fast-clock-certificate t 's14-fast-dffre-bank-captures-its-own-inputs)))
(make-event (value (s14-fast-clock-certificate nil 's14-fast-dffre-bank-retains-its-own-word)))

(local (defthmd s14-fast-live-guard-selects-branch
  (implies (equal (svex-eval g env) 1)
           (equal (svex-eval (svex-rewrite-top (svex-call '?* (list g x 0))) env)
                  (svex-eval x env)))
  :hints (("Goal" :in-theory (enable svex-rewrite-top-correct svex-eval
                                     svexlist-eval svex-apply 4vec-?* 3vec-?*)))))

(local (defthmd s14-fast-limit-nat-evaluation
  (implies (natp width)
    (equal (svex-eval (s14-public-limit-term width rhs) env)
           (4vec-concat width (svex-eval rhs env) 0)))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
                                     svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-fast-rise-projection
  (implies (bitp rx)
    (equal (svex-eval (s14-public-risen-term *s14-fast-q-field*) (s14-public-native-base 1 rx prior))
           (4vec-concat 64 (svex-env-lookup (s14-public-register-key (cadr *s14-fast-q-field*))
                                            (s14-public-native-high prior 1 rx)) 0)))
  :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
                           (name (cadr *s14-fast-q-field*)) (rst 1)))
           :in-theory (union-theories
                        '(s14-public-risen-term s14-fast-limit-nat-evaluation
                          (:e bitp) (:e natp) car-cons cdr-cons)
                        (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-real-fast-register-captures-or-holds-on-the-fitted-rising-edge
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (booleanp capturep)
                  (equal (svex-eval (s14-fast-clock-guard capturep) env) 1))
      (equal (4vec-concat 64 (svex-env-lookup (s14-public-register-key (cadr *s14-fast-q-field*))
                                              (s14-public-native-high prior 1 rx)) 0)
             (svex-eval (s14-fast-clock-source capturep) env))))
  :hints (("Goal" :cases ((equal capturep nil))
           :use ((:instance s14-fast-dffre-bank-captures-its-own-inputs (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-fast-dffre-bank-retains-its-own-word (env (s14-public-native-base 1 rx prior)))
                 s14-fast-rise-projection)
           :in-theory (union-theories '(booleanp s14-fast-guarded-term s14-fast-live-guard-selects-branch)
                          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
