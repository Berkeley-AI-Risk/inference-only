(in-package "SV")
(include-book "native-cursor-status-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-exp-scope" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-cursor-slow-status-fields*
  '(("root-busy" ("core" . "busy_q_0") 1)
    ("root-busy-shadow-1" ("core" "root" . "n465_10") 1)
    ("root-busy-shadow-2" ("core" "root" . "busy_q_11") 1)
    ("root-valid" ("core" . "root_valid") 1)
    ("root-valid-shadow-1" ("core" "root" . "n611_11") 1)
    ("root-valid-shadow-2" ("core" "root" . "response_valid_o_5") 1)
    ("divider-busy" ("core" . "busy_q") 1)
    ("divider-busy-shadow-1" ("core" "divider" . "n1344_10") 1)
    ("divider-busy-shadow-2" ("core" "divider" . "busy_q_8") 1)
    ("divider-valid" ("core" . "div_valid") 1)
    ("divider-valid-shadow-1" ("core" "divider" . "n1675_9") 1)
    ("divider-valid-shadow-2" ("core" "divider" . "response_valid_o_5") 1)
    ("divider-fault" ("core" . "div_fault") 1)
    ("divider-fault-shadow-1" ("core" "divider" . "n1337_12") 1)
    ("divider-fault-shadow-2" ("core" "divider" . "response_fault_o_4") 1)
    ("clear-skew" "n216_7" 1)
    ("rx-edge" ("rx" . "n160_9") 1)
    ("rx-supply" ("rx" . "VCC") 1)
    ("service-static-data" "n6_6" 1)
    ("divider-iteration" ("core" "divider" . "iteration_q") 6)
    ("root-iteration" ("core" "root" . "iteration_q") 5)))

(defconst *s14-cursor-slow-control-input-masks*
  (s14-cursor-merge-mask-lists
    (s14-public-width-masks '(("divider-iteration" ("core" "divider" . "iteration_q") 6)
                              ("root-iteration" ("core" "root" . "iteration_q") 5)
                              ("divider-zero" ("core" "divider" . "divide_by_zero_q") 1)))
    *s14-native-cursor-non-exp-mask*))

(defund s14-cursor-slow-control-inputs-known (env)
  (svex-env-boolmasks-ok env *s14-cursor-slow-control-input-masks*))

(local
 (defthmd s14-iterative-low-word-keeps-its-physical-mask
   (implies (and (natp width) (integerp (4vec-concat width value 0)))
     (4vec-boolmaskp value (logmask width)))
   :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
               (logmask))))))

(local
 (defthmd s14-iterative-register-low-word-form
   (implies (member-equal width '(1 5 6))
     (equal (svex-eval (s14-public-limit-term width word) env)
            (4vec-concat width (svex-eval word env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))

(defun s14-cursor-slow-status-proof (row name)
  (declare (xargs :mode :program))
  (b* (((list & path width) row)
       (word (s14-public-limit-term width (s14-public-register-form path)))
       (check-width (if (equal width 1) 1 10))
       (test (s14-public-unsigned-check check-width word))
       (proof (s14-public-proof-for-difference
                (s14-public-bit-difference test -1) *s14-cursor-slow-control-input-masks*)))
    `(local (defthmd ,name
       (implies (and (bitp rst) (bitp rx)
                     (s14-cursor-slow-control-inputs-known (s14-public-native-base rst rx prior)))
         (4vec-boolmaskp (svex-env-lookup (s14-public-register-key ',path)
                                         (s14-public-native-high prior rst rx))
                         ,(logmask width)))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                  (lhs ',test) (rhs -1) (masks *s14-cursor-slow-control-input-masks*)
                  (proof ',proof) (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
                  (term ',word) (w ,check-width) (env (s14-public-native-base rst rx prior)))
               (:instance s14-iterative-register-low-word-form (width ,width)
                  (word (s14-public-register-form ',path))
                  (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-fitted-register-on-the-real-rising-edge (name ',path))
               (:instance s14-iterative-low-word-keeps-its-physical-mask (width ,width)
                  (value (svex-env-lookup (s14-public-register-key ',path)
                                         (s14-public-native-high prior rst rx)))))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
                 (:e s14-public-register-form) (:e s14-public-limit-term) (:e s14-public-unsigned-check)
                 (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                 (:e svex-kind) (:e svex-quote->val) (:e member-equal) (:e logmask) (:e natp)
                 svex-eval-of-quoted unsigned-byte-p integer-range-p)
               (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))))

(defun s14-cursor-slow-status-leaves (rows n)
  (declare (xargs :mode :program))
  (if (endp rows) (mv nil nil)
    (b* ((name (acl2::packn-pos (list 's14-cursor-slow-status-word- n) 's14-cursor-slow-status-leaves))
         ((mv names events) (s14-cursor-slow-status-leaves (cdr rows) (1+ n))))
      (mv (cons name names)
          (cons `(make-event (value (s14-cursor-slow-status-proof ',(car rows) ',name)))
                events)))))

(make-event
 (mv-let (names events) (s14-cursor-slow-status-leaves *s14-cursor-slow-status-fields* 0)
   (value
    (cons 'progn
      (append events
        (list
         `(defthmd s14-native-iterative-status-and-counters-stay-known
            (implies (and (bitp rst) (bitp rx)
                          (s14-cursor-slow-control-inputs-known (s14-public-native-base rst rx prior)))
              (svex-env-check-boolmasks (s14-public-width-masks *s14-cursor-slow-status-fields*)
                                       (s14-public-native-high prior rst rx)))
            :hints (("Goal" :use ,names
              :in-theory (union-theories '((:e s14-public-width-masks) (:e s14-public-register-key)
                       svex-env-check-boolmasks (:e svar-p) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                     (theory 'minimal-theory))
              :do-not '(preprocess) :do-not-induct t)))))))))
