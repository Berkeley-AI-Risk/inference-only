(in-package "SV")
(include-book "routed-command-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-fetch-width-projection
 (implies (member-equal width '(1 3 7 8 9))
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-fetch-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5ds-fetch-old-cursor-field
 (implies (member-equal (caddr row) '(1 3 7 8 9))
  (equal (svex-eval (s14-public-previous-term row) prior) (m5d-kv-entry-count (cadr row) (caddr row) prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-previous-term m5ds-fetch-width-projection m5ds-fetch-svar-projection m5d-kv-entry-count) (theory 'minimal-theory))))))
(defthmd m5ds-pc0-gate-and-tape-position-are-the-original-five-busy-cursor-registers
 (let ((s (m5d-vg-cursor-view prior)))
  (and (equal (m5d-tap-active-operation nil prior rx)
       (and (m5d-vg-uncancelled prior rx) (equal (car s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) 0) (equal (nth 3 s) 0)))
       (equal (nth 8 s) (m5d-kv-entry-count "tape_addr" 7 prior))))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-active-operation m5ds-clear-contact-is-the-physical-permit
      m5d-vg-cursor-view s14-public-read-fields m5ds-fetch-old-cursor-field nth (:e endp) (:e cdr) (:e car)
      (:e member-equal) car-cons cdr-cons (:e zp) (:e binary-+) (:e s14-public-read-fields)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-integer-seven-bit-projection-types-the-source-mask
 (implies (integerp (4vec-concat 7 x 0)) (4vec-boolmaskp x 127))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-boolmaskp 4vec 4vec->upper 4vec->lower))
     (bitops::logbitp-reasoning))))
(local (defthmd m5ds-tape-read-pointer-is-typed
 (implies (integerp (m5d-kv-entry-count "tape_addr" 7 prior))
  (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (list (cons (s14-public-register-key "tape_addr") 127))))
 :hints (("Goal" :use ((:instance m5d-kv-raw-previous-state-is-the-actual-delayed-register (name "tape_addr"))
      (:instance svex-env-check-boolmasks-correct
      (env (s14-public-native-base 1 rx prior)) (boolmasks (list (cons (s14-public-register-key "tape_addr") 127))))
      (:instance m5ds-integer-seven-bit-projection-types-the-source-mask (x (svex-env-lookup (s14-public-register-key "tape_addr") prior))))
    :in-theory (union-theories '(svex-env-check-boolmasks m5d-kv-entry-count m5d-kv-raw-previous-state-is-the-actual-delayed-register
      (:e s14-public-register-key) (:e svar-p) (:e svar-boolmasks-p) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd m5ds-public-controller-and-the-old-cursor-position-type-every-real-tape-fetch-contact
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (integerp (nth 8 (m5d-vg-cursor-view prior))))
          (m5d-tap-direct-read-typed prior rx))
 :hints (("Goal" :use (m5ds-pc0-gate-and-tape-position-are-the-original-five-busy-cursor-registers m5ds-tape-read-pointer-is-typed
       (:instance m5ds-covered-native-mask-follows-from-the-old-service-state (need (m5d-tap-released-mask nil))))
    :expand ((:free (env) (m5d-tap-known-lanes :ra 0 env)) (:free (env) (m5d-tap-known-lanes :ra 1 env)) (:free (env) (m5d-tap-known-lanes :ra 2 env)) (:free (env) (m5d-tap-known-lanes :ra 3 env)) (:free (env) (m5d-tap-known-lanes :ra 4 env)) (:free (env) (m5d-tap-known-lanes :ra 5 env)) (:free (env) (m5d-tap-known-lanes :ra 6 env)) (:free (env) (m5d-tap-known-lanes :ra 7 env)) (:free (env) (m5d-tap-known-lanes :ra 8 env)) (:free (env) (m5d-tap-known-lanes :ra 9 env)))
    :in-theory (union-theories '(m5d-tap-direct-read-typed m5d-tap-known-lanes m5d-tap-known-port (:e m5ds-masks-covered)
        (:e svar-boolmasks-p) (:e m5d-tap-port-mask) (:e m5d-tap-released-mask) (:e s14-public-register-key) (:e zp)
        (:e binary-+) (:e cons)) (theory 'minimal-theory)) :do-not-induct t)))
