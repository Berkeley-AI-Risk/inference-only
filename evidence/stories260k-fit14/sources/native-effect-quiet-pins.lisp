(in-package "SV")
(include-book "native-effect-idle-issue-gates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-uart-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-present-certificate-is-valid
 (implies (and (s14-effect-all-native-issue-certificates-p proofs slow)
               (member-equal wire (strip-cars proofs)))
     (s14-snapshot-verified-proof (s14-public-bit-difference (s14-effect-gated-engine-probe wire slow) 0)
        *s14-fitted-completion-inputs* (cdr (assoc-equal wire proofs))))
 :hints (("Goal" :induct (len proofs) :in-theory (union-theories '(s14-effect-all-native-issue-certificates-p
       (:induction len) strip-cars member-equal assoc-equal endp car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd s14-effect-certified-gate-is-measured-low
 (implies (and (s14-effect-all-native-issue-certificates-p proofs slow) (member-equal wire (strip-cars proofs))
        (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*))
     (equal (svex-eval (s14-effect-gated-engine-probe wire slow) env) 0))
 :hints (("Goal" :use (s14-effect-present-certificate-is-valid
       (:instance s14-public-verified-outputs-agree (lhs (s14-effect-gated-engine-probe wire slow)) (rhs 0)
               (proof (cdr (assoc-equal wire proofs))) (masks *s14-fitted-completion-inputs*)))
    :in-theory (union-theories '(svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e svar-boolmasks-p))
                   (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd s14-effect-selected-low-or-high-probe
 (implies (bitp (svex-eval term env))
   (equal (svex-eval (svex-call '? (list term yes no)) env)
          (if (eql (svex-eval term env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))
(defun s14-effect-pre-probes-listed (xs)
 (if (endp xs) t (and (svex-lookup (car xs) (cadr (s14-machine-tables))) (s14-effect-pre-probes-listed (cdr xs)))))
(local (defthmd s14-effect-listed-pre-key-is-in-the-model
 (implies (and (member-equal wire xs) (s14-effect-pre-probes-listed xs))
          (svex-lookup wire (cadr (s14-machine-tables))))
 :hints (("Goal" :induct (len xs) :in-theory (union-theories '((:induction len) s14-effect-pre-probes-listed member-equal endp)
                     (theory 'minimal-theory))))))
(local (defthmd s14-effect-primitive-read-is-from-the-before-rising-environment
 (implies (and (member-equal wire *s14-effect-engine-pre-probes*)
               (s14-effect-physical-engine-stopped prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
     (equal (svex-env-lookup wire (s14-public-native-pre prior rst rx)) 0))
 :hints (("Goal" :use ((:instance s14-effect-certified-gate-is-measured-low
        (proofs *s14-effect-pre-issue-certificates*) (slow nil) (env (s14-public-native-base rst rx prior)))
       s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit
       s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
       (:instance s14-effect-listed-pre-key-is-in-the-model (xs *s14-effect-engine-pre-probes*)))
    :in-theory (union-theories '(s14-effect-gated-engine-probe s14-fitted-owner-inputs-known
          s14-effect-selected-low-or-high-probe (:e s14-effect-all-native-issue-certificates-p)
          (:e strip-cars) (:e s14-effect-pre-probes-listed) (:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-sampled-pre-reads-from-a-native-environment
 (svex-env-p (s14-public-native-pre prior rst rx))
 :hints (("Goal" :use ((:instance s14-native-half-returns-environments
                                (level 0) (postp nil)))
    :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
                             mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-arbitrary-known-string-probe-sample
 (implies (and (stringp wire) (svex-env-p snapshot) (bitp (svex-env-lookup wire snapshot)))
          (equal (s14-probe-bit wire snapshot) (svex-env-lookup wire snapshot)))
 :hints (("Goal" :use (s14-reset-contact-is-real-probe-when-known)
    :in-theory (union-theories '(s14-reset-contact bitp) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-primitive-probe-is-low-in-parked-conditions
 (implies (and (stringp wire) (member-equal wire *s14-effect-engine-pre-probes*)
               (s14-effect-physical-engine-stopped prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
     (equal (s14-probe-bit wire (s14-public-native-pre prior rst rx)) 0))
 :hints (("Goal" :use (s14-effect-primitive-read-is-from-the-before-rising-environment
       s14-effect-sampled-pre-reads-from-a-native-environment
       (:instance s14-effect-arbitrary-known-string-probe-sample (snapshot (s14-public-native-pre prior rst rx))))
    :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-effect-fitted-parked-circuit-suppresses-each-listed-primitive-issue-alias
 (implies (and (string-listp wires) (subsetp-equal wires *s14-effect-engine-pre-probes*)
               (s14-effect-physical-engine-stopped prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
     (s14-probes-are wires 0 (s14-public-native-pre prior rst rx)))
 :hints (("Goal" :induct (len wires)
    :in-theory (union-theories '((:induction len) s14-probes-are string-listp subsetp-equal endp
          s14-effect-primitive-probe-is-low-in-parked-conditions) (theory 'minimal-theory)))))

(defthmd s14-effect-slow-unit-cannot-issue-from-a-known-idle-old-bit
 (implies (and (bitp rst) (bitp rx) (member-equal wire *s14-effect-engine-slow-probes*)
               (svex-lookup wire (cadr (s14-machine-tables))) (svex-lookup wire (caddr (s14-machine-tables)))
               (eql (svex-env-lookup wire (s14-public-native-pre prior rst rx)) 0)
               (s14-effect-physical-engine-stopped prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
     (equal (svex-env-lookup wire (s14-public-native-post prior rst rx)) 0))
 :hints (("Goal" :use ((:instance s14-effect-certified-gate-is-measured-low
        (proofs *s14-effect-slow-issue-certificates*) (slow t) (env (s14-public-native-base rst rx prior)))
       s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit
       s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation s14-effect-real-post-contact-from-the-true-rising-clock)
    :in-theory (union-theories '(s14-effect-gated-engine-probe s14-fitted-owner-inputs-known
       s14-effect-selected-low-or-high-probe s14-public-bit-difference-means-unequal
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
       (:e s14-effect-all-native-issue-certificates-p) (:e strip-cars) (:e bitp)) (theory 'minimal-theory))
       :do-not-induct t)))
