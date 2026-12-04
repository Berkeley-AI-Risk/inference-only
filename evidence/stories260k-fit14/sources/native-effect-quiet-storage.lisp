(in-package "SV")
(include-book "native-effect-idle-issue-gates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-sampled-mask" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(assert-event (equal (nth 3 (nth 46 acl2::*s14-native-event-lanes*)) "chip/service/n135_3"))
(defund s14-effect-sole-tape-write-mask ()
 (svex-call '? (list (s14-public-bit-difference (s14-public-pre-contact "chip/service/n135_3") 0)
                    (ash 1 93) 0)))
(defund s14-effect-quiet-storage-selected ()
 (svex-call '? (list (s14-effect-idle-or-clear-term) (s14-snapshot-fitted-strobe-expression) (s14-effect-sole-tape-write-mask))))
(make-event
 (b* ((lhs (s14-effect-quiet-storage-selected)) (rhs (s14-effect-sole-tape-write-mask))
      (receipt (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-effect-all-ninety-four-physical-strobes-are-suppressed-except-tape-write
    (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
      (equal (svex-eval (s14-effect-quiet-storage-selected) env) (svex-eval (s14-effect-sole-tape-write-mask) env)))
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (s14-effect-quiet-storage-selected))
         (rhs (s14-effect-sole-tape-write-mask)) (proof ',receipt) (masks *s14-fitted-completion-inputs*)))
        :in-theory (union-theories '((:e s14-effect-quiet-storage-selected) (:e s14-effect-sole-tape-write-mask)
            (:e s14-public-bit-difference) (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
           (theory 'minimal-theory)) :do-not-induct t))))))
(local (defthmd s14-effect-storage-conditional-picks-its-measured-operand
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (svex-call '? (list test yes no)) env)
          (if (eql (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))
(local (defthmd s14-effect-storage-and-uart-use-one-native-environment
 (equal (s14-snapshot-state-env prior rst rx) (s14-public-native-base rst rx prior))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-state-env s14-public-native-base s14-public-base-env) (theory 'minimal-theory))))))
(local (defthmd s14-effect-low-snapshot-is-the-actual-pre-environment
 (equal (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) (s14-public-native-pre prior rst rx))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
            s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
           (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-effect-observer-sees-only-the-actual-tape-enable-on-idle-or-clear
 (let* ((pre (s14-public-native-pre prior rst rx)) (base (s14-public-native-base rst rx prior)))
   (implies (and (s14-effect-physical-engine-stopped prior rst rx)
                 (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*))
      (equal (s14-sampled-storage-strobes (s14-native-strobe-catalog) pre)
       (if (equal (svex-env-lookup "chip/service/n135_3" pre) 0) 0 (ash 1 93)))))
 :hints (("Goal" :use (s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state
          s14-effect-low-snapshot-is-the-actual-pre-environment
          s14-effect-actual-idle-or-clear-selects-every-engine-clock-inhibit
          (:instance s14-effect-all-ninety-four-physical-strobes-are-suppressed-except-tape-write
              (env (s14-public-native-base rst rx prior)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n135_3")))
    :in-theory (union-theories '(s14-effect-quiet-storage-selected s14-effect-sole-tape-write-mask
     s14-effect-storage-conditional-picks-its-measured-operand s14-public-bit-difference-means-unequal
     s14-effect-storage-and-uart-use-one-native-environment svex-eval-of-quoted
     (:e s14-machine-tables) (:e svex-lookup) (:e svex-kind) (:e svex-quote->val)
     (:e s14-snapshot-classify-strobes) (:e car) (:e cdr) (:e ash) (:e bitp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
