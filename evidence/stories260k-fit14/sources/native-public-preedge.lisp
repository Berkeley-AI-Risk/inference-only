(in-package "SV")
(include-book "native-public-owner-cuts" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-public-native-pre (prior rst rx)
 (b* (((mv & pre &) (s14-native-observed-rise prior (list rst rx)))) pre))
(local (defthmd s14-low-clock-constant-overrides-previous-clock
 (equal (svex-eval (svex-rewrite-top (svex-compose rhs '(("core_clk" . 0)))) env)
        (svex-eval rhs (cons '("core_clk" . 0) env)))
 :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval) :do-not-induct t))))
(defthmd s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
 (implies (svex-lookup wire (cadr (s14-machine-tables)))
  (equal (svex-env-lookup wire (s14-public-native-pre prior rst rx))
         (svex-eval (s14-public-pre-contact wire) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
    s14-native-half-clock s14-public-pre-contact s14-public-native-base s14-public-base-env
    s14-low-clock-constant-overrides-previous-clock svex-env-lookup-of-svex-alist-eval
    mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defund s14-public-real-permit (prior rst rx)
 (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior rst rx)))
(local (defthmd s14-physical-clear-is-inverted-one-bit-permit
 (equal (svex-eval (s14-public-real-front-control :clear) env)
   (4vec-concat 1 (4vec-bitnot (svex-eval (s14-public-pre-contact "chip/service/n216_7") env)) 0))
 :hints (("Goal" :in-theory (e/d (s14-public-real-front-control s14-public-limit-term svex-eval svexlist-eval svex-apply)
         (s14-public-pre-contact)) :do-not-induct t))))
(defthmd s14-fitted-clear-permit-is-the-inverse-public-clear-every-edge
 (implies (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-fitted-completion-inputs*)
  (equal (4vec-concat 1 (4vec-bitnot (s14-public-real-permit prior rst rx)) 0)
         (svex-eval (s14-public-front-control-term "clear") (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
              (wire "chip/service/n216_7"))
        (:instance s14-native-clear-iff-decoded-public-clear (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(s14-public-real-permit s14-public-front-pair
      s14-physical-clear-is-inverted-one-bit-permit (:e member-eq) (:e member-equal)
      (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
