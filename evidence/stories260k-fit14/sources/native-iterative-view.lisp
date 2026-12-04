(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s14-native-iterative-limit-evaluates-to-the-low-width
 (implies (member-equal width '(1 5 6 23 45 46 63 64))
   (equal (svex-eval (s14-public-limit-term width rhs) env)
          (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term member-equal svex-eval svexlist-eval svex-apply)))))

(local (defthm s14-native-iterative-var-evaluation
 (equal (svex-eval (svex-var path) env) (svex-env-lookup path env))
 :hints (("Goal" :in-theory (enable svex-eval)))))

(defthmd s14-fitted-iterative-register-word-is-read-from-the-actual-successor
 (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 5 6 23 45 46 63 64)))
   (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx))
          (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))))
 :hints (("Goal"
  :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
  :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term
     s14-native-iterative-limit-evaluates-to-the-low-width s14-native-iterative-var-evaluation)
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
