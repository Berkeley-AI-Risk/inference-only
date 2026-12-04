(in-package "SV")
(include-book "native-product-clock-refutations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-native-product-physical-fields-follow-the-routed-stage-on-the-real-clock
  (let* ((env (s14-public-native-base 1 rx prior))
         (terms (s14-native-product-phase-terms pc age))
         (word (svex-env-lookup (s14-public-register-key (cadr field))
                               (s14-public-native-high prior 1 rx))))
    (implies (and (bitp rx) (natp (caddr field)) (assoc-equal field terms)
                  (member-equal (cons pc age) (s14-native-product-clock-pairs *s14-native-product-clock-sites*))
                  (equal (svex-eval (s14-native-product-phase-guard pc age) env) 1))
      (equal (4vec-concat (caddr field) word 0)
             (svex-eval (cdr (assoc-equal field terms)) env))))
  :hints (("Goal"
    :use ((:instance s14-native-product-fitted-clock-miter-is-zero (env (s14-public-native-base 1 rx prior)))
          (:instance s14-arithmetic-no-difference-names-every-physical-field
                     (fields (s14-native-product-phase-terms pc age))
                     (env (s14-public-native-base 1 rx prior)))
          s14-arithmetic-evaluated-risen-word-is-the-real-delayed-field)
    :in-theory (union-theories '(s14-native-product-phase-miter s14-arithmetic-eval-case-select (:e bitp))
                   (theory 'minimal-theory))
    :do-not-induct t)))
