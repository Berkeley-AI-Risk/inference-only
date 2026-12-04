; Compare the physical PC102 operand sample with the checked age-two intake.
(in-package "SV")

(include-book "native-winner-selection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-sources" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-issue-low-projection-is-the-native-half-clock
   (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
          (svex-eval (s14-winner-prerise-pin-term name) (s14-public-native-base rst rx prior)))
   :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
     :in-theory (union-theories '(s14-native-half-clock s14-public-native-base s14-public-base-env
          s14-winner-prerise-pin-term svex-env-lookup-of-svex-alist-eval
          svex-rewrite-top-correct svex-eval-of-svex-compose svex-alist-eval svex-eval-of-quoted
          (:e svex-quote) (:e svex-kind) (:e svex-quote->val) (:e svar-p)
          (:e svex-alist-eval) (:e svex-eval) binary-append car-cons cdr-cons mv-nth
          (:e mv-nth) (:e zp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-bus-projection-is-the-native-half-clock
   (equal (s14-winner-sampled-bus pins (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
          (svex-eval (s14-winner-prerise-bits-term pins) (s14-public-native-base rst rx prior)))
   :hints (("Goal" :induct (len pins)
     :in-theory (e/d (s14-winner-sampled-bus s14-winner-prerise-bits-term
                     s14-issue-low-projection-is-the-native-half-clock
                     svex-eval svexlist-eval svex-apply)
                    (4vec-concat s14-native-half-clock s14-public-native-base
                     s14-winner-prerise-pin-term svex-env-lookup))))))

(local
 (defthmd s14-issue-native-words-are-the-literal-pre-edge-buses
   (equal (s14-winner-native-issue-words prior rst rx)
          (svexlist-eval (s14-winner-fetched-word-terms) (s14-public-native-base rst rx prior)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-winner-native-issue-words
           s14-issue-bus-projection-is-the-native-half-clock s14-winner-fetched-word-terms
           svexlist-eval car-cons cdr-cons (:e consp) (:e svexlist-eval))
       (theory 'minimal-theory))))))

(defund s14-arithmetic-winner-issue-word-terms ()
  (list (s14-arithmetic-source-word "logit")
        (s14-arithmetic-source-word "best")
        (s14-arithmetic-source-word "i")
        (svex-call 'concat (list 9 (s14-arithmetic-source-word "winner") 0))))

(local
 (defthmd s14-physical-and-packed-winner-operands-use-the-same-fitted-contacts
   (equal (svexlist-rewrite-top (s14-winner-fetched-word-terms))
          (svexlist-rewrite-top (s14-arithmetic-winner-issue-word-terms)))
   :hints (("Goal"
     :in-theory (union-theories '((:e s14-winner-fetched-word-terms)
          (:e s14-arithmetic-winner-issue-word-terms) (:e svexlist-rewrite-top) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-physical-winner-operands-are-the-age-two-intake-contacts
  (let ((env (s14-public-native-base rst rx prior)))
    (equal (s14-winner-native-issue-words prior rst rx)
           (svexlist-eval (s14-arithmetic-winner-issue-word-terms) env)))
  :hints (("Goal"
    :use (s14-issue-native-words-are-the-literal-pre-edge-buses
          s14-physical-and-packed-winner-operands-use-the-same-fitted-contacts
          (:instance svexlist-rewrite-top-correct (x (s14-winner-fetched-word-terms)) (verbosep nil)
            (env (s14-public-native-base rst rx prior)))
          (:instance svexlist-rewrite-top-correct (x (s14-arithmetic-winner-issue-word-terms)) (verbosep nil)
            (env (s14-public-native-base rst rx prior))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
