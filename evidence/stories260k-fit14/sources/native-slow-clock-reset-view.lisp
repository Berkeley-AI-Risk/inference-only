(in-package "SV")
(include-book "native-slow-clock-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-cursor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-iterative-zero-offset-slice-is-the-low-part-of-the-same-word
  (implies (member-equal (caddr row) '(1 5 6))
    (equal (svex-eval (s14-public-previous-term row) prior)
           (s14-native-state-slice (cadr row) (caddr row) 0 prior)))
  :hints (("Goal"
    :in-theory (enable s14-public-previous-term s14-public-limit-term s14-native-state-slice
                  svex-eval svexlist-eval svex-apply s14-public-register-key
                  4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 2vec)
    :do-not-induct t))))

(local
 (defthmd s14-iterative-reset-selects-the-three-proven-registers
  (implies (booleanp rootp)
    (equal (s14-fitted-slow-control-view rootp regs)
           (take 3 (nthcdr (if rootp 13 10)
                           (s14-select-native-state *s14-fitted-engine-reset-fields* regs)))))
  :hints (("Goal" :cases ((equal rootp nil))
    :in-theory (union-theories '(booleanp s14-fitted-slow-control-view
                    s14-iterative-zero-offset-slice-is-the-low-part-of-the-same-word
                    s14-select-native-state (:e s14-slow-projected-control-rows)
                    (:e car) (:e cdr) (:e member-equal) (:e endp) (:e nfix) (:e zp) (:e binary-+)
                    take nthcdr car-cons cdr-cons)
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-iterative-controls-are-zero-after-every-asserted-reset
 (implies (and (booleanp rootp) (bitp rx))
     (equal (s14-fitted-slow-control-view rootp (s14-public-native-high prior 0 rx)) '(0 0 0)))
 :hints (("Goal"
    :use (s14-fitted-cursor-and-iterative-engines-are-idle-after-reset
         (:instance s14-iterative-reset-selects-the-three-proven-registers
                    (regs (s14-public-native-high prior 0 rx))))
    :cases ((equal rootp nil))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high booleanp
               (:e take) (:e nthcdr) (:e car) (:e cdr) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
