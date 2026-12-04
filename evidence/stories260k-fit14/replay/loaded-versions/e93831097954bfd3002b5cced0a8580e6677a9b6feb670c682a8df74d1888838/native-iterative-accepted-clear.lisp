(in-package "SV")
(include-book "native-iterative-readiness" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-clear-permit" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

; The original parser's accepted CLEAR branch drives its permit low.
(defthmd s14-accepted-source-clear-restores-the-fitted-iterative-controls
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx)
                  (svex-env-boolmasks-ok env *s14-public-parser-masks*)
                  (s14-cursor-slow-control-inputs-known env)
                  (equal (svex-eval (s14-source-clear-permit-before) env) 0))
      (and (equal (s14-fitted-slow-control-view nil next) '(0 0 0))
           (equal (s14-fitted-slow-control-view t next) '(0 0 0))
           (s14-divider-status-fault-free-p next)
           (s14-iterative-registers-known next)
           (svex-env-check-boolmasks *s14-iterative-cursor-successor-masks* next))))
  :hints (("Goal"
    :use ((:instance s14-actual-native-permit-follows-the-source-clear-parser (rst 1))
          s14-actual-clear-permit-cancels-the-two-engines-and-clears-their-masks)
    :in-theory (union-theories '(s14-public-real-permit s14-public-native-pre
       s14-native-observed-rise s14-half-clock-has-pair-shape
       acl2::mv-nth (:e acl2::mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
