; Qualify legal nonrunning clocks in the common literal pin induction.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-prefix-has-the-control-premises-for-a-nonrunning-clock
   (b* (((list prior & & phase ref & & & & & &) prefix))
     (implies (s14-v2-prefix-state-p bank probe rom tape prefix)
       (and (s14-joint-public-and-storage-alignment rom prior phase ref)
            (acl2::m5ds-exclusive-reference-owner-p ref)
            (s14-native-non-exp-cursor-status-state-known prior)
            (equal (s14-core-delayed-fault prior) 0))))
   :hints (("Goal"
     :use ((:instance s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
              (prior (car prefix))))
     :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
           s14-joint-defined-scratch-p s14-joined-arithmetic-state-p)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-legal-nonrunning-clocks-satisfy-the-common-data-conditions
  (let ((ref (car (cddddr prefix))))
    (implies (and (equal pins (list (car pins) (cadr pins))) (bitp (car pins)) (bitp (cadr pins))
                  (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (s14-v2-prefix-selected-clock-data-p pins rom prefix)))
  :hints (("Goal"
    :use (s14-v2-prefix-has-the-control-premises-for-a-nonrunning-clock
          (:instance s14-legal-nonrunning-pins-supply-the-selected-arithmetic-premises
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (marks (cadr (cddddr prefix))) (past (caddr (cddddr (cddddr prefix))))
             (intake (let ((fetch (car (cddddr (cddddr prefix)))))
                       (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch)))))))
    :in-theory (union-theories '(s14-v2-prefix-selected-clock-data-p
          s14-original-final-winner-issue-data-p s14-aligned-v2-payloads-except-established-retirement-p
          s14-aligned-v2-phase-payloads-p (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
