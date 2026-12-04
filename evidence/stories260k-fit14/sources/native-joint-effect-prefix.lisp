; Carry the joined numerical and storage state along the actual physical
; observer's history, including its retained FETCH addresses and owner.
(in-package "SV")

(include-book "native-joint-effect-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-joined-effect-input-history-p (history prior ghost edge rom ref)
  (if (endp history)
      t
    (b* ((pins (car history))
         ((mv next pre post) (s14-native-observed-rise prior pins))
         ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
      (and (s14-joined-service-clock-obligations-p pins rom prior ref)
           (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref)
           (s14-joined-effect-input-history-p (cdr history) next next-ghost (1+ edge)
             rom (acl2::m5ds-next pins edge rom ref))))))

(local
 (defun s14-joined-effect-invariant-induct (bank history prior ghost edge rom phase ref marks defined)
   (if (endp history)
       (list prior ghost phase ref marks defined)
     (b* ((pins (car history))
          ((mv next pre post) (s14-native-observed-rise prior pins))
          ((mv & next-ghost) (s14-physical-record pre post edge ghost))
          (next-phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
          (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
          (next-defined (s14-scratch-service-defined-next bank pins rom ref defined)))
       (s14-joined-effect-invariant-induct bank (cdr history) next next-ghost (1+ edge) rom
         next-phase (acl2::m5ds-next pins edge rom ref) next-marks next-defined)))))

(defthmd s14-joined-fitted-prefix-inputs-supply-literal-v2-effect-readiness
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (s14-joined-effect-input-history-p history prior ghost edge rom ref))
    (s14-effect-history-ready history prior ghost edge rom ref))
  :hints (("Goal"
    :induct (s14-joined-effect-invariant-induct bank history prior ghost edge rom phase ref marks defined)
    :in-theory (union-theories '(s14-joined-effect-invariant-induct
           (:induction s14-joined-effect-invariant-induct) s14-joined-effect-input-history-p
           s14-effect-history-ready endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
             (sample (car history)))
          (:instance s14-joined-fitted-clock-and-its-selected-payloads-supply-v2-readiness
             (pins (car history)))
          (:instance s14-one-original-service-clock-preserves-the-joined-fitted-invariant
             (pins (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joined-effect-conditions-give-the-approved-v2-conclusion-from-powerup
  (b* ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
       (initial (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom))
       (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (s14-joined-effect-input-history-p history after nil 1 rom initial)
      (and (consp records)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom initial))))
  :hints (("Goal"
    :use ((:instance s14-compulsory-reset-establishes-the-joined-fitted-service-invariant
            (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-joined-fitted-prefix-inputs-supply-literal-v2-effect-readiness
            (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (ghost nil) (edge 1) (phase nil) (ref (acl2::tp-reset))
            (marks nil) (defined nil))
          s14-effect-ready-board-satisfies-the-approved-v2-record-statement)
    :in-theory (union-theories '((:e assoc-equal) (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
