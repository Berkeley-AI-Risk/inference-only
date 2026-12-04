; Track the winner publication window along the actual V2 observer history.
(in-package "SV")

(include-book "native-joint-terminal-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fault-effect-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "native-joint-terminal-effect-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-original-final-winner-issue-data-p (pins rom prior ref)
  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0))
    (s14-final-winner-issue-operands-match prior pins rom ref)))

(defthmd s14-joined-service-clock-extends-the-terminal-window-from-the-final-issued-operands
  (let* ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-service-numerical-clock-inputs pins rom prior ref)
                  (s14-original-final-winner-issue-data-p pins rom prior ref)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view next))
        (s14-terminal-window-witness-next pins edge prior ref witness) rom next next-ref)))
  :hints (("Goal"
    :use (s14-one-service-clock-extends-the-reached-terminal-window
          s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
          (:instance acl2::m5ds-phase-run-has-old-busy
            (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-terminal-history-clock-inputs-p
          s14-original-final-winner-issue-data-p s14-joint-public-and-storage-alignment
          s14-service-numerical-clock-inputs m5ds-running-storage-and-health
          m5d-rkv-healthy-clock (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-effect-input-history-with-proved-launch-and-terminal-winner-p
    (history prior ghost edge rom ref)
  (if (endp history)
      t
    (b* ((pins (car history))
         ((mv next pre post) (s14-native-observed-rise prior pins))
         ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
      (and (s14-joined-clock-data-without-terminal-winner-p pins rom prior ref)
           (s14-original-final-winner-issue-data-p pins rom prior ref)
           (s14-aligned-v2-payloads-except-established-retirement-p pins prior ghost rom ref)
           (s14-effect-input-history-with-proved-launch-and-terminal-winner-p
             (cdr history) next next-ghost (1+ edge) rom
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defun s14-joined-terminal-effect-induct
     (bank history prior ghost edge rom phase ref marks defined witness)
   (if (endp history)
       (list prior ghost phase ref marks defined witness)
     (b* ((pins (car history))
          ((mv next pre post) (s14-native-observed-rise prior pins))
          ((mv & next-ghost) (s14-physical-record pre post edge ghost))
          (next-phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
          (next-ref (acl2::m5ds-next pins edge rom ref))
          (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
          (next-defined (s14-scratch-service-defined-next bank pins rom ref defined))
          (next-witness (s14-terminal-window-witness-next pins edge prior ref witness)))
       (s14-joined-terminal-effect-induct bank (cdr history) next next-ghost (1+ edge) rom
         next-phase next-ref next-marks next-defined next-witness)))))

(local
 (defthmd s14-joined-clock-witness-restores-the-literal-phase-data
   (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                 (s14-joined-clock-data-without-terminal-winner-p pins rom prior ref)
                 (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                   witness rom prior ref)
                 (s14-aligned-v2-payloads-except-established-retirement-p pins prior ghost rom ref))
     (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref))
   :hints (("Goal"
     :use (s14-full-cursor-status-covers-the-terminal-clock-non-exp-mask
           s14-terminal-window-restores-the-exact-v2-phase-payloads)
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
           s14-joined-clock-data-without-terminal-winner-p (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joined-history-derives-the-terminal-winner-from-the-live-issue-and-intervening-clocks
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (equal (s14-core-delayed-fault prior) 0)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref)
                (s14-effect-input-history-with-proved-launch-and-terminal-winner-p
                  history prior ghost edge rom ref))
    (s14-effect-input-history-with-proved-launch-fault-p history prior ghost edge rom ref))
  :hints (("Goal"
    :induct (s14-joined-terminal-effect-induct
              bank history prior ghost edge rom phase ref marks defined witness)
    :in-theory (union-theories '(s14-joined-terminal-effect-induct
          (:induction s14-joined-terminal-effect-induct)
          s14-effect-input-history-with-proved-launch-and-terminal-winner-p
          s14-effect-input-history-with-proved-launch-fault-p endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
             (sample (car history)))
          (:instance s14-joined-clock-with-terminal-witness-supplies-the-established-data-obligations
             (pins (car history)))
          (:instance s14-joined-clock-witness-restores-the-literal-phase-data
             (pins (car history)))
          (:instance s14-joined-clock-with-proved-old-fault-supplies-the-clock-obligations
             (pins (car history)))
          (:instance s14-a-joined-original-service-step-keeps-zero-physical-core-fault
             (pins (car history)))
          (:instance s14-one-original-service-clock-preserves-the-joined-fitted-invariant
             (pins (car history)))
          (:instance s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
             (pins (car history)))
          (:instance s14-joined-service-clock-extends-the-terminal-window-from-the-final-issued-operands
             (pins (car history))))
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-effect-input-history-with-proved-launch-and-terminal-winner-p
          s14-effect-input-history-with-proved-launch-fault-p endp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-exact-v2-record-statement-powers-up-with-a-derived-terminal-winner
  (b* ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
       (initial (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom))
       (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (s14-effect-input-history-with-proved-launch-and-terminal-winner-p
               history after nil 1 rom initial)
      (and (consp records)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom initial))))
  :hints (("Goal"
    :use (s14-compulsory-reset-clears-the-core-fault-from-arbitrary-powerup
          (:instance s14-physical-reset-clears-the-terminal-window-rank
             (prior (s14-native-cold powerup)) (rx 1))
          (:instance s14-compulsory-reset-establishes-the-joined-fitted-service-invariant
            (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-joined-history-derives-the-terminal-winner-from-the-live-issue-and-intervening-clocks
            (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (ghost nil) (edge 1) (phase nil) (ref (acl2::tp-reset))
            (marks nil) (defined nil) (witness nil))
          s14-exact-v2-record-statement-powers-up-with-proved-step-launch-fault)
    :in-theory (union-theories '(s14-terminal-window-witness-p posp
          (:e assoc-equal) (:e natp) (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
