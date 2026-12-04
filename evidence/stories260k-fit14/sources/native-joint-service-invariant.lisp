; One reset and clock induction for public UART, ordinary scratch, K/V bank
; selectors, fitted cursor/EXP typing, and exclusive original service ownership.
(in-package "SV")

(include-book "native-joint-running-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-from-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-typing" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-effects" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-joined-service-invariant-p (bank probe rom tape prior phase ref marks defined)
  (and (s14-joint-defined-scratch-p bank probe rom tape prior phase ref marks defined)
       (acl2::m5ds-exclusive-reference-owner-p ref)
       (s14-kv-depth-bits-known prior)
       (s14-native-cursor-status-state-known prior)
       (s14-native-exp-latches-binary-p 8 prior)))

(defund s14-joined-service-clock-obligations-p (pins rom prior ref)
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx))
         (service-phase (acl2::m5ds-phase pins ref))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (txn (s14-scratch-original-txn rom ref))
         (dst (nth 2 txn))
         (terminal (s14-event-cursor-can-complete view)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
           (integerp (s14-scalar-actual-word :a t prior)))
         (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
         (case service-phase
           (:launch (equal (nth 1 view) 0))
           (:run
            (and (implies (or (equal age 2) (equal age 127))
                   (m5d-vg-healthy-contacts prior rx))
                 (s14-native-winner-bits-known next)
                 (m5ds-terminal-winner-input pins rom prior ref)
                 (implies (or (equal age 0) (equal age 1))
                   (s14-fetch-selected-field-known-p pc age base))
                 (implies (or (m5d-rkv-store-event pc age)
                              (and (not terminal) (s14-scratch-original-write-clock rom ref)
                                   (assoc-eq (car dst) acl2::*s14-scratch-layout*)))
                   (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                          (loghead 64 (nth 3 txn))))))
           (otherwise t)))))

(local
 (defthmd s14-running-service-scratch-txn-is-the-actual-original-inflight-txn
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run))
     (equal (s14-scratch-original-txn rom ref) (acl2::m5d-inflight rom ref)))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant acl2::m5d-engine-valid
          s14-scratch-original-txn acl2::m5d-inflight acl2::nfix-when-natp (:e zp) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-joined-cursor-status-includes-non-exp-status
   (implies (s14-native-cursor-status-state-known prior)
     (s14-native-non-exp-cursor-status-state-known prior))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env prior) (boolmasks *s14-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (needed *s14-non-exp-cursor-additional-status-masks*)
                      (supplied *s14-cursor-additional-status-masks*) (env prior)))
     :in-theory (union-theories '(s14-native-cursor-status-state-known
          s14-native-non-exp-cursor-status-state-known
          (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-terminal-retirement-targets-the-original-best
   (implies (and (bitp rx)
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                 (s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))
     (and (s14-effect-native-retire-p prior 1 rx)
          (equal (nth 2 (s14-scratch-original-txn rom ref)) '(:best))))
   :hints (("Goal"
     :use (s14-aligned-terminal-service-clock-retires-the-original-max-entry
           (:instance s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
             (edge 0)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-aligned-terminal-service-clockp s14-m1-terminal-max-entry
          s14-scratch-original-txn (:e zp) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
  (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (s14-joined-service-clock-obligations-p pins rom prior ref))
    (and (s14-service-numerical-clock-inputs pins rom prior ref)
         (s14-scratch-service-data-p pins rom prior ref)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          s14-running-service-scratch-txn-is-the-actual-original-inflight-txn
          s14-joined-cursor-status-includes-non-exp-status
          (:instance s14-aligned-terminal-retirement-targets-the-original-best (rx (cadr pins)))
          s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
          s14-aligned-running-status-needs-arithmetic-checks-only-at-issue-and-slow-retirement
          s14-aligned-running-clock-derives-numerical-readiness-from-healthy-controls-winner-and-cache-result)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joined-service-clock-obligations-p s14-scratch-service-data-p
          car-cons cdr-cons (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-one-original-service-clock-preserves-the-joined-fitted-invariant
  (let* ((rst (car pins)) (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-phase (s14-routed-uart-phase-next prior phase rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
         (next-defined (s14-scratch-service-defined-next bank pins rom ref defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-service-clock-obligations-p pins rom prior ref))
      (s14-joined-service-invariant-p bank probe rom tape
        next next-phase next-ref next-marks next-defined)))
  :hints (("Goal"
    :use (s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
          s14-aligned-scratch-service-data-qualifies-the-literal-service-storage-step
          s14-one-original-service-clock-preserves-the-joint-defined-scratch-invariant
          (:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance s14-legal-public-sampled-edge-preserves-kv-depth-bits
            (rst (car pins)) (rx (cadr pins)))
          (:instance s14-fit14-clock-supplies-the-full-arithmetic-cursor-mask-and-preserves-exp-state
            (rst (car pins)) (rx (cadr pins)))
          (:instance s14-raw-exp-status-completes-the-other-known-cursor-status-masks
            (state (s14-public-native-high prior (car pins) (cadr pins)))))
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joint-public-and-storage-alignment s14-joined-service-clock-obligations-p
          acl2::m5ds-next mv-nth (:e mv-nth) (:e zp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-reset-establishes-the-joined-fitted-service-invariant
  (let ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
        (ref (acl2::tp-reset)))
    (s14-joined-service-invariant-p bank probe rom tape after nil ref nil nil))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-the-joint-defined-scratch-invariant
          acl2::m5ds-reset-establishes-exclusive-reference-service-ownership
          (:instance s14-kv-depth-bits-are-known-after-compulsory-reset (rx 1))
          (:instance s14-compulsory-fit14-reset-establishes-exp-latches-and-cursor-status (rx 1)))
    :in-theory (union-theories '(s14-joined-service-invariant-p (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-joined-service-history-obligations-p (history edge rom prior ref)
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-joined-service-clock-obligations-p pins rom prior ref)
           (s14-joined-service-history-obligations-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-qualified-service-history-preserves-the-joined-fitted-invariant
  (let ((out (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-service-history-obligations-p history edge rom prior ref))
      (s14-joined-service-invariant-p bank probe rom tape
        (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))))
  :hints (("Goal"
    :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joint-defined-scratch-prefix s14-joined-service-history-obligations-p
          s14-one-original-service-clock-preserves-the-joined-fitted-invariant
          endp car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-joined-fitted-invariant-follows-for-qualified-prefixes-from-actual-reset
  (let* ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset))
         (out (s14-joint-defined-scratch-prefix bank history 1 rom after nil ref nil nil)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-service-history-obligations-p history 1 rom after ref))
      (s14-joined-service-invariant-p bank probe rom tape
        (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))))
  :hints (("Goal"
    :use (s14-compulsory-reset-establishes-the-joined-fitted-service-invariant
          (:instance s14-qualified-service-history-preserves-the-joined-fitted-invariant
            (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
