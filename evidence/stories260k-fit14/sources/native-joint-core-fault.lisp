; Carry the fitted fault bit across the original service phases, then use it
; to qualify STEP launch without a launch-clock fault observation.
(in-package "SV")

(include-book "native-core-fault" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-parked-numerical" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fault-reset-input-in-the-base-environment
   (implies (bitp rst)
     (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                       (s14-public-base-env rst rx params prior))
            rst))
   :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply
                     s14-public-limit-term s14-public-base-env svex-env-lookup)
            :do-not-induct t))))

(local
 (defthmd s14-fault-reset-input-is-the-sampled-pin
   (implies (bitp rst)
     (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                       (s14-public-native-base rst rx prior))
            rst))
   :hints (("Goal"
     :use ((:instance s14-fault-reset-input-in-the-base-environment
             (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fault-zero-branch-of-four-valued-mux
   (and (equal (4vec-? 0 word 0) 0)
        (equal (4vec-? selector 0 0) 0))
   :hints (("Goal" :in-theory (enable 4vec-? 3vec-? 3vec-fix
                     4vec-fix 4vec 4vec->upper 4vec->lower)
            :do-not-induct t))))

(local
 (defthmd s14-fault-eval-of-four-valued-mux
   (equal (svex-eval (svex-call '? (list test yes no)) env)
          (4vec-? (svex-eval test env) (svex-eval yes env) (svex-eval no env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local
 (defthmd s14-fault-mux-clears-or-holds-zero
   (implies (or (equal (svex-eval rst env) 0)
                (equal (svex-eval permit env) 0)
                (equal (svex-eval previous env) 0))
     (equal (svex-eval
              (svex-call '? (list rst
                (svex-call '? (list permit (svex-call '? (list start previous previous)) 0))
                0))
              env)
            0))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fault-eval-of-four-valued-mux
          s14-fault-zero-branch-of-four-valued-mux svex-eval-of-quoted
          (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-parked-fault-previous-term-is-the-physical-prior-bit
   (equal (svex-eval (s14-public-previous-term '("fault" ("core" . "fault") 1))
                     (s14-public-native-base rst rx prior))
          (s14-core-delayed-fault prior))
   :hints (("Goal"
     :use (m5d-vg-view-reads-the-actual-prior-registers
           s14-fitted-delayed-fault-is-cursor-field-one
           (:instance s14-fault-cursor-slot-is-the-previous-term
             (env (s14-public-native-base rst rx prior))))
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-parked-fault-expected-is-zero
   (let ((base (s14-public-native-base rst rx prior)))
     (implies (and (bitp rst)
                   (or (equal rst 0)
                       (equal (s14-public-real-permit prior rst rx) 0)
                       (equal (s14-core-delayed-fault prior) 0)))
       (equal (svex-eval
                (s14-parked-cursor-expected '("fault" ("core" . "fault") 1)) base)
              0)))
   :hints (("Goal"
     :use (s14-fault-reset-input-is-the-sampled-pin
           s14-parked-fault-previous-term-is-the-physical-prior-bit
           (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
             (wire "chip/service/n216_7"))
           (:instance s14-fault-mux-clears-or-holds-zero
             (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
             (permit (s14-public-pre-contact "chip/service/n216_7"))
             (start (s14-public-real-front-control :start))
             (previous (s14-public-previous-term '("fault" ("core" . "fault") 1)))
             (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-parked-cursor-expected svex-rewrite-top-correct
          s14-public-real-permit
          (:e s14-machine-tables) (:e svex-lookup) (:e equal)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-parked-clock-clears-or-preserves-zero-core-fault
  (implies (and (bitp rst) (bitp rx)
                (s14-native-legal-control-statep prior)
                (s14-parked-cursor-edge-p prior rst rx)
                (or (equal rst 0)
                    (equal (s14-public-real-permit prior rst rx) 0)
                    (equal (s14-core-delayed-fault prior) 0)))
    (equal (s14-core-delayed-fault (s14-public-native-high prior rst rx)) 0))
  :hints (("Goal"
    :use (s14-real-rising-fault-is-the-delayed-successor
          s14-parked-fault-expected-is-zero
          s14-native-legal-control-state-supplies-every-fitted-public-mask
          (:instance s14-parked-cursor-fault-transition
            (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-parked-cursor-edge-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-accepted-clear-clears-the-fitted-core-fault
  (let ((rx (cadr pins)))
    (implies (and (equal pins (list 1 rx)) (bitp rx)
                  (equal (acl2::m5ds-phase pins ref) :clear)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior))
      (equal (s14-core-delayed-fault (s14-public-native-high prior 1 rx)) 0)))
  :hints (("Goal"
    :use (s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
          s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
          s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          (:instance s14-real-parked-clock-clears-or-preserves-zero-core-fault
            (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-public-real-permit
         (:e equal) (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-healthy-running-clock-keeps-the-core-fault-clear
  (let ((rx (cadr pins)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior)))
      (equal (s14-core-delayed-fault
               (s14-public-native-high prior (car pins) rx))
             0)))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::s ref) (acl2::pins pins))
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-certified-running-clock-keeps-the-fitted-core-fault-clear (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
         m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-vg-uncancelled
         m5d-active-state-p m5d-canonical-running
         s14-public-native-pre s14-native-observed-rise
         s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-core-fault-clock-inputs (pins rom prior ref)
  (let ((rst (car pins)) (rx (cadr pins)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (implies (equal rst 1)
           (if (equal (acl2::m5ds-phase pins ref) :run)
               (s14-service-numerical-clock-inputs pins rom prior ref)
             (s14-native-non-exp-cursor-status-state-known prior))))))

(defthmd s14-zero-prior-fault-qualifies-the-aligned-step-launch
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (acl2::m5ds-exclusive-reference-owner-p ref)
                (equal (s14-core-delayed-fault prior) 0)
                (s14-core-fault-clock-inputs pins rom prior ref)
                (equal (acl2::m5ds-phase pins ref) :launch))
    (and (equal (nth 1 (m5d-vg-cursor-view prior)) 0)
         (s14-service-numerical-clock-inputs pins rom prior ref)))
  :hints (("Goal"
    :use (s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
          (:instance acl2::m5ds-phase-launch-or-append-is-idle
            (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-core-fault-clock-inputs
         s14-fitted-delayed-fault-is-cursor-field-one
         (:e member-eq) (:e member-equal) (:e equal) (:e bitp)
         (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-one-qualified-service-clock-preserves-zero-core-fault
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (equal (s14-core-delayed-fault prior) 0)
                  (s14-core-fault-clock-inputs pins rom prior ref))
      (and (equal (s14-core-delayed-fault (s14-public-native-high prior rst rx)) 0)
           (s14-service-numerical-clock-inputs pins rom prior ref))))
  :hints (("Goal"
    :cases ((equal (car pins) 0) (equal (acl2::m5ds-phase pins ref) :run))
    :use (s14-aligned-healthy-running-clock-keeps-the-core-fault-clear
          s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
          s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
          (:instance s14-qualified-reset-clears-the-fitted-core-fault (rx (cadr pins)))
          (:instance s14-real-parked-clock-clears-or-preserves-zero-core-fault
            (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-core-fault-clock-inputs s14-service-numerical-clock-inputs
         s14-joint-public-and-storage-alignment s14-fitted-delayed-fault-is-cursor-field-one
         m5ds-running-storage-and-health m5d-rkv-healthy-clock bitp
         (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; This finite-history condition asks for running arithmetic and storage
; readiness, and for non-EXP status typing on released parked clocks.
; It never requests the old fault bit on a STEP launch.
(defun s14-core-fault-history-inputs (history edge rom prior ref)
  (if (endp history) t
    (let ((pins (car history)))
      (and (s14-core-fault-clock-inputs pins rom prior ref)
           (s14-core-fault-history-inputs (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(defun s14-fitted-core-fault-clear-through-history-p (history prior)
  (and (equal (s14-core-delayed-fault prior) 0)
       (if (endp history) t
         (s14-fitted-core-fault-clear-through-history-p (cdr history)
           (s14-public-native-high prior (caar history) (cadar history))))))

(local
 (defun s14-core-fault-history-induct (history edge rom prior phase ref)
   (if (endp history) (list prior phase ref)
     (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins)))
       (s14-core-fault-history-induct (cdr history) (1+ edge) rom
         (s14-public-native-high prior rst rx)
         (s14-routed-uart-phase-next prior phase rst rx)
         (acl2::m5ds-next pins edge rom ref))))))

(local
 (defthmd s14-original-reference-next-keeps-the-exclusive-owner
   (implies (acl2::m5ds-exclusive-reference-owner-p ref)
     (acl2::m5ds-exclusive-reference-owner-p (acl2::m5ds-next pins edge rom ref)))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
             (acl2::s ref) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)))
     :in-theory (union-theories '(acl2::m5ds-next mv-nth (:e mv-nth) (:e zp))
                  (theory 'minimal-theory))))))

(defthmd s14-qualified-service-history-preserves-zero-core-fault-and-numerical-readiness
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (acl2::m5ds-exclusive-reference-owner-p ref)
                (equal (s14-core-delayed-fault prior) 0)
                (s14-core-fault-history-inputs history edge rom prior ref))
    (and (s14-fitted-core-fault-clear-through-history-p history prior)
         (s14-service-numerical-history-inputs history edge rom prior ref)))
  :hints (("Goal"
    :induct (s14-core-fault-history-induct history edge rom prior phase ref)
    :in-theory (union-theories '(s14-core-fault-history-induct
         (:induction s14-core-fault-history-induct) s14-core-fault-history-inputs
         s14-fitted-core-fault-clear-through-history-p s14-service-numerical-history-inputs
         endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-one-qualified-service-clock-preserves-zero-core-fault (pins (car history)))
          (:instance s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
            (pins (car history)))
          (:instance s14-original-reference-next-keeps-the-exclusive-owner (pins (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-qualified-history-from-powerup-supplies-zero-core-fault-on-every-launch
  (let ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
        (ref (acl2::tp-reset)))
    (implies (s14-core-fault-history-inputs history edge rom prior ref)
      (and (s14-fitted-core-fault-clear-through-history-p history prior)
           (s14-joint-service-history-ready history edge rom prior ref))))
  :hints (("Goal"
    :use (s14-compulsory-reset-clears-the-core-fault-from-arbitrary-powerup
          s14-compulsory-reset-establishes-joint-public-and-storage-alignment
          acl2::m5ds-reset-establishes-exclusive-reference-service-ownership
          (:instance s14-qualified-service-history-preserves-zero-core-fault-and-numerical-readiness
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset)))
          (:instance s14-aligned-public-and-storage-history-needs-only-the-numerical-inputs
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (phase nil) (ref (acl2::tp-reset))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
