; A live age-two lookup response was requested at the immediately
; preceding original age-one clock. Carry the fitted range-safe response.
(in-package "SV")

(include-book "native-joint-exp-prefetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-scalar-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-latch-request-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-reset-safety" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-engine-health" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-active-engine-age-two-next-state-keeps-the-lookup-instruction
   (let ((next (mv-nth 0 (acl2::tp-engine rom ref))))
     (implies (equal (acl2::tp-get :age next) 2)
       (and (equal (nfix (acl2::tp-get :age ref)) 1)
            (equal (acl2::tp-get :plan next) (acl2::tp-get :plan ref))
            (equal (acl2::tp-get :index next) (acl2::tp-get :index ref))
            (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply acl2::tp-slot
          s14-m1-state-field-of-update zp (:t nfix) mv-nth (:e mv-nth)
          (:e zp) (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-live-age-two-state-follows-the-same-instruction-age-one
  (let ((next (acl2::m5ds-next pins edge rom ref)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (consp (acl2::tp-get :plan next))
                  (equal (acl2::tp-get :age next) 2))
      (and (equal (acl2::m5ds-phase pins ref) :run)
           (equal (nfix (acl2::tp-get :age ref)) 1)
           (equal (acl2::s14-cold-current-decode next) (acl2::s14-cold-current-decode ref))
           (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
           (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref))
          (:instance s14-active-engine-age-two-next-state-keeps-the-lookup-instruction
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(acl2::m5ds-phase acl2::m5d-reference-cursor
          acl2::s14-cold-current-decode acl2::m5ds-serial-preparation-preserves-original-engine-registers
          acl2::nfix-when-natp (:e member-equal) member-equal (:e car) (:e cdr) (:e consp)
          (:e equal) (:e nfix) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-live-original-lookup-response-valid-p (prior ref)
  (implies (and (consp (acl2::tp-get :plan ref))
                (equal (acl2::tp-get :age ref) 2)
                (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
    (equal (svex-eval (m5d-vg-status-bit "exp_valid") prior) 1)))

(local
 (defthmd s14-first-two-indexed-cursor-fields-are-the-busy-and-fault-pair
   (and (equal (nth 0 view) (car view))
        (equal (nth 1 view) (cadr view)))
   :hints (("Goal"
     :expand ((nth 0 view) (nth 1 view) (nth 0 (cdr view)))
     :in-theory (union-theories '(endp (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))))))

(defthmd s14-a-paired-age-one-original-lookup-raises-the-fitted-request
  (let ((rx (cadr pins)))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (nfix (acl2::tp-get :age ref)) 1)
                  (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
      (equal (svex-eval (s14-exp-native-next-request)
                        (s14-public-native-base 1 rx prior)) 1)))
  :hints (("Goal"
    :use (s14-running-original-lookup-opcode-is-the-fitted-template-operation
          s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-original-running-clock-has-released-physical-permit
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-first-two-indexed-cursor-fields-are-the-busy-and-fault-pair
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-the-raised-exp-request-is-exactly-the-original-age-one-live-exp-clock
            (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-fetch-source-cursor-p
          s14-public-real-permit acl2::m5d-live-coordinate-p (:e zp) (:e bitp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-a-live-age-two-lookup-has-the-actual-valid-response-from-age-one
  (b* ((rst (car pins)) (rx (cadr pins))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-native-non-exp-cursor-status-state-known prior))
      (s14-live-original-lookup-response-valid-p next next-ref)))
  :hints (("Goal"
    :use (s14-original-live-age-two-state-follows-the-same-instruction-age-one
          s14-a-paired-age-one-original-lookup-raises-the-fitted-request
          (:instance s14-real-exp-response-valid-is-the-preceding-qualified-request
            (rst 1) (rx (cadr pins)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-live-original-lookup-response-valid-p
          s14-joint-public-and-storage-alignment
          (:e m5d-vg-status-bit) (:e s14-public-previous-term)
          (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-fitted-exp-response-remains-safe-with-the-proved-looked-up-input
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (bitp rst) (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-live-original-exp-operand-known-p prior ref)
                  (s14-exp-physical-response-range-safe prior))
       (s14-exp-physical-response-range-safe (s14-public-native-high prior rst rx))))
  :hints (("Goal"
    :use (s14-a-live-original-exp-operand-supplies-every-reached-fitted-request
          (:instance s14-real-exp-safety-needs-only-a-defined-fetched-operand-on-the-request-clock
            (rst (car pins)) (rx (cadr pins)))
          (:instance s14-physical-exp-request-expression-is-binary-for-any-prior-values
            (env (s14-public-native-base (car pins) (cadr pins) prior))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
