(in-package "SV")

(include-book "native-arithmetic-exp-successor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-issue-health" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-issue-health" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-terminal-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-divider-request" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-joined-arithmetic-state-p (prior ref)
  (and (equal (s14-core-delayed-fault prior) 0)
       (s14-iterative-registers-known prior)
       (s14-iterative-controls-match-source-cursor-p prior)
       (s14-divider-status-fault-free-p prior)
       (s14-exp-physical-response-range-safe prior)
       (s14-live-original-exp-operand-known-p prior ref)
       (s14-live-original-lookup-response-valid-p prior ref)))

(local
 (defthmd s14-arithmetic-original-running-carries-the-canonical-fitted-cursor
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run))
     (s14-divider-source-cursor-agrees rom prior ref))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          m5d-active-state-p m5d-canonical-running s14-divider-source-cursor-agrees)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joined-original-running-clock-supplies-the-checked-engine-health
  (implies (and (bitp (cadr pins)) (acl2::m5ds-exclusive-reference-owner-p ref)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-joined-arithmetic-state-p prior ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (m5d-vg-healthy-contacts prior (cadr pins)))
  :hints (("Goal"
    :use (s14-arithmetic-original-running-carries-the-canonical-fitted-cursor
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-running-original-lookup-opcode-is-the-fitted-template-operation
          (:instance s14-unselected-fitted-engine-clauses-are-true-on-the-actual-cursor (rx (cadr pins)))
          (:instance s14-reached-divider-and-root-supply-the-fitted-health-contacts (rx (cadr pins)))
          s14-valid-safe-exp-response-satisfies-the-fitted-lookup-issue-health)
    :in-theory (union-theories '(s14-joined-arithmetic-state-p
          s14-joint-public-and-storage-alignment s14-divider-source-cursor-agrees
          acl2::m5d-live-coordinate-p member-equal (:e member-equal) (:e equal)
          (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; #414 supplies the two physical FETCH edges and the selected operand
; bindings. #411 uses their existing live selected-data guard. This cut
; is conditional on the actual sampled load and asks for no other operand.
(defund s14-joined-selected-divider-intake-p (pins rom prior ref past intake)
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (start (car intake)) (rx0 (cadr intake)) (rx1 (caddr intake)))
    (implies (and (equal rst 1)
                  (equal (svex-eval (s14-divider-live-request-edge) base) 1))
      (and (equal rom (acl2::stories260k-fixed-rom))
           (equal ref (car (acl2::m5d-reference-cache-shadows-through
                            past 1 rom (acl2::tp-reset) nil nil)))
           (equal prior (s14-intake-age-two-state start rx0 rx1))
           (equal (svex-eval (s14-intake-iterative-live-data-guard pc) base) 1)
           (s14-intake-transaction-prefix-p start rx0 rx1 rx pc
             (nth 4 view) (nth 5 view) (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)
             (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))

(local
 (defun s14-original-divider-catalog-agrees-below-p (n)
   (if (zp n) t
     (let ((pc (1- n)))
       (and (iff (equal (car (nth pc *s14-pc-insns*)) :div)
                 (member-equal pc *s14-div-sites*))
            (s14-original-divider-catalog-agrees-below-p pc))))))

(local (assert-event (s14-original-divider-catalog-agrees-below-p 104)))

(local
 (defthmd s14-checked-template-membership-at-a-legal-pc
   (implies (and (natp pc) (natp n) (< pc n) (s14-original-divider-catalog-agrees-below-p n)
                 (equal (car (nth pc *s14-pc-insns*)) :div))
     (member-equal pc *s14-div-sites*))
   :hints (("Goal"
     :induct (s14-original-divider-catalog-agrees-below-p n)
     :in-theory (e/d (s14-original-divider-catalog-agrees-below-p) (nth)))
     ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-running-original-divider-is-one-of-the-seventeen-checked-sites
   (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run)
                 (equal (caar (acl2::s14-cold-current-decode ref)) :div))
     (member-equal (nth 2 (m5d-vg-cursor-view prior)) *s14-div-sites*))
   :hints (("Goal"
     :use (s14-running-original-lookup-opcode-is-the-fitted-template-operation
           (:instance s14-checked-template-membership-at-a-legal-pc
                      (pc (nth 2 (m5d-vg-cursor-view prior))) (n 104)))
     :in-theory (union-theories '((:e s14-original-divider-catalog-agrees-below-p)
          (:e natp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-released-arithmetic-clock-supplies-its-actual-clear-permit
   (implies (and (bitp rx)
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (acl2::m5ds-exclusive-reference-owner-p ref)
                 (s14-native-non-exp-cursor-status-state-known prior)
                 (equal (s14-core-delayed-fault prior) 0))
     (equal (s14-public-real-permit prior 1 rx)
            (if (equal (acl2::m5ds-phase (list 1 rx) ref) :clear) 0 1)))
   :hints (("Goal"
     :cases ((equal (acl2::m5ds-phase (list 1 rx) ref) :run))
     :use ((:instance s14-aligned-original-running-clock-has-released-physical-permit
                      (pins (list 1 rx)))
           (:instance s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
                      (pins (list 1 rx)))
           (:instance s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
                      (pins (list 1 rx)))
           (:instance s14-joint-released-command-observes-reset-and-the-original-clear-permit
                      (pins (list 1 rx)))
           s14-fitted-delayed-fault-is-cursor-field-one)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-public-real-permit
          car-cons cdr-cons (:e bitp) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-released-divider-load-has-the-exact-age-two-source-operation
   (let* ((view (m5d-vg-cursor-view prior))
          (base (s14-public-native-base 1 rx prior))
          (pins (list 1 rx)))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (equal (s14-core-delayed-fault prior) 0)
                   (equal (svex-eval (s14-divider-live-request-edge) base) 1))
       (and (equal (acl2::m5ds-phase pins ref) :run)
            (equal (nth 3 view) 2)
            (member-equal (nth 2 view) *s14-div-sites*))))
   :hints (("Goal"
     :use (s14-original-released-arithmetic-clock-supplies-its-actual-clear-permit
           (:instance s14-real-divider-load-on-binary-permit-requires-released-service (rst 1))
           (:instance s14-a-live-divider-request-is-at-the-original-age-two-cursor (rst 1))
           (:instance s14-the-physical-cursor-is-parked-exactly-on-reset-clear-or-idle (rst 1))
           (:instance s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
                      (pins (list 1 rx)))
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
                      (pins (list 1 rx)))
           (:instance s14-running-original-lookup-opcode-is-the-fitted-template-operation
                      (pins (list 1 rx)))
           (:instance s14-running-original-divider-is-one-of-the-seventeen-checked-sites
                      (pins (list 1 rx))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment acl2::m5d-live-coordinate-p
          bitp (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joined-selected-intake-supplies-every-released-divider-load
  (let ((base (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (s14-core-delayed-fault prior) 0)
                  (s14-joined-selected-divider-intake-p (list 1 rx) rom prior ref past intake))
      (and (s14-divider-request-denominator-positive base)
           (implies (equal (svex-eval (s14-divider-live-request-edge) base) 1)
             (and (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref))
                  (equal (svex-eval (s14-fitted-divider-request-denominator) base)
                         (s14-divider-transaction-denominator (acl2::m5d-inflight rom ref))))))))
  :hints (("Goal"
    :cases ((equal (svex-eval (s14-divider-live-request-edge)
                              (s14-public-native-base 1 rx prior)) 1))
    :use (s14-original-released-divider-load-has-the-exact-age-two-source-operation
          (:instance s14-arithmetic-original-running-carries-the-canonical-fitted-cursor
                     (pins (list 1 rx)))
          (:instance s14-reached-fitted-divider-request-samples-the-positive-original-denominator
                     (history past) (rx2 rx) (prior (car intake)) (rx0 (cadr intake)) (rx1 (caddr intake))
                     (pc (nth 2 (m5d-vg-cursor-view prior)))
                     (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                     (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                     (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joined-selected-divider-intake-p
          s14-divider-request-denominator-positive car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-joined-exp-selected-fetch-p (pins rom prior ref marks)
  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                (equal (nfix (acl2::tp-get :age ref)) 0)
                (equal (caar (acl2::s14-cold-current-decode ref)) :lut))
    (s14-native-defined-scalar-agrees :a marks prior
      (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))

(local
 (defthmd s14-joined-exp-fetch-types-the-actual-successor-operand
   (let ((next (s14-public-native-high prior (car pins) (cadr pins)))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
     (implies (and (bitp (cadr pins))
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-original-service-cold-state-p ref marks)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (s14-joined-exp-selected-fetch-p pins rom prior ref marks))
       (s14-live-original-exp-operand-known-p next next-ref)))
   :hints (("Goal"
     :use (s14-running-lookup-issue-has-the-defined-original-a-from-its-prefetch
           s14-original-live-age-one-state-follows-the-same-instruction-age-zero)
     :in-theory (union-theories '(s14-live-original-exp-operand-known-p
                                  s14-joined-exp-selected-fetch-p)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; This is the existing service clock data predicate with the arithmetic
; controls removed. Selected fetch typing and result equalities remain
; with the M3 EXP fetch, #407 scalar widths, and #409 retirement producers.
(defund s14-joined-arithmetic-selected-data-p (pins rom prior ref marks)
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (txn (s14-scratch-original-txn rom ref))
         (dst (nth 2 txn)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (s14-joined-exp-selected-fetch-p pins rom prior ref marks)
         (implies (equal (acl2::m5ds-phase pins ref) :run)
           (and (s14-native-winner-bits-known next)
                (implies (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age base))
                (implies (or (m5d-rkv-store-event pc age)
                             (and (not (s14-event-cursor-can-complete view))
                                  (s14-scratch-original-write-clock rom ref)
                                  (assoc-eq (car dst) acl2::*s14-scratch-layout*)))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 txn)))))))))

(defthmd s14-actual-joined-clock-discharges-arithmetic-health-and-successor-masks
  (let* ((rst (car pins)) (rx (cadr pins))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-arithmetic-state-p prior ref)
                  (s14-joined-selected-divider-intake-p pins rom prior ref past intake)
                  (s14-joined-arithmetic-selected-data-p pins rom prior ref marks))
      (and (s14-joined-clock-data-without-terminal-winner-p pins rom prior ref)
           (s14-native-cursor-status-state-known next)
           (s14-iterative-registers-known next)
           (s14-exp-physical-response-range-safe next)
           (implies (equal rst 1)
             (and (s14-divider-request-denominator-positive (s14-public-native-base rst rx prior))
                  (m5d-vg-known-words (s14-public-native-base rst rx prior)))))))
  :hints (("Goal"
    :cases ((equal (car pins) 0))
    :use (s14-joined-original-running-clock-supplies-the-checked-engine-health
          s14-a-live-original-exp-operand-supplies-every-reached-fitted-request
          s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
          (:instance s14-joined-selected-intake-supplies-every-released-divider-load (rx (cadr pins)))
          (:instance s14-real-released-clock-supplies-nonraw-and-complete-arithmetic-status (rx (cadr pins)))
          (:instance s14-physical-reset-establishes-all-arithmetic-status-from-a-known-endpoint (rx (cadr pins))))
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joint-public-and-storage-alignment s14-joined-arithmetic-state-p
          s14-joined-arithmetic-selected-data-p s14-joined-clock-data-without-terminal-winner-p
          s14-iterative-registers-known bitp (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-arithmetic-typed-seven-bit-slice
   (implies (4vec-boolmaskp word 127)
     (unsigned-byte-p 7 (4vec-concat 7 word 0)))
   :hints (("Goal"
     :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec 4vec->upper 4vec->lower
                        2vec-p 2vec->val unsigned-byte-p integer-range-p))
     (bitops::logbitp-reasoning))))

(local
 (defthmd s14-arithmetic-old-cursor-age-is-the-delayed-seven-bit-slice
   (equal (nth 3 (m5d-vg-cursor-view prior))
          (4vec-concat 7 (svex-env-lookup (s14-public-register-key '("core" . "age")) prior) 0))
   :hints (("Goal"
     :in-theory (e/d (m5d-vg-cursor-view s14-public-read-fields nth
                      s14-public-previous-term s14-public-limit-term
                      svex-eval svexlist-eval svex-apply svex-env-fastlookup)
                     (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-legal-control-types-the-parked-arithmetic-age
   (implies (s14-native-legal-control-statep prior)
     (unsigned-byte-p 7 (nth 3 (m5d-vg-cursor-view prior))))
   :hints (("Goal"
     :use (s14-arithmetic-old-cursor-age-is-the-delayed-seven-bit-slice
           (:instance s14-legal-public-state-supplies-each-core-control-mask (registers prior))
           (:instance svex-env-check-boolmasks-correct
              (env prior) (boolmasks *s14-next-core-control-masks*))
           (:instance svex-env-boolmasks-ok-necc
              (env prior) (boolmasks *s14-next-core-control-masks*)
              (v (s14-public-register-key '("core" . "age"))))
           (:instance s14-arithmetic-typed-seven-bit-slice
              (word (svex-env-lookup (s14-public-register-key '("core" . "age")) prior))))
     :in-theory (union-theories '(s14-core-control-words-known
          (:e s14-public-register-key) (:e svar-boolmasks-p) (:e svar-boolmasks-lookup))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-alignment-binds-the-physical-busy-to-the-original-plan
   (implies (s14-joint-public-and-storage-alignment rom prior phase ref)
     (equal (car (m5d-vg-cursor-view prior)) (if (acl2::tp-get :plan ref) 1 0)))
   :hints (("Goal"
     :use (s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
                                  s14-fitted-old-busy-and-length-match)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-cursor-first-field-is-busy
   (equal (nth 0 view) (car view))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthmd s14-parked-service-successor-is-idle-or-the-actual-step-age-zero
   (let* ((rst (car pins)) (rx (cadr pins))
          (next (s14-public-native-high prior rst rx))
          (after (m5d-vg-cursor-view next))
          (next-ref (acl2::m5ds-next pins edge rom ref))
          (next-phase (s14-routed-uart-phase-next prior phase rst rx)))
     (implies (and (s14-joint-public-and-storage-alignment rom next next-phase next-ref)
                   (acl2::m5ds-exclusive-reference-owner-p ref)
                   (not (equal (acl2::m5ds-phase pins ref) :run)))
       (and (implies (member-equal (acl2::m5ds-phase pins ref) '(:reset :clear))
              (equal (car after) 0))
            (or (equal (car after) 0) (equal (nth 3 after) 0)))))
   :hints (("Goal"
     :cases ((equal (acl2::m5ds-phase pins ref) :launch))
     :use ((:instance s14-arithmetic-alignment-binds-the-physical-busy-to-the-original-plan
                      (prior (s14-public-native-high prior (car pins) (cadr pins)))
                      (phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
                      (ref (acl2::m5ds-next pins edge rom ref)))
           (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
                      (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
           (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
                      (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
           (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(acl2::m5ds-phase s14-joint-public-and-storage-alignment
          s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          acl2::m5d-logical-cursor s14-arithmetic-cursor-first-field-is-busy
          acl2::cons-equal member-equal (:e member-equal) (:e endp)
          (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-reset-and-park-have-the-original-phase
   (and (implies (equal (car pins) 0)
          (equal (acl2::m5ds-phase pins ref) :reset))
        (implies (and (equal (car pins) 1)
                      (acl2::m5ds-exclusive-reference-owner-p ref)
                      (not (equal (acl2::m5ds-phase pins ref) :run))
                      (not (equal (acl2::m5ds-phase pins ref) :clear)))
          (not (acl2::tp-get :plan ref))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(acl2::m5ds-phase (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-released-inputs-supply-slow-controls-and-permit
   (implies (and (bitp rx)
                 (acl2::m5ds-exclusive-reference-owner-p ref)
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (s14-native-cursor-status-state-known prior)
                 (s14-joined-arithmetic-state-p prior ref))
     (and (s14-cursor-slow-control-inputs-known (s14-public-native-base 1 rx prior))
          (equal (s14-public-real-permit prior 1 rx)
                 (if (equal (acl2::m5ds-phase (list 1 rx) ref) :clear) 0 1))))
   :hints (("Goal"
     :use (s14-original-released-arithmetic-clock-supplies-its-actual-clear-permit
           s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
           (:instance s14-actual-non-exp-and-extra-iterative-bits-type-the-real-slow-control-clock (rst 1)))
     :in-theory (union-theories '(s14-joined-arithmetic-state-p
          s14-joint-public-and-storage-alignment s14-iterative-registers-known (:e bitp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reset-or-clear-restores-idle-iterative-arithmetic
   (let ((next (s14-public-native-high prior rst rx)))
     (implies (and (bitp rst) (bitp rx)
                   (equal (car (m5d-vg-cursor-view next)) 0)
                   (implies (equal rst 1)
                     (and (equal (s14-public-real-permit prior 1 rx) 0)
                          (s14-cursor-slow-control-inputs-known (s14-public-native-base 1 rx prior)))))
       (and (s14-iterative-controls-match-source-cursor-p next)
            (s14-divider-status-fault-free-p next))))
   :hints (("Goal"
     :cases ((equal rst 0))
     :use (s14-physical-reset-starts-the-divider-with-no-zero-flag-or-response-fault
           s14-iterative-status-and-counters-are-binary-from-every-physical-reset
           s14-actual-clear-permit-cancels-the-two-engines-and-clears-their-masks
           (:instance s14-iterative-entry-starts-at-the-idle-source-age-model
                      (prior (s14-public-native-high prior rst rx))))
     :in-theory (union-theories '(s14-arithmetic-cursor-first-field-is-busy bitp (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-cursor-and-service-read-the-same-released-permit
   (equal (m5d-vg-uncancelled prior rx)
          (equal (s14-public-real-permit prior 1 rx) 1))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-uncancelled s14-public-real-permit
          s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
          acl2::mv-nth (:e acl2::mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-running-original-service-advances-the-fitted-iterative-state
   (let* ((view (m5d-vg-cursor-view prior))
          (next (s14-public-native-high prior 1 rx))
          (base (s14-public-native-base 1 rx prior)))
     (implies (and (bitp rx) (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-native-cursor-status-state-known prior)
                   (s14-joined-arithmetic-state-p prior ref)
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                   (m5d-vg-known-words base) (m5d-vg-healthy-contacts prior rx)
                   (s14-divider-request-denominator-positive base))
       (and (s14-iterative-controls-match-source-cursor-p next)
            (s14-divider-status-fault-free-p next)
            (equal (m5d-vg-cursor-view next)
                   (acl2::m5d-pc-target (nth 2 view) (nth 3 view) (nth 4 view) (nth 5 view)
                     (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view))))))
   :hints (("Goal"
     :use (s14-arithmetic-released-inputs-supply-slow-controls-and-permit
           s14-arithmetic-cursor-and-service-read-the-same-released-permit
           (:instance s14-arithmetic-original-running-carries-the-canonical-fitted-cursor
                      (pins (list 1 rx)))
           (:instance s14-running-fitted-iterative-invariant-follows-the-next-actual-source-cursor
                      (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
                      (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                      (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                      (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories '(s14-divider-source-cursor-agrees s14-joined-arithmetic-state-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-released-parked-original-service-advances-the-idle-iterative-state
   (let* ((pins (list 1 rx))
          (next (s14-public-native-high prior 1 rx))
          (after (m5d-vg-cursor-view next)))
     (implies (and (bitp rx) (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-native-cursor-status-state-known prior)
                   (s14-joined-arithmetic-state-p prior ref)
                   (not (member-equal (acl2::m5ds-phase pins ref) '(:run :clear)))
                   (or (equal (car after) 0) (equal (nth 3 after) 0)))
       (and (s14-iterative-controls-match-source-cursor-p next)
            (s14-divider-status-fault-free-p next))))
   :hints (("Goal"
     :use (s14-arithmetic-released-inputs-supply-slow-controls-and-permit
           (:instance s14-arithmetic-reset-and-park-have-the-original-phase (pins (list 1 rx)))
           s14-arithmetic-alignment-binds-the-physical-busy-to-the-original-plan
           s14-legal-control-types-the-parked-arithmetic-age
           s14-fitted-delayed-fault-is-cursor-field-one
           s14-released-park-keeps-both-idle-engines-ready-for-the-next-entry)
     :in-theory (union-theories '(s14-joined-arithmetic-state-p s14-joint-public-and-storage-alignment
           member-equal (:e member-equal) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-every-qualified-joined-clock-advances-the-iterative-control-state
   (let* ((rst (car pins)) (rx (cadr pins))
          (base (s14-public-native-base rst rx prior))
          (view (m5d-vg-cursor-view prior))
          (next (s14-public-native-high prior rst rx))
          (after (m5d-vg-cursor-view next))
          (next-ref (acl2::m5ds-next pins edge rom ref))
          (next-phase (s14-routed-uart-phase-next prior phase rst rx))
          (mode (acl2::m5ds-phase pins ref)))
     (implies (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
                   (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-joint-public-and-storage-alignment rom next next-phase next-ref)
                   (s14-native-cursor-status-state-known prior)
                   (s14-joined-arithmetic-state-p prior ref)
                   (implies (equal rst 1)
                     (and (s14-divider-request-denominator-positive base) (m5d-vg-known-words base)))
                   (implies (equal mode :run) (m5d-vg-healthy-contacts prior rx)))
       (and (s14-iterative-controls-match-source-cursor-p next)
            (s14-divider-status-fault-free-p next)
            (implies (equal mode :run)
              (equal after (acl2::m5d-pc-target (nth 2 view) (nth 3 view) (nth 4 view) (nth 5 view)
                              (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)))))))
   :hints (("Goal"
     :cases ((equal (car pins) 0)
             (equal (acl2::m5ds-phase pins ref) :run)
             (equal (acl2::m5ds-phase pins ref) :clear))
     :use (s14-parked-service-successor-is-idle-or-the-actual-step-age-zero
           s14-arithmetic-reset-and-park-have-the-original-phase
           (:instance s14-arithmetic-released-inputs-supply-slow-controls-and-permit (rx (cadr pins)))
           (:instance s14-reset-or-clear-restores-idle-iterative-arithmetic (rst (car pins)) (rx (cadr pins)))
           (:instance s14-running-original-service-advances-the-fitted-iterative-state (rx (cadr pins)))
           (:instance s14-released-parked-original-service-advances-the-idle-iterative-state (rx (cadr pins))))
     :in-theory (union-theories '(member-equal bitp (:e member-equal) (:e endp) (:e equal)
                                   car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-service-clock-preserves-the-joined-arithmetic-readiness-invariant
  (let* ((rst (car pins)) (rx (cadr pins))
         (next (s14-public-native-high prior rst rx))
         (next-phase (s14-routed-uart-phase-next prior phase rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref))
         (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
         (next-defined (s14-scratch-service-defined-next bank pins rom ref defined))
         (view (m5d-vg-cursor-view prior)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-arithmetic-state-p prior ref)
                  (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
                  (s14-joined-selected-divider-intake-p pins rom prior ref past intake)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank view) winner rom prior ref))
      (and (s14-joined-service-clock-obligations-p pins rom prior ref)
           (s14-joint-service-sample-ready pins rom prior ref)
           (s14-joined-service-invariant-p bank probe rom tape
             next next-phase next-ref next-marks next-defined)
           (s14-joined-arithmetic-state-p next next-ref)
           (implies (equal (acl2::m5ds-phase pins ref) :run)
             (equal (m5d-vg-cursor-view next)
                    (acl2::m5d-pc-target (nth 2 view) (nth 3 view) (nth 4 view) (nth 5 view)
                      (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)))))))
  :hints (("Goal"
    :use (s14-actual-joined-clock-discharges-arithmetic-health-and-successor-masks
          (:instance s14-joined-clock-with-terminal-witness-supplies-the-established-data-obligations
                     (witness winner))
          s14-joined-clock-with-proved-old-fault-supplies-the-clock-obligations
          s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
          s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
          s14-one-original-service-clock-preserves-the-joined-fitted-invariant
          s14-a-joined-original-service-step-keeps-zero-physical-core-fault
          s14-joined-original-running-clock-supplies-the-checked-engine-health
          s14-full-arithmetic-cursor-status-supplies-old-non-exp-status
          s14-a-live-age-two-lookup-has-the-actual-valid-response-from-age-one
          s14-joined-exp-fetch-types-the-actual-successor-operand
          s14-every-qualified-joined-clock-advances-the-iterative-control-state)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joined-arithmetic-state-p s14-joined-arithmetic-selected-data-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-arithmetic-join-starts-after-the-real-compulsory-reset
   (let ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset)))
     (and (s14-joined-service-invariant-p bank probe rom tape after nil ref nil nil)
          (s14-joined-arithmetic-state-p after ref)))
   :hints (("Goal"
     :use (s14-compulsory-reset-establishes-the-joined-fitted-service-invariant
           (:instance s14-compulsory-reset-establishes-the-iterative-readiness-state (rx 1))
           (:instance s14-exp-response-is-safe-on-the-actual-asserted-reset-from-any-prior
                      (prior (s14-native-cold powerup)) (rx 1))
           (:instance s14-qualified-reset-clears-the-fitted-core-fault
                      (prior (s14-native-cold powerup)) (rx 1))
           (:instance s14-iterative-entry-starts-at-the-idle-source-age-model
                      (prior (s14-public-native-high (s14-native-cold powerup) 0 1)))
           (:instance s14-arithmetic-alignment-binds-the-physical-busy-to-the-original-plan
                      (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                      (phase nil) (ref (acl2::tp-reset))))
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joined-arithmetic-state-p s14-live-original-lookup-response-valid-p
          s14-live-original-exp-operand-known-p nth
          (:e acl2::tp-get) (:e acl2::tp-reset) (:e bitp) (:e zp) (:e equal)
          (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

; Each witness pair supplies the two-edge divider intake on a real request
; and the existing terminal publication witness. The literal original
; arithmetic data producers are checked against the corresponding clock.
(defun s14-joined-arithmetic-selected-history-p (history witnesses past edge rom prior ref marks)
  (if (endp history) t
    (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins))
           (intake (caar witnesses)) (winner (cadar witnesses)))
      (and (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
           (s14-joined-selected-divider-intake-p pins rom prior ref past intake)
           (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
             winner rom prior ref)
           (s14-joined-arithmetic-selected-history-p (cdr history) (cdr witnesses)
             (append past (list pins)) (1+ edge) rom
             (s14-public-native-high prior rst rx) (acl2::m5ds-next pins edge rom ref)
             (s14-original-service-cold-marks-next pins rom ref marks))))))

(local
 (defun s14-joined-arithmetic-history-induct
     (bank history witnesses past edge rom prior phase ref marks defined)
   (if (endp history) (list prior phase ref marks defined past witnesses)
     (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins)))
       (s14-joined-arithmetic-history-induct bank (cdr history) (cdr witnesses)
         (append past (list pins)) (1+ edge) rom
         (s14-public-native-high prior rst rx)
         (s14-routed-uart-phase-next prior phase rst rx)
         (acl2::m5ds-next pins edge rom ref)
         (s14-original-service-cold-marks-next pins rom ref marks)
         (s14-scratch-service-defined-next bank pins rom ref defined))))))

(defthmd s14-joined-prefix-derives-the-real-service-clock-obligations-and-arithmetic-state
  (let ((out (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                  (s14-joined-arithmetic-state-p prior ref)
                  (s14-joined-arithmetic-selected-history-p history witnesses past edge rom prior ref marks))
      (and (s14-joined-service-history-obligations-p history edge rom prior ref)
           (s14-joint-service-history-ready history edge rom prior ref)
           (s14-joined-service-invariant-p bank probe rom tape
             (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))
           (s14-joined-arithmetic-state-p (car out) (caddr out)))))
  :hints (("Goal"
    :induct (s14-joined-arithmetic-history-induct bank history witnesses past edge rom prior phase ref marks defined)
    :in-theory (union-theories '(s14-joined-arithmetic-history-induct
          (:induction s14-joined-arithmetic-history-induct)
          s14-joint-defined-scratch-prefix s14-joined-service-history-obligations-p
          s14-joint-service-history-ready s14-joined-arithmetic-selected-history-p endp car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-original-service-clock-preserves-the-joined-arithmetic-readiness-invariant
                     (pins (car history)) (intake (caar witnesses)) (winner (cadar witnesses))))
    :do-not '(preprocess))))

(defthmd s14-real-service-prefix-carries-arithmetic-readiness-from-compulsory-reset
  (let* ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
         (ref (acl2::tp-reset))
         (out (s14-joint-defined-scratch-prefix bank history 1 rom after nil ref nil nil)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                  (s14-joined-arithmetic-selected-history-p history witnesses nil 1 rom after ref nil))
      (and (s14-joined-service-history-obligations-p history 1 rom after ref)
           (s14-joint-service-history-ready history 1 rom after ref)
           (s14-joined-service-invariant-p bank probe rom tape
             (car out) (cadr out) (caddr out) (cadddr out) (car (cddddr out)))
           (s14-joined-arithmetic-state-p (car out) (caddr out)))))
  :hints (("Goal"
    :use (s14-arithmetic-join-starts-after-the-real-compulsory-reset
          (:instance s14-joined-prefix-derives-the-real-service-clock-obligations-and-arithmetic-state
                     (edge 1) (past nil) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                     (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
