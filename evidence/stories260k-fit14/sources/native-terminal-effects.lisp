(in-package "SV")
(include-book "native-terminal-winner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-best" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-command-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slot-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-retire" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-winner-delay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "ihs/logops-lemmas" :dir :system))
(local (acl2::set-slow-alist-action nil))

; This clock hypothesis contains only old-state alignment and the running
; phase. The fitted done bit, retained winner and observer ghost follow
; separately.
(defun s14-aligned-terminal-service-clockp (rom prior phase ref rx)
  (and (bitp rx)
       (s14-native-legal-control-statep prior)
       (s14-fitted-old-busy-and-length-match prior ref)
       (s14-joint-service-agrees rom prior phase ref)
       (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
       (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))))

(defthmd s14-aligned-terminal-clock-samples-the-original-pc103-transaction
  (let ((v (m5d-vg-cursor-view prior)))
    (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
      (and (acl2::m5d-live-coordinate-p 103 7 511 0 0
              (nth 7 v) (nth 8 v) (nth 9 v))
           (equal v (list 1 0 103 7 511 0 0 (nth 7 v) (nth 8 v) (nth 9 v)))
           (equal (acl2::m5d-reference-cursor ref)
                  (acl2::m5d-logical-cursor
                    (list 1 0 103 7 511 0 0 (nth 7 v) (nth 8 v) (nth 9 v))))
           (equal (acl2::tp-get :txn ref)
                  (acl2::m5d-cursor-transaction 103 511 0 0 (nth 7 v) (nth 8 v)
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (pins (list 1 rx)))
          (:instance s14-terminal-source-live-indices
             (age 7) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior)))
             (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior)))
             (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp
      s14-event-cursor-can-complete s14-joint-service-agrees m5ds-cursor-cache-and-tape
      m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
      acl2::m5d-engine-valid (:e equal) (:e car) (:e cdr) (:e nfix) (:e zp)
      car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-terminal-service-clock-retires-the-original-max-entry
  (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
    (and (s14-m1-terminal-max-entry ref)
         (not (acl2::tp-get :tx ref))
         (not (s14-effect-m1-clear-p (s14-m1-received-frame ref)))))
  :hints (("Goal"
    :use (s14-aligned-terminal-clock-samples-the-original-pc103-transaction
          (:instance s14-aligned-final-source-cursor-is-the-terminal-max-entry
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior))) (j 0) (k 0))
          (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref)))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-no-parser-update-changes-the-terminal-entry-or-winner
   (let ((prepared (acl2::m5ds-serial-prepared rx ref)))
     (and (equal (s14-m1-terminal-max-entry prepared) (s14-m1-terminal-max-entry ref))
          (equal (s14-m1-retained-winner prepared rom) (s14-m1-retained-winner ref rom))
          (equal (acl2::tp-get :tape prepared) (acl2::tp-get :tape ref))))
   :hints (("Goal" :in-theory (union-theories '(s14-m1-terminal-max-entry
     s14-m1-retained-winner acl2::m5ds-serial-preparation-preserves-original-engine-registers
     (:e member-eq)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-terminal-original-commit-takes-the-tape-and-retained-winner
   (implies (and (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                 (s14-m1-terminal-max-entry ref))
     (equal (m5ds-source-commit (list 1 rx) rom ref)
            (list (acl2::tp-get :tape ref) (s14-m1-retained-winner ref rom))))
   :hints (("Goal"
     :use (s14-no-parser-update-changes-the-terminal-entry-or-winner
          (:instance s14-original-last-maximum-store-reads-the-retained-winner-and-commits-its-tape
            (s (acl2::m5ds-serial-prepared rx ref))))
     :in-theory (union-theories '(m5ds-source-commit acl2::m5ds-commit
       car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-terminal-old-service-fields
   (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
     (s14-effect-old-service-fields-agree prior ref))
   :hints (("Goal" :use (s14-joint-uart-and-storage-supply-the-original-physical-effect-owner)
     :in-theory (union-theories '(s14-aligned-terminal-service-clockp
        s14-joint-service-agrees) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-terminal-running-permit-is-asserted
   (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
     (m5d-vg-uncancelled prior rx))
   :hints (("Goal"
     :use (s14-aligned-terminal-old-service-fields
           s14-aligned-terminal-service-clock-retires-the-original-max-entry
           (:instance s14-event-original-running-service-establishes-the-actual-public-controls
             (s ref))
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref)))
     :in-theory (union-theories '(s14-aligned-terminal-service-clockp m5d-vg-uncancelled
       s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
       mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
  (let* ((pins (list 1 rx))
         (pre (s14-public-native-pre prior 1 rx))
         (commit (list (acl2::tp-get :tape ref) (s14-m1-retained-winner ref rom))))
    (implies (s14-aligned-terminal-service-clockp rom prior phase ref rx)
      (and (equal (svex-env-lookup "chip/service/done_Z" pre) 1)
           (s14-effect-native-retire-p prior 1 rx)
           (equal (m5ds-source-commit pins rom ref) commit)
           (equal (mv-nth 2 (acl2::tp-cycle pins edge rom ref)) commit))))
  :hints (("Goal"
    :use (s14-aligned-terminal-running-permit-is-asserted
          s14-aligned-terminal-service-clock-retires-the-original-max-entry
          s14-terminal-original-commit-takes-the-tape-and-retained-winner
          m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain
          (:instance m5ds-the-original-done-wire-asserts-exactly-when-the-m1-service-commits
            (pins (list 1 rx)))
          (:instance s14-routed-probe-reads-the-actual-released-snapshot-contact
            (wire "chip/service/done_Z"))
          (:instance s14-original-terminal-cycle-emits-exactly-the-two-stores-and-winning-read
            (pins (list 1 rx)) (s ref)))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp
       s14-joint-service-agrees m5ds-cursor-cache-and-tape s14-effect-native-retire-p
       (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) (:e consp)
       car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-terminal-retained-winner-supplies-the-original-tape-and-uart-input
  (implies (and (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                (s14-terminal-winner-windowp initial issue mid store suffix edge
                  rom issue-ref prior ref))
    (and (equal (s14-native-retained-winner-word prior) (s14-m1-retained-winner ref rom))
         (m5ds-terminal-winner-input (list 1 rx) rom prior ref)
         (equal (svex-env-lookup "winner"
                    (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
                (s14-m1-retained-winner ref rom))))
  :hints (("Goal"
    :use (s14-aligned-terminal-clock-samples-the-original-pc103-transaction
          (:instance s14-terminal-winner-low-nine-is-identity-on-a-nine-bit-word
            (word (svex-env-lookup (s14-public-register-key "winner") prior)))
          s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
          s14-matched-retained-winner-word-supplies-the-actual-terminal-tape-input
          s14-released-fitted-tape-winner-is-the-actual-delayed-winner-word
          s14-actual-uart-winner-is-the-routed-tape-winner
          (:instance s14-final-pc102-winner-is-retained-to-the-aligned-original-terminal-clock
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-native-retained-winner-word
       car-cons cdr-cons (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-terminal-clock-is-joint-service-ready
  (implies (and (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                (s14-terminal-winner-windowp initial issue mid store suffix edge
                  rom issue-ref prior ref)
                (m5ds-running-storage-and-health rom prior ref rx))
    (s14-joint-service-sample-ready (list 1 rx) rom prior ref))
  :hints (("Goal"
    :use (s14-terminal-retained-winner-supplies-the-original-tape-and-uart-input)
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp
       s14-joint-service-sample-ready (:e bitp) (:e equal) (:e car) (:e cdr)
       car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The reached PC103 fast-slot theorem supplies this 64-bit equality
; from matched issue operands and the real issue-to-retire window.
; Its original max must also fit the signed 48-bit :best destination.
(defund s14-terminal-best-result-agrees (prior rx ref)
  (let ((value (s14-m1-final-best ref)))
    (and (signed-byte-p 48 value)
         (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                (loghead 64 value)))))

(defthmd s14-aligned-terminal-clock-matches-the-exact-v2-effects-and-clears-the-ghost
  (b* ((pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       ((mv record next-ghost) (s14-physical-record pre post edge ghost))
       ((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom ref)))
    (implies (and (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-terminal-winner-windowp initial issue mid store suffix edge
                    rom issue-ref prior ref)
                  (s14-terminal-best-result-agrees prior rx ref))
      (and (acl2::tp-v2-effects-okp effects (cadr record))
           (equal (cadr record) effects)
           (equal next-ghost nil)
           (equal effects (s14-m1-finish-effects ref rom))
           (equal commit (list (acl2::tp-get :tape ref) (s14-m1-retained-winner ref rom))))))
  :hints (("Goal"
    :use (s14-aligned-terminal-old-service-fields
          s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
          s14-aligned-terminal-service-clock-retires-the-original-max-entry
          s14-terminal-retained-winner-supplies-the-original-tape-and-uart-input
          (:instance s14-known-64-bit-writeback-supplies-the-exact-signed-best-observation
            (value (s14-m1-final-best ref)))
          (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy (s ref))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref))
          (:instance s14-original-terminal-cycle-emits-exactly-the-two-stores-and-winning-read
            (pins (list 1 rx)) (s ref))
          (:instance s14-effect-final-native-m1v2-comparison-reduces-to-owner-best-winner-and-tape-length
            (s ref))
          (:instance s14-retire-original-fitted-clock-writes-best-then-reads-real-winner-and-stores-it
            (rst 1)))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp
       s14-observer-live-owner-agrees s14-terminal-best-result-agrees s14-retire-best-write-value
       s14-m1-finish-effects (:e bitp) mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e car) (:e cdr)
       car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
