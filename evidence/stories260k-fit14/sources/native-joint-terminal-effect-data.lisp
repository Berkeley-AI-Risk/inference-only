; At retirement, only the fitted signed best word is still a data input.
(in-package "SV")

(include-book "native-joint-terminal-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-serial-preparation-retains-the-original-completion-conditions
   (equal (s14-m1-active-completion-p (acl2::m5ds-serial-prepared rx ref) rom)
          (s14-m1-active-completion-p ref rom))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-active-completion-p s14-m1-slot-final-p
           s14-m1-effective-txn acl2::m5ds-serial-preparation-preserves-original-engine-registers
           (:e member-eq))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-engine-completion-emits-a-nonempty-commit
   (implies (s14-m1-active-completion-p ref rom)
     (acl2::m5ds-commit rom ref))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-active-completion-p s14-m1-slot-final-p
           s14-m1-effective-txn acl2::tp-engine acl2::m5ds-commit mv-nth
           (:e mv-nth) (:e zp) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-original-completion-chooses-the-fitted-terminal-clock
  (implies (and (bitp (cadr pins)) (equal pins (list (car pins) (cadr pins)))
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-native-non-exp-cursor-status-state-known prior)
                (equal (acl2::m5ds-phase pins ref) :run)
                (s14-m1-active-completion-p ref rom))
    (s14-aligned-terminal-service-clockp rom prior phase ref (cadr pins)))
  :hints (("Goal"
    :use (s14-aligned-original-commit-has-the-fitted-terminal-clock
          (:instance s14-serial-preparation-retains-the-original-completion-conditions
            (rx (cadr pins)))
          (:instance s14-original-engine-completion-emits-a-nonempty-commit
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(m5ds-source-commit (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-terminal-window-and-signed-best-provide-the-real-v2-retirement-sample
  (implies (and (s14-aligned-terminal-service-clockp rom prior phase ref rx)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref)
                (equal (s14-retire-best-write-value (s14-public-native-pre prior 1 rx))
                       (s14-m1-final-best ref)))
    (s14-effect-history-retire-ready prior rx rom ref))
  :hints (("Goal"
    :use (s14-aligned-terminal-service-clock-connects-the-real-done-wire-to-source-commit
          s14-aligned-terminal-service-clock-retires-the-original-max-entry
          s14-reached-window-discharges-the-joined-and-literal-terminal-winner-input
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy
            (s ref)))
    :in-theory (union-theories '(s14-aligned-terminal-service-clockp
          s14-joint-service-agrees s14-effect-history-retire-ready)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-aligned-v2-payloads-except-established-retirement-p (pins prior ghost rom ref)
  (let ((age (nfix (acl2::tp-get :age ref))))
    (if (and (equal (acl2::m5ds-phase pins ref) :run)
             (or (equal age 7) (equal age 127))
             (s14-m1-active-completion-p ref rom))
        (equal (s14-retire-best-write-value (s14-public-native-pre prior 1 (cadr pins)))
               (s14-m1-final-best ref))
      (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref))))

(defthmd s14-terminal-window-restores-the-exact-v2-phase-payloads
  (implies (and (bitp (cadr pins)) (equal pins (list (car pins) (cadr pins)))
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref)
                (s14-aligned-v2-payloads-except-established-retirement-p pins prior ghost rom ref))
    (s14-aligned-v2-phase-payloads-p pins prior ghost rom ref))
  :hints (("Goal"
    :use (s14-running-original-completion-chooses-the-fitted-terminal-clock
          (:instance s14-terminal-window-and-signed-best-provide-the-real-v2-retirement-sample
            (rx (cadr pins))))
    :in-theory (union-theories '(s14-aligned-v2-payloads-except-established-retirement-p
          s14-aligned-v2-phase-payloads-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
