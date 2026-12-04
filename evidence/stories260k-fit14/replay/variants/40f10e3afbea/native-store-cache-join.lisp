; Discharge the fitted cache input clauses from the running clock and actual result.
(in-package "SV")

(include-book "native-joint-cache-store-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-cache-ports" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :dir :fit14-joint :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-cache-age-seven-cursor-transaction-is-the-retained-slot
   (let ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (equal (nth 3 view) 7))
       (equal (acl2::m5d-cursor-transaction
                (nth 2 view) (nth 4 view) (nth 5 view) (nth 6 view)
                (nth 7 view) (nth 8 view)
                (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))
              (acl2::tp-get :txn ref))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (pins (list 1 rx))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
            m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant acl2::m5d-engine-valid
            (:e nfix) (:e zp) (:e equal) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-running-store-bus-supplies-cache-port-typing-and-value
  (b* ((pins (list 1 rx))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (implies (m5d-rkv-store-event pc age)
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (and (m5d-rkv-all-write-ports-typed prior rx)
           (m5d-rkv-store-value-aligned pc age i j k ell pos ram rom tape prior rx))))
  :hints (("Goal"
    :use (s14-cache-age-seven-cursor-transaction-is-the-retained-slot
          s14-legal-public-state-types-every-fitted-cache-write-port
          (:instance s14-event-routed-one-pre (rst 1))
          (:instance s14-original-native-result-on-cache-writeback-supplies-the-required-cache-store-value
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (ram (acl2::tp-get :ram ref))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-rkv-store-event
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-cache-store-bus-is-the-low-sixteen-of-the-retained-transaction
  (let ((view (m5d-vg-cursor-view prior)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (m5d-rkv-store-event (nth 2 view) (nth 3 view))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 (acl2::tp-get :txn ref)))))
      (equal (m5d-rkv-store-data 16 prior rx)
             (loghead 16 (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use (s14-aligned-running-store-bus-supplies-cache-port-typing-and-value
          s14-cache-age-seven-cursor-transaction-is-the-retained-slot)
    :in-theory (union-theories '(m5d-rkv-store-event m5d-rkv-store-value-aligned)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-store-cache-cursor-fixed-fields
   (and (equal (nth 2 view) (caddr view))
        (equal (nth 3 view) (cadddr view))
        (equal (nth 4 view) (car (cddddr view)))
        (equal (nth 5 view) (cadr (cddddr view)))
        (equal (nth 6 view) (caddr (cddddr view)))
        (equal (nth 7 view) (cadddr (cddddr view)))
        (equal (nth 8 view) (car (cddddr (cddddr view)))))
   :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(defthmd s14-aligned-running-store-bus-discharges-storage-and-health
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (implies (m5d-rkv-store-event (nth 2 view) (nth 3 view))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (m5ds-running-storage-and-health rom prior ref rx)))
  :hints (("Goal"
    :use (s14-aligned-running-store-bus-supplies-cache-port-typing-and-value
          (:instance s14-aligned-original-running-clock-has-released-physical-permit
            (pins (list 1 rx)))
          (:instance s14-event-routed-one-pre (rst 1)))
    :in-theory (union-theories '(m5ds-running-storage-and-health m5d-rkv-healthy-clock
          m5d-vg-uncancelled s14-store-cache-cursor-fixed-fields (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(local
 (defthmd s14-original-nonterminal-engine-frame-has-no-public-commit
   (implies (not (s14-m1-active-completion-p ref rom))
     (equal (acl2::m5ds-commit rom ref) nil))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-active-completion-p s14-m1-slot-final-p
          s14-m1-effective-txn acl2::m5ds-commit acl2::tp-engine mv-nth
          (:e mv-nth) (:e nfix) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-store-serial-preparation-holds-the-completion-test
   (equal (s14-m1-active-completion-p (acl2::m5ds-serial-prepared rx ref) rom)
          (s14-m1-active-completion-p ref rom))
   :hints (("Goal"
     :in-theory (union-theories '(s14-m1-active-completion-p s14-m1-slot-final-p
           s14-m1-effective-txn acl2::m5ds-serial-preparation-preserves-original-engine-registers
           (:e member-eq))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-nonterminal-store-state-requires-no-extra-cache-or-terminal-input
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (not (s14-m1-active-completion-p ref rom))
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (implies (m5d-rkv-store-event (nth 2 view) (nth 3 view))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
      (s14-joint-service-sample-ready pins rom prior ref)))
  :hints (("Goal"
    :use (s14-aligned-running-store-bus-discharges-storage-and-health
          s14-store-serial-preparation-holds-the-completion-test
          (:instance s14-original-nonterminal-engine-frame-has-no-public-commit
            (ref (acl2::m5ds-serial-prepared rx ref))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-sample-ready
          m5ds-terminal-winner-input m5ds-source-commit (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-store-running-alignment-gives-the-canonical-cache-view
   (let ((view (m5d-vg-cursor-view prior)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
       (and (equal view (m5d-canonical-running view))
            (s14-progress-domain view))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
           m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-cache-write-enables-only-the-original-layer-bank-and-row
  (b* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view)) (ell (nth 7 view))
       (selected (and (equal pc (if v 39 38)) (equal bank (m5d-rkv-bank ell)))))
    (implies (and (bitp rx) (booleanp v) (bitp bank)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-rkv-store-event pc age))
      (and (m5d-kv-port-typing v bank prior rx)
           (equal (m5d-kv-probe-bit (m5d-kv-contact-enable v bank) prior rx)
                  (if selected 1 0))
           (implies selected
             (equal (m5d-kv-fitted-address v prior rx)
                    (m5d-kv-row ell (nth 8 view) (nth 4 view)))))))
  :hints (("Goal"
    :cases ((equal v t) (equal bank 0))
    :use (s14-store-running-alignment-gives-the-canonical-cache-view
          s14-legal-public-state-types-every-fitted-cache-write-port
          (:instance s14-aligned-original-running-clock-has-released-physical-permit (pins (list 1 rx)))
          (:instance s14-event-routed-one-pre (rst 1))
          (:instance m5d-physical-kv-port-authorizes-only-its-scheduled-store
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance m5d-physical-kv-write-selects-the-scheduled-row
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-canonical-running
          m5d-vg-uncancelled m5d-rkv-all-write-ports-typed m5d-rkv-store-event
          m5d-kv-write-selected m5d-rkv-bank bitp booleanp (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
