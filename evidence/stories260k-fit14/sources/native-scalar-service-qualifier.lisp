; Establish the scalar preconditions on the literal fitted service clock.
(in-package "SV")

(include-book "native-scalar-port-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-store-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-original-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-terminal-effects" :dir :fit14-terminal :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-m1-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-retained-scalar-destination-matches-the-scheduled-bank-p (bank prior rom ref)
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (destination (cadr (nth pc *s14-pc-insns*))))
    (equal (equal (nth 2 (s14-scratch-original-txn rom ref)) (list bank))
           (and destination (equal (car destination) bank)))))

(defund s14-scalar-service-result-cut-p (bank pins prior rom ref)
  (let* ((tx (s14-scratch-original-txn rom ref))
         (pre (s14-public-native-pre prior 1 (cadr pins))))
    (implies (and (s14-scratch-original-write-clock rom ref)
                  (equal (nth 2 tx) (list bank)))
      (equal (s14-native-store-result-projection 64 pre) (loghead 64 (nth 3 tx))))))

(local
 (defthmd s14-scalar-frame-original-running-owners-type-the-port-sample
   (implies (and (bitp rx)
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
     (and (s14-fitted-owner-inputs-known prior 1 rx)
          (equal (svex-env-lookup "chip/service/busy_Z" (s14-public-native-pre prior 1 rx)) 1)
          (equal (car (m5d-vg-cursor-view prior)) 1)
          (equal (cadr (m5d-vg-cursor-view prior)) 0)
          (natp (nth 2 (m5d-vg-cursor-view prior)))
          (< (nth 2 (m5d-vg-cursor-view prior)) 104)
          (natp (nth 3 (m5d-vg-cursor-view prior)))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original (pins (list 1 rx)))
           s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
           (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref))
           (:instance s14-event-original-running-service-establishes-the-actual-public-controls (s ref))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
                  s14-native-legal-control-statep s14-progress-domain unsigned-byte-p integer-range-p natp
                  nth (:e nth) (:e zp) (:e bitp) (:e equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t))))

(local
 (defthmd s14-scalar-frame-all-ordinary-store-ages-are-seven-or-127
   (or (equal (car (s14-effect-store-site pc)) 7)
       (equal (car (s14-effect-store-site pc)) 127))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-store-site car-cons cdr-cons (:e equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scalar-frame-site-range-contains-each-in-range-pc
   (implies (and (natp pc) (natp limit) (< pc limit))
     (member-equal pc (s14-native-enable-site-range limit)))
   :hints (("Goal" :induct (s14-native-enable-site-range limit)
      :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-scalar-frame-has-a-checked-offslot-when-the-other-age-is-inapplicable
   (let ((age (nth 3 (m5d-vg-cursor-view prior)))
         (pc (nth 2 (m5d-vg-cursor-view prior))))
     (implies (and (natp pc) (< pc 104) (equal (car (m5d-vg-cursor-view prior)) 1)
                   (or (equal age 7) (equal age 127))
                   (not (equal age (car (s14-effect-store-site pc)))))
       (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
            (s14-offslot-cursor-p pc (m5d-vg-cursor-view prior)))))
   :hints (("Goal"
     :use ((:instance s14-scalar-frame-site-range-contains-each-in-range-pc
                      (pc (nth 2 (m5d-vg-cursor-view prior))) (limit 104))
           (:instance s14-scalar-frame-all-ordinary-store-ages-are-seven-or-127
                      (pc (nth 2 (m5d-vg-cursor-view prior)))))
     :in-theory (e/d (s14-offslot-cursor-p s14-offslot-age)
                    (s14-effect-store-site m5d-vg-cursor-view s14-native-enable-site-range))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scalar-frame-busy-interior-clock-is-sampled-at-the-original-age
   (let* ((pre (s14-public-native-pre prior 1 rx))
          (age (nth 3 (m5d-vg-cursor-view prior))))
     (implies (and (s14-fitted-owner-inputs-known prior 1 rx)
                   (equal (svex-env-lookup "chip/service/busy_Z" pre) 1)
                   (natp age)
                   (s14-effect-between-memory-ages age))
        (s14-effect-between-port-clocks prior 1 rx)))
   :hints (("Goal"
     :use ((:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field
                      (key :age)))
     :in-theory (union-theories '(s14-effect-between-port-clocks s14-snapshot-classify-strobes
                  (:e s14-effect-coordinate-index) (:e strip-cars) (:e member-equal)
                  (:e equal) (:e integerp))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-the-nonport-ages-are-interior
   (implies (and (not (equal age 0)) (not (equal age 1))
                 (not (equal age 7)) (not (equal age 127)))
     (s14-effect-between-memory-ages age))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-between-memory-ages member-equal
                    (:e equal) (:e endp) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-running-fitted-clock-with-no-original-store-has-no-scalar-write
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior))
         (age (nth 3 view)) (pc (nth 2 view)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (s14-scratch-original-write-clock rom ref))
                  (implies (or (equal age 0) (equal age 1))
                    (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))))
      (equal (cadr (s14-scalar-clock-word bank prior 1 rx)) 0)))
  :hints (("Goal"
    :cases ((equal (nth 3 (m5d-vg-cursor-view prior)) 0) (equal (nth 3 (m5d-vg-cursor-view prior)) 1)
            (equal (nth 3 (m5d-vg-cursor-view prior)) 7) (equal (nth 3 (m5d-vg-cursor-view prior)) 127))
    :use (s14-scalar-frame-original-running-owners-type-the-port-sample
          (:instance s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age (pins (list 1 rx)))
          (:instance s14-aligned-running-fetch-clock-has-the-original-instruction-mask (pins (list 1 rx)))
          (:instance s14-the-two-fitted-fetch-ages-can-read-but-cannot-overwrite-a-scalar
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                    (nth 3 (m5d-vg-cursor-view prior)) prior rx))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          s14-scalar-frame-busy-interior-clock-is-sampled-at-the-original-age
          (:instance s14-the-nonport-ages-are-interior (age (nth 3 (m5d-vg-cursor-view prior))))
          s14-scalar-frame-has-a-checked-offslot-when-the-other-age-is-inapplicable
          (:instance s14-measured-parked-and-quiet-clocks-disable-the-nine-fitted-scalar-ports (rst 1))
          (:instance s14-measured-other-engine-age-disables-the-nine-scalar-ports
                     (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
                  (:e endp) (:e bitp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(local
 (defthmd s14-scalar-frame-terminal-cursor-has-the-original-best-address
   (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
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

(defthmd s14-running-store-enables-exactly-its-one-original-scalar-destination
  (let* ((pins (list 1 rx))
         (terminal (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scratch-original-write-clock rom ref)
                  (implies (not terminal)
                    (s14-retained-scalar-destination-matches-the-scheduled-bank-p bank prior rom ref)))
      (equal (cadr (s14-scalar-clock-word bank prior 1 rx))
             (if (equal (nth 2 (s14-scratch-original-txn rom ref)) (list bank)) 1 0))))
  :hints (("Goal"
    :cases ((s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))
    :use (s14-scalar-frame-terminal-cursor-has-the-original-best-address
          s14-scalar-frame-original-running-owners-type-the-port-sample
          (:instance s14-aligned-nonterminal-scalar-write-strobe-selects-the-original-template-bank
                     (pins (list 1 rx)))
          (:instance s14-measured-terminal-retirement-writes-best-and-holds-the-other-eight-scalars (rst 1)))
    :in-theory (union-theories '(s14-retained-scalar-destination-matches-the-scheduled-bank-p
                  cons-equal (:e car) (:e cdr) (:e equal) (:e assoc-equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-derived-scalar-width-fits-the-original-carrier
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (and (natp (s14-scalar-m1-width bank)) (<= (s14-scalar-m1-width bank) 64)))
   :hints (("Goal" :in-theory
     (union-theories '(assoc-equal (:e s14-scalar-m1-width) (:e natp) (:e <)
                      (:e equal) (:e consp) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                     (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-low-scalar-part-of-the-common-result-keeps-the-original-lane
   (implies (and (natp width) (<= width 64))
     (equal (4vec-concat width (loghead 64 value) 0) (loghead width value)))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec
                                    bitops::loghead-of-loghead-2)))))

(defthmd s14-aligned-running-clock-qualifies-each-original-scalar-cell
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                  (equal pins (list 1 rx))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (implies (or (equal age 0) (equal age 1))
                    (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
                  (implies (and (s14-scratch-original-write-clock rom ref)
                                (not (s14-event-cursor-can-complete view)))
                    (s14-retained-scalar-destination-matches-the-scheduled-bank-p bank prior rom ref))
                  (s14-scalar-service-result-cut-p bank pins prior rom ref))
      (s14-scalar-qualified-original-clock bank prior rx rom ref)))
  :hints (("Goal"
    :cases ((s14-scratch-original-write-clock rom ref))
    :use (s14-aligned-running-original-scalar-frame-has-a-typed-literal-transaction
          (:instance s14-running-fitted-clock-with-no-original-store-has-no-scalar-write (rx (cadr pins)))
          (:instance s14-running-store-enables-exactly-its-one-original-scalar-destination (rx (cadr pins)))
          (:instance s14-the-real-scalar-store-word-is-the-low-width-of-the-common-result-bus
                     (rst 1) (rx (cadr pins)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          s14-derived-scalar-width-fits-the-original-carrier)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
                  s14-scalar-qualified-original-clock s14-scalar-service-result-cut-p
                  s14-low-scalar-part-of-the-common-result-keeps-the-original-lane
                  (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-the-original-fetch-ages-select-the-exact-fitted-scalar-read
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (site (s14-fetch-determined-site pc age prior rx))
         (layer (s14-fetch-site-layer view))
         (clock (s14-scalar-clock-word bank prior 1 rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
      (and (equal (car clock) (logbit (s14-scheduled-scratch-strobe-bit bank nil)
                                      (s14-fetch-table-mask site layer)))
           (equal (cadr clock) 0))))
  :hints (("Goal"
    :use (s14-aligned-running-fetch-clock-has-the-original-instruction-mask
          (:instance s14-the-two-fitted-fetch-ages-can-read-but-cannot-overwrite-a-scalar
            (rx (cadr pins))
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                    (nth 3 (m5d-vg-cursor-view prior)) prior (cadr pins)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
