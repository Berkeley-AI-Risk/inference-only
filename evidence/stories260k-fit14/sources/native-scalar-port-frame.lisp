; Project the checked V2 storage masks onto the nine physical scalar ports.
(in-package "SV")

(include-book "native-joint-scalar-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-quiet-storage" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-ordinary-strobes" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-offslot-strobes" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-retire-sample" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reset-contact-bridge" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-quiet-scalar-masks-clear-every-scalar-lane
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                 (member-equal mask (list 0 (ash 1 93))))
     (and (natp mask)
          (equal (logbit (s14-scheduled-scratch-strobe-bit bank nil) mask) 0)
          (equal (logbit (s14-scheduled-scratch-strobe-bit bank t) mask) 0)))
   :hints (("Goal" :in-theory
           (union-theories '(assoc-equal member-equal (:e natp) (:e <)
             (:e s14-scheduled-scratch-strobe-bit) (:e ash) (:e logbit)
             (:e equal) (:e consp) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
             (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-fitted-scalar-ports-hold-on-parked-interior-and-offslot-masks
  (let ((mask (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                  (s14-public-native-pre prior rst rx)))
        (clock (s14-scalar-clock-word bank prior rst rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (member-equal mask (list 0 (ash 1 93))))
      (and (equal (car clock) 0) (equal (cadr clock) 0))))
  :hints (("Goal"
    :use (s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
          (:instance s14-quiet-scalar-masks-clear-every-scalar-lane
                     (mask (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                              (s14-public-native-pre prior rst rx)))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))

(defthmd s14-measured-parked-and-quiet-clocks-disable-the-nine-fitted-scalar-ports
  (let ((clock (s14-scalar-clock-word bank prior rst rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-fitted-owner-inputs-known prior rst rx)
                  (or (s14-effect-physical-engine-stopped prior rst rx)
                      (s14-effect-between-port-clocks prior rst rx)))
      (and (equal (car clock) 0) (equal (cadr clock) 0))))
  :hints (("Goal"
    :use (s14-fitted-scalar-ports-hold-on-parked-interior-and-offslot-masks
          s14-effect-observer-sees-only-the-actual-tape-enable-on-idle-or-clear
          s14-effect-real-busy-interior-slot-has-no-done-no-memory-reads-and-no-writes)
    :in-theory (union-theories '(s14-fitted-owner-inputs-known
                  member-equal (:e member-equal) (:e ash) (:e s14-native-strobe-catalog)
                  (:e equal) (:e endp) car-cons cdr-cons)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-terminal-scalar-mask-writes-best-and-holds-every-other-scalar
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (and (natp *s14-effect-retire-mask*)
          (equal (logbit (s14-scheduled-scratch-strobe-bit bank nil) *s14-effect-retire-mask*) 0)
          (equal (logbit (s14-scheduled-scratch-strobe-bit bank t) *s14-effect-retire-mask*)
                 (if (equal bank :best) 1 0))))
   :hints (("Goal" :in-theory
           (union-theories '(assoc-equal (:e natp) (:e <)
             (:e s14-scheduled-scratch-strobe-bit) (:e logbit)
             (:e equal) (:e consp) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
             (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-measured-terminal-retirement-writes-best-and-holds-the-other-eight-scalars
  (let ((clock (s14-scalar-clock-word bank prior rst rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-fitted-owner-inputs-known prior rst rx)
                  (s14-effect-native-retire-p prior rst rx))
      (and (equal (car clock) 0)
           (equal (cadr clock) (if (equal bank :best) 1 0)))))
  :hints (("Goal" :use (s14-terminal-scalar-mask-writes-best-and-holds-every-other-scalar
                         s14-retire-every-storage-bank-selects-the-two-transfers
                         s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes)
    :in-theory (theory 'minimal-theory) :do-not-induct t)))

(defthmd s14-measured-other-engine-age-disables-the-nine-scalar-ports
  (let ((clock (s14-scalar-clock-word bank prior 1 rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (bitp rx)
                  (member-equal pc (reverse (s14-native-enable-site-range 104)))
                  (s14-offslot-cursor-p pc (m5d-vg-cursor-view prior)))
      (and (equal (car clock) 0) (equal (cadr clock) 0))))
  :hints (("Goal"
    :use ((:instance s14-fitted-scalar-ports-hold-on-parked-interior-and-offslot-masks (rst 1))
          s14-offslot-real-104-site-sample-is-zero-on-the-age-reserved-for-the-other-engine-length)
    :in-theory (union-theories '(member-equal (:e ash) (:e equal) (:e bitp) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defun s14-scalar-fetch-mask-has-no-store-p (mask banks)
   (if (endp banks) t
     (and (equal (logbit (s14-scheduled-scratch-strobe-bit (caar banks) t) mask) 0)
          (s14-scalar-fetch-mask-has-no-store-p mask (cdr banks))))))

(local
 (defun s14-scalar-fetch-mask-catalog-p (sites)
   (if (endp sites) t
     (let ((site (car sites)))
       (and (natp (s14-fetch-table-mask site 0)) (natp (s14-fetch-table-mask site 4))
            (s14-scalar-fetch-mask-has-no-store-p (s14-fetch-table-mask site 0)
                                                  *s14-physical-scalar-registers*)
            (s14-scalar-fetch-mask-has-no-store-p (s14-fetch-table-mask site 4)
                                                  *s14-physical-scalar-registers*)
            (s14-scalar-fetch-mask-catalog-p (cdr sites)))))))

(local (assert-event (s14-scalar-fetch-mask-catalog-p *s14-effect-fetch-sites*)))

(local
 (defthmd s14-scalar-each-listed-fetch-mask-clears-its-scalar-write-bits
   (implies (and (member-equal site sites) (s14-scalar-fetch-mask-catalog-p sites))
     (and (natp (s14-fetch-table-mask site 0)) (natp (s14-fetch-table-mask site 4))
          (s14-scalar-fetch-mask-has-no-store-p (s14-fetch-table-mask site 0)
                                                *s14-physical-scalar-registers*)
          (s14-scalar-fetch-mask-has-no-store-p (s14-fetch-table-mask site 4)
                                                *s14-physical-scalar-registers*)))
   :hints (("Goal" :induct (s14-scalar-fetch-mask-catalog-p sites)
     :in-theory (union-theories '(s14-scalar-fetch-mask-catalog-p member-equal endp
                   (:e endp) car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(local
 (defthmd s14-scalar-zero-write-bit-of-a-bank-in-a-checked-fetch-mask
   (implies (and (assoc-eq bank banks) (s14-scalar-fetch-mask-has-no-store-p mask banks))
     (equal (logbit (s14-scheduled-scratch-strobe-bit bank t) mask) 0))
   :hints (("Goal" :induct (s14-scalar-fetch-mask-has-no-store-p mask banks)
     :in-theory (union-theories '(s14-scalar-fetch-mask-has-no-store-p assoc-equal endp
                   (:e endp) car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(defthmd s14-the-two-fitted-fetch-ages-can-read-but-cannot-overwrite-a-scalar
  (let ((clock (s14-scalar-clock-word bank prior 1 rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (member-equal site *s14-effect-fetch-sites*)
                  (or (equal layer 0) (equal layer 4))
                  (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                           (s14-public-native-pre prior 1 rx))
                         (s14-fetch-table-mask site layer)))
      (and (equal (car clock) (logbit (s14-scheduled-scratch-strobe-bit bank nil)
                                      (s14-fetch-table-mask site layer)))
           (equal (cadr clock) 0))))
  :hints (("Goal"
    :use ((:instance s14-scalar-each-listed-fetch-mask-clears-its-scalar-write-bits
                      (sites *s14-effect-fetch-sites*))
          (:instance s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes (rst 1)))
    :in-theory (union-theories '(s14-scalar-zero-write-bit-of-a-bank-in-a-checked-fetch-mask
                 (:e s14-scalar-fetch-mask-catalog-p) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-every-real-scalar-enable-is-in-the-checked-reset-contact-list
   (let ((lane (s14-scalar-native-lane bank)))
     (implies (assoc-eq bank *s14-physical-scalar-registers*)
       (and (stringp (nth 2 lane)) (stringp (nth 3 lane))
            (member-equal (nth 2 lane) *s14-reset-pre-zero*)
            (member-equal (nth 3 lane) *s14-reset-pre-zero*))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-native-lane) (:e nth)
                  (:e stringp) (:e member-equal) (:e consp) (:e equal)
                  (:e endp) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-listed-reset-contact-is-zero-in-the-real-snapshot
   (implies (and (stringp wire) (member-equal wire wires)
                 (s14-reset-check-contact-list wires 0 pre))
     (equal (svex-env-lookup wire pre) 0))
   :hints (("Goal" :induct (s14-reset-check-contact-list wires 0 pre)
     :in-theory (e/d (s14-reset-check-contact-list s14-reset-contact member-equal)
                    (svex-env-lookup))))))

(local
 (defthmd s14-the-two-minimum-reset-edges-quiet-the-scalar-contacts
   (implies (bitp rx)
     (s14-reset-check-contact-list *s14-reset-pre-zero* 0
       (mv-nth 1 (s14-native-minimum-half-clock nil 0 0 rx nil))))
   :hints (("Goal" :cases ((equal rx 0))
     :in-theory (union-theories '(bitp (:e s14-reset-check-contact-list)
                  (:e s14-native-minimum-half-clock) (:e mv-nth) (:e equal))
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-the-actual-scalar-reset-contact-list-retains-the-checked-zeroes
   (implies (bitp rx)
     (s14-reset-check-contact-list *s14-reset-pre-zero* 0
          (mv-nth 1 (s14-native-half-clock prior 0 0 rx nil))))
   :hints (("Goal"
     :use (s14-the-two-minimum-reset-edges-quiet-the-scalar-contacts
           (:instance s14-native-minimum-half-clock-is-sound
                      (lower nil) (level 0) (rst 0) (postp nil))
           (:instance s14-reset-list-stable-under-refinement
            (lo (mv-nth 1 (s14-native-minimum-half-clock nil 0 0 rx nil)))
            (hi (mv-nth 1 (s14-native-half-clock prior 0 0 rx nil)))
            (value 0) (wires *s14-reset-pre-zero*)))
     :in-theory (union-theories '(svex-env-<<=-empty (:e bitp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-physical-reset-holds-the-nine-scalar-cells-and-their-fetch-latches
  (let ((clock (s14-scalar-clock-word bank prior 0 rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx))
      (and (equal (car clock) 0) (equal (cadr clock) 0))))
  :hints (("Goal"
    :use (s14-every-real-scalar-enable-is-in-the-checked-reset-contact-list
          s14-the-actual-scalar-reset-contact-list-retains-the-checked-zeroes
          (:instance s14-listed-reset-contact-is-zero-in-the-real-snapshot
                     (wire (nth 2 (s14-scalar-native-lane bank)))
                     (wires *s14-reset-pre-zero*)
                     (pre (mv-nth 1 (s14-native-half-clock prior 0 0 rx nil))))
          (:instance s14-listed-reset-contact-is-zero-in-the-real-snapshot
                     (wire (nth 3 (s14-scalar-native-lane bank)))
                     (wires *s14-reset-pre-zero*)
                     (pre (mv-nth 1 (s14-native-half-clock prior 0 0 rx nil)))))
    :in-theory (union-theories '(s14-scalar-clock-word car-cons cdr-cons)
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
