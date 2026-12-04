; Derive the sampled read enable and original operand before using the PROM data.
(in-package "SV")

(include-book "native-reached-rom-clock-shape" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(local
 (defthmd s14-rom-position-filter-selects-the-template-descriptors
   (implies (and (member-eq bank '(:weights :rotary))
                 (s14-fetch-history-template-arguments-p operands))
     (equal (s14-fetch-history-bank-arguments bank
              (s14-fetch-history-positions (append (s14-delivery-roles operands) nil)
                (acl2::tp-args operands env ram rom tape)))
            (acl2::tp-args (s14-fetch-operands-of-bank bank operands) env ram rom tape)))
   :hints (("Goal"
     :induct (len operands)
     :in-theory (e/d (s14-fetch-operands-of-bank s14-fetch-history-bank-arguments
             s14-fetch-history-positions s14-fetch-history-template-arguments-p
             s14-delivery-roles s14-delivery-role s14-role-name s14-read-bank acl2::tp-args
             member-equal)
            (acl2::tp-address acl2::tp-read acl2::tp-index s14-operand-expression signed-byte-p))))))

(local
 (defthmd s14-original-nonindexed-rom-transaction-selects-the-template-argument
   (implies (and (member-eq bank '(:weights :rotary))
                 (s14-fetch-history-template-arguments-p (cddr ins))
                 (not (member-eq (car ins) '(:embed :lut))))
     (equal (s14-fetch-history-bank-arguments bank
              (s14-fetch-history-positions (s14-delivery-program-roles ins)
                (cadr (acl2::tp-transaction (list ins env) ram rom tape))))
            (acl2::tp-args (s14-fetch-operands-of-bank bank (cddr ins)) env ram rom tape)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-delivery-program-roles acl2::tp-transaction member-equal
           s14-rom-position-filter-selects-the-template-descriptors
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-age-zero-rom-position-is-the-single-original-argument
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (ins (nth pc *s14-pc-insns*))
       (arg (car (s14-fetch-operands-of-bank bank (cddr ins))))
       (where (s14-fetch-clock-template-rom-address arg prior))
       (value (acl2::tp-read where (acl2::tp-get :ram ref)
                    (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref))))
    (implies (and (natp pc) (< pc 104) (s14-fetch-reference-cursor-aligned-p prior ref)
                  (member-eq bank '(:weights :rotary))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc 0)))
      (equal (s14-fetch-history-bank-arguments bank (s14-fetch-history-positions-at-clock prior ref))
             (list (list where value)))))
  :hints (("Goal"
    :use (s14-fetch-history-aligned-phase-has-the-literal-template-transaction
          (:instance s14-fetch-history-every-observed-site-has-its-exact-literal-roles
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-selected-rom-clock-follows-the-original-template-and-phase
            (age 0) (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-original-nonindexed-rom-transaction-selects-the-template-argument
            (ins (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-pc-insns*))
            (env (s14-entry-locals (nth 4 (m5d-vg-cursor-view prior)) (nth 5 (m5d-vg-cursor-view prior))
                   (nth 6 (m5d-vg-cursor-view prior)) (nth 7 (m5d-vg-cursor-view prior))
                   (nth 8 (m5d-vg-cursor-view prior))))
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-fetch-history-positions-at-clock s14-selected-entry-decoded-op
          s14-fetch-clock-template-rom-address s14-issued-rom-index s14-entry-locals acl2::tp-args
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-reached-rom-clock-lane-index (bank number)
  (if (eq bank :weights) (+ 27 (nfix number)) 43))

(local
 (defthmd s14-rom-clock-lane-index-is-natural
   (natp (s14-reached-rom-clock-lane-index bank number))
   :hints (("Goal" :in-theory (enable s14-reached-rom-clock-lane-index natp nfix)))))

(local
 (defthmd s14-rom-clock-site-has-three-literal-fields
   (and (equal (nth 0 (list pc age number)) pc)
        (equal (nth 1 (list pc age number)) age)
        (equal (nth 2 (list pc age number)) number))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthmd s14-rom-clock-index-is-the-original-fitted-lane
   (equal (nth (s14-reached-rom-clock-lane-index bank number) acl2::*s14-native-event-lanes*)
          (if (eq bank :weights) (s14-fetch-weight-lane number) (s14-fetch-rotary-lane)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-reached-rom-clock-lane-index
           s14-fetch-weight-lane (:e s14-fetch-rotary-lane) (:e nth) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defun s14-rom-clock-site-mask-check (site bank)
   (let* ((pc (nth 0 site)) (age (nth 1 site)) (number (nth 2 site))
          (index (s14-reached-rom-clock-lane-index bank number))
          (lane (nth index acl2::*s14-native-event-lanes*))
          (mask0 (s14-fetch-table-mask site 0)) (mask4 (s14-fetch-table-mask site 4)))
     (implies (member-eq bank (s14-operand-fetch-banks-at-age pc age))
       (and (natp number) (implies (eq bank :weights) (< number 16))
            (natp index) (< index (len acl2::*s14-native-event-lanes*))
            (consp lane) (eq (car lane) bank)
            (natp mask0) (natp mask4)
            (logbitp (* 2 index) mask0) (logbitp (* 2 index) mask4))))))

(local
 (defun s14-rom-clock-site-masks-check (sites)
   (if (endp sites) t
     (and (s14-rom-clock-site-mask-check (car sites) :weights)
          (s14-rom-clock-site-mask-check (car sites) :rotary)
          (s14-rom-clock-site-masks-check (cdr sites))))))

(local
 (defthmd s14-rom-clock-dispatch-table-includes-its-physical-rom-read
   (implies (and (s14-rom-clock-site-masks-check sites) (member-equal site sites))
     (and (s14-rom-clock-site-mask-check site :weights)
          (s14-rom-clock-site-mask-check site :rotary)))
   :hints (("Goal"
     :induct (len sites)
     :in-theory (union-theories '((:induction len) s14-rom-clock-site-masks-check
           member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-selected-rom-read-bit-is-in-the-reviewed-port-mask
   (b* ((number (nth 2 site)) (index (s14-reached-rom-clock-lane-index bank number))
        (lane (nth index acl2::*s14-native-event-lanes*))
        (mask (s14-fetch-table-mask site (s14-fetch-site-layer view))))
     (implies (and (member-equal site *s14-effect-fetch-sites*)
                   (or (eq bank :weights) (eq bank :rotary))
                   (member-eq bank (s14-operand-fetch-banks-at-age (nth 0 site) (nth 1 site))))
       (and (natp number) (implies (eq bank :weights) (< number 16))
            (natp index) (< index (len acl2::*s14-native-event-lanes*))
            (consp lane) (eq (car lane) bank) (natp mask) (logbitp (* 2 index) mask))))
   :hints (("Goal"
     :use ((:instance s14-rom-clock-dispatch-table-includes-its-physical-rom-read
             (sites *s14-effect-fetch-sites*)))
     :in-theory (union-theories '(s14-rom-clock-site-mask-check s14-fetch-site-layer
           s14-rom-clock-lane-index-is-natural
           (:e s14-rom-clock-site-masks-check) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-rom-clock-known-mask-reads-the-first-bit
   (implies (and (bitp r) (bitp w) (natp hi))
     (equal (logbit 0 (logapp 2 (+ r (* 2 w)) hi)) r))
   :hints (("Goal" :cases ((equal r 1) (equal w 1))
     :in-theory (enable logbit bitp bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-rom-clock-known-mask-keeps-the-higher-bits
   (implies (natp i) (equal (logbit (+ 2 i) (logapp 2 data hi)) (logbit i hi)))
   :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-rom-clock-known-mask-reads-the-actual-lane
   (let ((sample (s14-sampled-storage-strobes lanes pre)))
     (implies (and (natp index) (< index (len lanes)) (natp sample))
       (equal (s14-probe-bit (nth 2 (nth index lanes)) pre)
              (logbit (* 2 index) sample))))
   :hints (("Goal" :induct (nth index lanes)
     :in-theory (e/d (s14-sampled-storage-strobes nth natp
                     s14-rom-clock-known-mask-reads-the-first-bit
                     s14-rom-clock-known-mask-keeps-the-higher-bits)
                    (s14-probe-bit logapp logbit bitp))))))

(local
 (defthmd s14-rom-clock-physical-lane-is-a-member-of-the-sampled-catalog
   (implies (and (natp index) (< index (len lanes)))
     (member-equal (nth index lanes) lanes))
   :hints (("Goal" :induct (nth index lanes) :in-theory (enable nth len natp member-equal)))))

(defthmd s14-selected-rom-clock-enables-its-real-sampled-lane
  (b* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view))
       (base (s14-public-native-base 1 rx prior)) (pre (s14-public-native-pre prior 1 rx))
       (number (s14-fetch-bank-at-board-cut pc age base))
       (lane (if (eq bank :weights) (s14-fetch-weight-lane number) (s14-fetch-rotary-lane))))
    (implies (and (or (eq bank :weights) (eq bank :rotary)) (natp pc) (< pc 104)
                  (or (equal age 0) (equal age 1))
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age))
                  (s14-fetch-source-cursor-p pc age view)
                  (s14-fetch-selected-field-known-p pc age base)
                  (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (m5d-vg-uncancelled prior rx))
      (and (member-equal lane acl2::*s14-native-event-lanes*) (eq (car lane) bank)
           (equal (s14-probe-bit (nth 2 lane) pre) 1)
           (natp number) (implies (eq bank :weights) (< number 16)))))
  :hints (("Goal"
    :use ((:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior))))
          (:instance s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                     (nth 3 (m5d-vg-cursor-view prior)) prior rx)))
          (:instance s14-selected-rom-read-bit-is-in-the-reviewed-port-mask
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                     (nth 3 (m5d-vg-cursor-view prior)) prior rx))
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-rom-clock-known-mask-reads-the-actual-lane
            (index (s14-reached-rom-clock-lane-index bank
                     (s14-fetch-bank-at-board-cut (nth 2 (m5d-vg-cursor-view prior))
                       (nth 3 (m5d-vg-cursor-view prior)) (s14-public-native-base 1 rx prior))))
            (lanes acl2::*s14-native-event-lanes*) (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-rom-clock-physical-lane-is-a-member-of-the-sampled-catalog
            (index (s14-reached-rom-clock-lane-index bank
                     (s14-fetch-bank-at-board-cut (nth 2 (m5d-vg-cursor-view prior))
                       (nth 3 (m5d-vg-cursor-view prior)) (s14-public-native-base 1 rx prior))))
            (lanes acl2::*s14-native-event-lanes*))
          (:instance s14-event-routed-one-pre (rst 1)))
    :in-theory (union-theories '(s14-fetch-determined-site s14-fetch-pinned-site-p
          s14-rom-clock-site-has-three-literal-fields s14-rom-clock-index-is-the-original-fitted-lane
          s14-rom-clock-lane-index-is-natural
          m5d-vg-uncancelled logbit (:e nth) (:e cdr) (:e zp) (:e equal)
          (:e member-equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
