(in-package "SV")

(include-book "native-ordinary-fetch-clock-mask" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-ordinary-fetch-hold-pins" :dir :fit14-ordinary-hold
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-strobes" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defun s14-ordinary-fetch-clock-bank-bits-match-p (banks pc age layer)
   (if (endp banks) t
     (let* ((bank (car banks))
            (mask (s14-ordinary-fetch-clock-table-mask pc age layer))
            (bit (s14-scheduled-scratch-strobe-bit bank nil)))
       (and (equal (logbit bit mask)
                   (if (member-eq bank (s14-operand-fetch-banks-at-age pc age)) 1 0))
            (s14-ordinary-fetch-clock-bank-bits-match-p (cdr banks) pc age layer))))))

(local
 (defun s14-ordinary-fetch-clock-all-table-bits-match-p (cases)
   (if (endp cases) t
     (let ((pc (caar cases)) (age (cadar cases)))
       (and (s14-ordinary-fetch-clock-bank-bits-match-p *s14-effect-banks* pc age 0)
            (s14-ordinary-fetch-clock-bank-bits-match-p *s14-effect-banks* pc age 4)
            (s14-ordinary-fetch-clock-all-table-bits-match-p (cdr cases)))))))

(local (assert-event (s14-ordinary-fetch-clock-all-table-bits-match-p (s14-ordinary-fetch-clock-cases 104))))

(local
 (defthmd s14-ordinary-fetch-clock-site-bits-match
   (implies (and (s14-ordinary-fetch-clock-all-table-bits-match-p cases)
                 (member-equal (list pc age) cases)
                 (or (equal layer 0) (equal layer 4)))
     (s14-ordinary-fetch-clock-bank-bits-match-p *s14-effect-banks* pc age layer))
   :hints (("Goal" :induct (len cases)
     :in-theory (e/d (s14-ordinary-fetch-clock-all-table-bits-match-p)
                     (s14-ordinary-fetch-clock-bank-bits-match-p))))))

(local
 (defthmd s14-ordinary-fetch-clock-one-table-bit-matches-its-schedule
   (implies (and (s14-ordinary-fetch-clock-bank-bits-match-p banks pc age layer)
                 (member-equal bank banks))
     (equal (logbit (s14-scheduled-scratch-strobe-bit bank nil)
                    (s14-ordinary-fetch-clock-table-mask pc age layer))
            (if (member-eq bank (s14-operand-fetch-banks-at-age pc age)) 1 0)))
   :hints (("Goal" :induct (len banks)
     :in-theory (e/d (s14-ordinary-fetch-clock-bank-bits-match-p)
                 (s14-operand-fetch-banks-at-age logbit))))))

(local
 (defthmd s14-ordinary-fetch-clock-bit-at-offset-zero
   (implies (and (bitp r) (bitp w) (natp hi))
     (equal (logbit 0 (logapp 2 (+ r (* 2 w)) hi)) r))
   :hints (("Goal" :cases ((equal r 1) (equal w 1))
     :in-theory (enable logbit bitp bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-ordinary-fetch-clock-bit-above-offset-zero
   (implies (natp i) (equal (logbit (+ 2 i) (logapp 2 data hi)) (logbit i hi)))
   :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-ordinary-fetch-clock-bit-of-a-known-strobe
   (let ((row (assoc-eq bank lanes))
         (sample (s14-sampled-storage-strobes lanes pre)))
     (implies (and row (natp sample))
       (equal (s14-probe-bit (nth 2 row) pre)
              (logbit (* 2 (s14-scratch-lane-position bank lanes)) sample))))
   :hints (("Goal" :induct (s14-scratch-lane-position bank lanes)
     :expand ((s14-sampled-storage-strobes lanes pre))
     :in-theory (e/d (s14-scratch-lane-position s14-sampled-storage-strobes assoc-equal
                     s14-ordinary-fetch-clock-bit-at-offset-zero
                     s14-ordinary-fetch-clock-bit-above-offset-zero)
                    (logbit s14-probe-bit logapp nth bitp))))))

(local
 (defthm s14-ordinary-fetch-clock-lane-is-in-the-ordinary-prefix
   (implies (member-eq bank *s14-effect-banks*)
     (and (assoc-eq bank (s14-ordinary-fetch-clock-lanes))
          (equal (assoc-eq bank (s14-ordinary-fetch-clock-lanes))
                 (s14-ordinary-fetch-lane bank))
          (equal (s14-scratch-lane-position bank (s14-ordinary-fetch-clock-lanes))
                 (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*))
          (stringp (nth 2 (s14-ordinary-fetch-lane bank)))))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(s14-ordinary-fetch-lane member-equal assoc-equal
             s14-scratch-lane-position (:e s14-ordinary-fetch-clock-lanes)
             (:e s14-scalar-native-lane) (:e s14-native-scratch-row) (:e nth) (:e len)
             (:e stringp) (:e consp) (:e equal) (:e endp) (:e binary-+) car-cons cdr-cons)
          (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-ordinary-fetch-clock-probe-one-is-the-real-contact
   (implies (and (svex-env-p pre) (stringp wire)
                 (equal (s14-probe-bit wire pre) 1))
     (equal (svex-env-lookup wire pre) 1))
   :hints (("Goal" :cases ((hons-assoc-equal wire pre))
     :in-theory (enable s14-probe-bit hons-get svex-env-lookup svar-fix bitp)))))

(local
 (defthmd s14-ordinary-fetch-clock-read-bit-is-the-double-lane-index
   (equal (s14-scheduled-scratch-strobe-bit bank nil)
          (* 2 (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*)))
   :hints (("Goal" :in-theory (enable s14-scheduled-scratch-strobe-bit)))))

(defthm s14-ordinary-fetch-selected-clock-asserts-its-own-native-read-enable
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (pre (s14-public-native-pre prior 1 rx))
       (lane (s14-ordinary-fetch-lane bank)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1))
                  (member-eq bank *s14-effect-banks*)
                  (member-eq bank (s14-operand-fetch-banks-at-age pc age)))
      (and (equal (s14-probe-bit (nth 2 lane) pre) 1)
           (implies (assoc-eq bank *s14-physical-scalar-registers*)
             (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1))
           (implies (assoc-eq bank acl2::*s14-scratch-layout*)
             (equal (s14-scratch-sampled-read-enable bank prior rx) 1)))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance s14-ordinary-fetch-clock-measures-the-actual-46-port-strobes (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates (pins (list 1 rx)))
          (:instance s14-ordinary-fetch-clock-case-covers-pc-and-age (n 104)
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
          (:instance s14-ordinary-fetch-clock-site-bits-match (cases (s14-ordinary-fetch-clock-cases 104))
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-ordinary-fetch-clock-one-table-bit-matches-its-schedule (banks *s14-effect-banks*)
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-ordinary-fetch-clock-fitted-mask-is-natural
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-ordinary-fetch-clock-bit-of-a-known-strobe
            (lanes (s14-ordinary-fetch-clock-lanes)) (pre (s14-public-native-pre prior 1 rx)))
          s14-ordinary-fetch-clock-lane-is-in-the-ordinary-prefix
          s14-ordinary-fetch-catalog-matches-the-physical-response-banks
          s14-fetch-before-and-after-are-native-contact-environments
          (:instance s14-ordinary-fetch-clock-probe-one-is-the-real-contact
            (wire (nth 2 (s14-ordinary-fetch-lane bank))) (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-event-routed-one-pre (rst 1)))
    :in-theory (union-theories '(s14-fetch-site-layer s14-joint-public-and-storage-alignment
          s14-intake-ordinarily-signed-role-p s14-intake-response-bank-p s14-ordinary-fetch-lane
          s14-scalar-clock-word s14-scratch-sampled-read-enable
          s14-ordinary-fetch-clock-read-bit-is-the-double-lane-index (:e natp)
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e equal)
          (:e s14-ordinary-fetch-clock-all-table-bits-match-p) (:e s14-ordinary-fetch-clock-cases)
          acl2::unicity-of-0 acl2::fix car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
