; Read the B latch enable from the actual ordinary FETCH strobe, including zero.
(in-package "SV")

(include-book "native-ordinary-fetch-clock-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-b-read-strobe-low-pair
   (implies (and (bitp read) (bitp write) (natp high))
     (equal (logbit 0 (logapp 2 (+ read (* 2 write)) high)) read))
   :hints (("Goal" :cases ((equal read 1) (equal write 1))
     :in-theory (enable logbit bitp bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-b-read-strobe-rest-of-mask
   (implies (natp i) (equal (logbit (+ 2 i) (logapp 2 pair high)) (logbit i high)))
   :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logapp-split)))))

(local
 (defthmd s14-b-read-strobe-is-the-indexed-contact
   (let* ((row (assoc-eq :b lanes))
          (sample (s14-sampled-storage-strobes lanes pre)))
     (implies (and row (natp sample))
       (equal (s14-probe-bit (nth 2 row) pre)
              (logbit (* 2 (s14-scratch-lane-position :b lanes)) sample))))
   :hints (("Goal" :induct (s14-scratch-lane-position :b lanes)
     :expand ((s14-sampled-storage-strobes lanes pre))
     :in-theory (e/d (s14-scratch-lane-position s14-sampled-storage-strobes assoc-equal
                     s14-b-read-strobe-low-pair s14-b-read-strobe-rest-of-mask)
                    (logbit s14-probe-bit logapp nth bitp))))))

(local
 (defun s14-scheduled-b-fetch-bit-p (cases)
   (if (endp cases) t
     (b* (((list pc age) (car cases))
          (bit (s14-scheduled-scratch-strobe-bit :b nil))
          (expected (if (member-eq :b (s14-operand-fetch-banks-at-age pc age)) 1 0)))
       (and (equal (logbit bit (s14-ordinary-fetch-clock-table-mask pc age 0)) expected)
            (equal (logbit bit (s14-ordinary-fetch-clock-table-mask pc age 4)) expected)
            (s14-scheduled-b-fetch-bit-p (cdr cases)))))))

(local (assert-event (s14-scheduled-b-fetch-bit-p (s14-ordinary-fetch-clock-cases 104))))

(local
 (defthmd s14-scheduled-b-fetch-bit-matches-the-read-list
   (implies (and (s14-scheduled-b-fetch-bit-p cases)
                 (member-equal (list pc age) cases) (or (equal layer 0) (equal layer 4)))
     (equal (logbit (s14-scheduled-scratch-strobe-bit :b nil)
                    (s14-ordinary-fetch-clock-table-mask pc age layer))
            (if (member-eq :b (s14-operand-fetch-banks-at-age pc age)) 1 0)))
   :hints (("Goal" :induct (len cases)
     :in-theory (e/d (s14-scheduled-b-fetch-bit-p) (logbit s14-operand-fetch-banks-at-age))))))

(local
 (defthmd s14-physical-b-read-bit-is-the-numeric-probe
   (let ((name (nth 2 (s14-scalar-native-lane :b))))
     (implies (bitp (s14-probe-bit name pre))
       (equal (svex-env-lookup name pre) (s14-probe-bit name pre))))
   :hints (("Goal" :in-theory (enable s14-probe-bit svex-env-lookup svex-env-boundp
        hons-get hons-assoc-equal 4vec-fix 4vec-p bitp svar-fix svar-p)))))

(defthmd s14-a-reached-fetch-reads-b-exactly-when-the-original-source-list-selects-it
  (b* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1)))
      (equal (car (s14-scalar-clock-word :b prior 1 rx))
             (if (member-eq :b (s14-operand-fetch-banks-at-age pc age)) 1 0))))
  :hints (("Goal"
    :use ((:instance s14-ordinary-fetch-clock-measures-the-actual-46-port-strobes (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates (pins (list 1 rx)))
          (:instance s14-ordinary-fetch-clock-case-covers-pc-and-age (n 104)
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
          (:instance s14-scheduled-b-fetch-bit-matches-the-read-list (cases (s14-ordinary-fetch-clock-cases 104))
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-ordinary-fetch-clock-fitted-mask-is-natural
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-b-read-strobe-is-the-indexed-contact
            (lanes (s14-ordinary-fetch-clock-lanes)) (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-physical-b-read-bit-is-the-numeric-probe (pre (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-fetch-site-layer s14-joint-public-and-storage-alignment
          s14-scalar-clock-word s14-public-native-pre s14-native-observed-rise
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp)
          (:e binary-+) (:e equal) (:e natp) (:e bitp) (:e nth) (:e assoc-equal)
          (:e s14-ordinary-fetch-clock-lanes) (:e s14-scalar-native-lane)
          (:e s14-scheduled-scratch-strobe-bit) (:e s14-scratch-lane-position)
          (:e s14-scheduled-b-fetch-bit-p) (:e s14-ordinary-fetch-clock-cases) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
