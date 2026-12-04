; The first ordinary strobe bit is the token operand latch read enable.
(in-package "SV")

(include-book "native-ordinary-fetch-clock-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-strobes" :dir :fit14-fetch-data :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defun s14-token-fetch-mask-checked-p (cases)
   (if (endp cases) t
     (b* (((list pc age) (car cases))
          (expected (if (and (equal pc 1) (equal age 0)) 1 0)))
       (and (equal (logbit 0 (s14-ordinary-fetch-clock-table-mask pc age 0)) expected)
            (equal (logbit 0 (s14-ordinary-fetch-clock-table-mask pc age 4)) expected)
            (s14-token-fetch-mask-checked-p (cdr cases)))))))

(local (assert-event (s14-token-fetch-mask-checked-p (s14-ordinary-fetch-clock-cases 104))))

(local
 (defthmd s14-token-fetch-mask-site-matches-the-original-prefetch
   (implies (and (s14-token-fetch-mask-checked-p cases) (member-equal (list pc age) cases)
                 (or (equal layer 0) (equal layer 4)))
     (equal (logbit 0 (s14-ordinary-fetch-clock-table-mask pc age layer))
            (if (and (equal pc 1) (equal age 0)) 1 0)))
   :hints (("Goal" :induct (len cases)
     :in-theory (e/d (s14-token-fetch-mask-checked-p) (logbit s14-ordinary-fetch-clock-table-mask))))))

(local
 (defthmd s14-token-read-is-the-first-sampled-mask-digit
   (let* ((sample (s14-sampled-storage-strobes lanes pre))
          (read (s14-probe-bit (nth 2 (car lanes)) pre)))
     (implies (and (consp lanes) (natp sample))
       (and (bitp read) (equal (logbit 0 sample) read))))
   :hints (("Goal"
     :expand ((s14-sampled-storage-strobes lanes pre))
     :cases ((equal (s14-probe-bit (nth 2 (car lanes)) pre) 1))
     :use ((:instance s14-packed-strobe-bits (r (s14-probe-bit (nth 2 (car lanes)) pre))
              (w (s14-probe-bit (nth 3 (car lanes)) pre))
              (hi (s14-sampled-storage-strobes (cdr lanes) pre))))
     :in-theory (e/d (logbit bitp) (s14-sampled-storage-strobes s14-probe-bit logapp))
     :do-not-induct t))))

(local
 (defthmd s14-token-probe-is-the-physical-numeric-contact
   (let ((wire (nth 2 (s14-scalar-native-lane :token))))
     (implies (bitp (s14-probe-bit wire pre))
       (equal (svex-env-lookup wire pre) (s14-probe-bit wire pre))))
   :hints (("Goal" :in-theory (enable s14-probe-bit svex-env-lookup svex-env-boundp
        hons-get hons-assoc-equal 4vec-fix 4vec-p bitp svar-fix svar-p)))))

(local
 (defthmd s14-token-read-is-the-low-bit-of-the-actual-packed-strobes
   (let* ((pre (s14-public-native-pre prior 1 rx))
          (sample (s14-sampled-storage-strobes (s14-ordinary-fetch-clock-lanes) pre)))
     (implies (natp sample)
       (equal (car (s14-scalar-clock-word :token prior 1 rx)) (logbit 0 sample))))
   :hints (("Goal"
     :use ((:instance s14-token-read-is-the-first-sampled-mask-digit
              (lanes (s14-ordinary-fetch-clock-lanes)) (pre (s14-public-native-pre prior 1 rx)))
           (:instance s14-token-probe-is-the-physical-numeric-contact (pre (s14-public-native-pre prior 1 rx))))
     :in-theory (union-theories '(s14-scalar-clock-word s14-public-native-pre s14-native-observed-rise
           s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
           (:e s14-ordinary-fetch-clock-lanes) (:e s14-scalar-native-lane) (:e natp)
           (:e nth) (:e equal) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-the-fitted-token-read-strobe-selects-only-pc-one-at-age-zero
  (b* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1)))
      (equal (car (s14-scalar-clock-word :token prior 1 rx))
             (if (and (equal pc 1) (equal age 0)) 1 0))))
  :hints (("Goal"
    :use ((:instance s14-ordinary-fetch-clock-measures-the-actual-46-port-strobes (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates (pins (list 1 rx)))
          (:instance s14-ordinary-fetch-clock-case-covers-pc-and-age (n 104)
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
          (:instance s14-token-fetch-mask-site-matches-the-original-prefetch
             (cases (s14-ordinary-fetch-clock-cases 104))
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
             (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          (:instance s14-ordinary-fetch-clock-fitted-mask-is-natural
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref)))
             (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
          s14-token-read-is-the-low-bit-of-the-actual-packed-strobes)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-fetch-site-layer
          (:e s14-token-fetch-mask-checked-p) (:e s14-ordinary-fetch-clock-cases)
          (:e equal) (:e natp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
