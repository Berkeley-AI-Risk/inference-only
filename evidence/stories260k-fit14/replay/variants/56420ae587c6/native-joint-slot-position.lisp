; An instruction keeps its physical coordinates until the original slot retires.
(in-package "SV")

(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-fitted-slot-coordinates (view)
  (list (nth 2 view) (nth 4 view) (nth 5 view) (nth 6 view)
        (nth 7 view) (nth 8 view) (nth 9 view)))

(local
 (defthmd s14-slot-coordinate-projection-ignores-the-clock-age
   (equal (s14-fitted-slot-coordinates
            (list 1 0 (nth 2 view) age (nth 4 view) (nth 5 view) (nth 6 view)
                  (nth 7 view) (nth 8 view) (nth 9 view)))
          (s14-fitted-slot-coordinates view))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fitted-slot-coordinates nth
                (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-aligned-live-service-has-the-original-age
   (let ((view (m5d-vg-cursor-view prior)))
     (implies (and (s14-joint-service-agrees rom prior phase ref)
                   (acl2::tp-get :plan ref))
       (and (equal view (m5d-canonical-running view))
            (s14-progress-domain view)
            (equal (nth 3 view) (acl2::tp-get :age ref)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
          m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
          acl2::m5d-reference-cursor acl2::m5d-logical-cursor
          nth (:e nth) (:e binary-+) (:e zp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-a-positive-target-age-keeps-the-frozen-slot-coordinates
   (let ((target (acl2::m5d-pc-target pc age i j k ell pos limit)))
     (implies (posp (nth 3 target))
       (equal target (list 1 0 pc (1+ age) i j k ell pos limit))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-pc-target acl2::m5d-pc-class nth
          (:e nth) (:e binary-+) (:e zp) (:e posp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-positive-successor-age-keeps-the-actual-slot-coordinates
  (b* ((next (s14-public-native-high prior (car pins) (cadr pins)))
       (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (acl2::tp-get :plan next-ref) (posp (acl2::tp-get :age next-ref)))
      (equal (s14-fitted-slot-coordinates (m5d-vg-cursor-view next))
             (s14-fitted-slot-coordinates (m5d-vg-cursor-view prior)))))
  :hints (("Goal"
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
          s14-aligned-live-service-has-the-original-age
          (:instance s14-slot-coordinate-projection-ignores-the-clock-age
            (view (m5d-vg-cursor-view prior)) (age (1+ (acl2::tp-get :age ref))))
          (:instance s14-aligned-live-service-has-the-original-age
            (prior (s14-public-native-high prior (car pins) (cadr pins)))
            (phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
            (ref (acl2::m5ds-next pins edge rom ref)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
            (rx (cadr pins)) (pc (nth 2 (m5d-vg-cursor-view prior)))
            (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-a-positive-target-age-keeps-the-frozen-slot-coordinates
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-service-sample-ready
          m5ds-running-storage-and-health m5d-rkv-healthy-clock
          m5d-canonical-running
          nth (:e nth) (:e binary-+) (:e zp) (:e equal)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
