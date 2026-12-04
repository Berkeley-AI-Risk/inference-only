; The active original cursor supplies the bounds used by the physical fetch decoder.
(in-package "SV")

(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-fetch-cache-sites-have-original-source-extents
   (and (equal (acl2::m5d-pc-dim 38 ell pos 0) 32)
        (equal (acl2::m5d-pc-dim 39 ell pos 0) 32)
        (equal (acl2::m5d-pc-dim 43 ell pos 0) 8)
        (equal (acl2::m5d-pc-dim 51 ell pos 0) 8)
        (equal (acl2::m5d-pc-dim 43 ell pos 1) (1+ (nfix pos)))
        (equal (acl2::m5d-pc-dim 51 ell pos 1) (1+ (nfix pos))))
   :hints (("Goal"
     :in-theory
     (enable acl2::m5d-pc-dim acl2::m5d-source-block acl2::m5d-local-blocks acl2::m5d-layout
             acl2::m5d-region-blocks acl2::m5d-source-region acl2::tp-layer acl2::tp-attend
             acl2::tp-project acl2::tp-rms acl2::tp-rope acl2::tp-block nthcdr)
     :do-not-induct t))))

(local
 (defthmd s14-live-original-cursor-satisfies-the-fitted-fetch-coordinates
   (let ((pc (nth 2 view)) (age (nth 3 view))
         (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
     (implies (and (s14-progress-domain view)
                   (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
       (and (natp pc) (< pc 104) (s14-fetch-source-cursor-p pc age view))))
   :hints (("Goal"
     :use ((:instance s14-fetch-cache-sites-have-original-source-extents
             (ell (nth 7 view)) (pos (nth 8 view))))
     :cases ((equal (nth 2 view) 38) (equal (nth 2 view) 39)
             (equal (nth 2 view) 43) (equal (nth 2 view) 51))
     :in-theory (e/d (s14-progress-domain acl2::m5d-live-coordinate-p
                     acl2::m5d-hardware-coordinate-p s14-fetch-source-cursor-p)
                    (s14-progress-decode acl2::m5d-pc-dim acl2::m5d-pc-slot))
     :do-not-induct t))))

(defthmd s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (natp pc) (< pc 104) (s14-fetch-source-cursor-p pc age view)
           (equal age (nfix (acl2::tp-get :age ref))))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-live-original-cursor-satisfies-the-fitted-fetch-coordinates
            (view (m5d-vg-cursor-view prior))))
    :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::nfix-when-natp)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
