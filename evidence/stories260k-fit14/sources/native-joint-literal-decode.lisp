; Bind the fitted coordinates to the literal service reference's current block and index.
(in-package "SV")

(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)

(local
 (defthmd s14-naturally-indexed-original-reference-decodes-its-current-source-block
   (let ((h (list 1 0 pc age i j k ell pos limit)))
     (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                   (acl2::m5d-engine-valid rom ref)
                   (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor h)))
       (equal (acl2::s14-cold-current-decode ref)
              (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                 (acl2::m5d-pc-index pc ell pos i j k)))))
   :hints (("Goal"
     :use ((:instance acl2::m5d-source-current-block-and-extents
              (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
     :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-engine-valid
                      acl2::m5d-reference-cursor acl2::m5d-logical-cursor
                      acl2::m5d-pc-index acl2::m5d-pc-dim acl2::m5d-within-block
                      acl2::m5d-body-width acl2::s14-cold-current-decode)
                     (acl2::m5d-source-block acl2::m5d-remaining-plan acl2::m5d-layout
                      acl2::m5d-flat-index acl2::m5d-hardware-coordinate-p acl2::m5d-inflight
                      acl2::m5d-pc-slot acl2::tp-get acl2::tp-count acl2::tp-slot acl2::tp-decode))
     :do-not-induct t))))

(defthmd s14-joint-running-service-reference-decodes-the-current-fitted-coordinate
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (equal (acl2::s14-cold-current-decode ref)
             (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                (acl2::m5d-pc-index pc ell pos i j k)))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-naturally-indexed-original-reference-decodes-its-current-source-block
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
                m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running
                car-cons cdr-cons (:e car) (:e cdr) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
