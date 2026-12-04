(in-package "SV")
(include-book "routed-service-active" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthm m5ds-source-control-cursor-plan
 (equal (car (acl2::m5d-reference-cursor ref)) (acl2::tp-get :plan ref)) :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor)))))
(local (defthm m5ds-actual-source-valid-has-plan
 (implies (acl2::m5d-engine-valid rom ref) (consp (acl2::tp-get :plan ref))) :hints (("Goal" :in-theory (enable acl2::m5d-engine-valid))) :rule-classes nil))
(local (defthm m5ds-next-source-pipeline-fields
 (let* ((next (mv-nth 0 (acl2::tp-engine rom ref))) (plan (acl2::tp-get :plan next)))
  (implies (acl2::m5d-engine-valid rom ref)
      (and (equal (acl2::m5d-reference-cursor next) (acl2::m5d-next-program-cursor (acl2::m5d-reference-cursor ref)))
       (if plan (and (acl2::m5d-engine-valid rom next) (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))
                (equal (acl2::tp-get :cached next) (len (acl2::tp-get :tape ref)))))))
 :hints (("Goal" :use ((:instance acl2::m5d-pipeline-numerical-step (acl2::s ref) (acl2::rom rom))
    (:instance acl2::m5d-actual-engine-projected-one-clock (acl2::s ref) (acl2::rom rom))
    (:instance m5ds-actual-source-valid-has-plan (ref (mv-nth 0 (acl2::tp-engine rom ref)))))
    :in-theory (theory 'minimal-theory))) :rule-classes nil))

(defun m5ds-running-storage-and-health (rom prior ref rx)
 (b* ((s (m5d-vg-cursor-view prior)) ((list & & pc age i j k ell pos &) s))
  (and (m5d-rkv-healthy-clock prior rx) (m5d-rkv-all-write-ports-typed prior rx)
    (m5d-rkv-store-value-aligned pc age i j k ell pos (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref) prior rx))))
(local (defthmd m5ds-active-invariant-with-explicit-fields
 (let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (equal (m5d-vg-cursor-view prior) s) (acl2::tp-get :plan ref) (m5ds-cache-engine-invariant rom prior ref))
    (and (s14-progress-domain s) (acl2::m5d-engine-valid rom ref) (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor s))
         (equal (len (acl2::tp-get :tape ref)) (1+ limit))
         (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock s) prior (acl2::tp-get :ram ref)))))
 :hints (("Goal" :in-theory (union-theories '(m5ds-cache-engine-invariant m5d-active-state-p nth (:e binary-+) (:e zp) car-cons cdr-cons)
                           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-running-cut-with-explicit-fields
 (implies (and (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit)) (m5ds-running-storage-and-health rom prior ref rx))
   (and (m5d-rkv-healthy-clock prior rx) (m5d-rkv-all-write-ports-typed prior rx)
     (m5d-rkv-store-value-aligned pc age i j k ell pos (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref) prior rx)))
 :hints (("Goal" :in-theory (union-theories '(m5ds-running-storage-and-health car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-next-cursor-structural-fields
 (let ((next (acl2::m5d-pc-target pc age i j k ell pos limit)))
  (and (equal (nth 9 next) limit)
       (implies (equal (car next) 0)
           (and (equal (car (acl2::m5d-logical-cursor next)) nil) (equal (acl2::m5d-ordinal-at-clock next) (* 320 (1+ limit)))))))
 :hints (("Goal" :in-theory (e/d (acl2::m5d-pc-target acl2::m5d-logical-cursor acl2::m5d-ordinal-at-clock)
         (acl2::m5d-pc-class acl2::m5d-next-block-site acl2::m5d-remaining-plan acl2::m5d-cache-phase acl2::m5d-source-block acl2::m5d-layout)) :do-not-induct t))))
(local (defthmd m5ds-nfix-of-len (equal (nfix (len x)) (len x))))
(local (defthmd m5ds-explicit-native-running-step
 (let ((next (mv-nth 0 (acl2::tp-engine rom ref))) (high (s14-public-native-high prior 1 rx)))
  (implies (and (acl2::tp-get :plan ref) (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
                (m5ds-cache-engine-invariant rom prior ref) (m5ds-running-storage-and-health rom prior ref rx))
       (m5ds-cache-engine-invariant rom high next)))
 :hints (("Goal" :cases ((acl2::tp-get :plan (mv-nth 0 (acl2::tp-engine rom ref)))
                         (equal (car (acl2::m5d-pc-target pc age i j k ell pos limit)) 0))
  :use (m5ds-active-invariant-with-explicit-fields m5ds-running-cut-with-explicit-fields
        m5ds-decoded-target-stays-active-or-retires m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
        m5d-cold-native-cache-and-the-live-m1-engine-advance-together m5ds-next-source-pipeline-fields
        m5ds-next-cursor-structural-fields
        (:instance m5ds-active-next-plan (hw (acl2::m5d-pc-target pc age i j k ell pos limit)))
        (:instance m5ds-source-control-cursor-plan (ref (mv-nth 0 (acl2::tp-engine rom ref)))))
  :expand ((m5ds-cache-engine-invariant rom (s14-public-native-high prior 1 rx) (mv-nth 0 (acl2::tp-engine rom ref))))
  :in-theory (union-theories '(m5d-rkv-healthy-clock m5ds-nfix-of-len) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5ds-running-view-is-canonical
 (implies (and (acl2::tp-get :plan ref) (m5ds-cache-engine-invariant rom prior ref))
  (equal (m5d-canonical-running (m5d-vg-cursor-view prior)) (m5d-vg-cursor-view prior)))
 :hints (("Goal" :in-theory (union-theories '(m5ds-cache-engine-invariant m5d-active-state-p) (theory 'minimal-theory))))))
(defthmd m5ds-real-running-and-retiring-clock-preserves-the-physical-cache-and-model-cursor
 (implies (and (acl2::tp-get :plan ref) (m5ds-cache-engine-invariant rom prior ref) (m5ds-running-storage-and-health rom prior ref rx))
     (m5ds-cache-engine-invariant rom (s14-public-native-high prior 1 rx) (mv-nth 0 (acl2::tp-engine rom ref))))
 :hints (("Goal" :use (m5ds-running-view-is-canonical
   (:instance m5ds-explicit-native-running-step (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
    (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
    (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
   :in-theory (union-theories '(m5d-canonical-running) (theory 'minimal-theory)) :do-not-induct t)))

