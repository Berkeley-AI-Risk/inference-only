(in-package "SV")
(include-book "routed-service-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthmd m5ds-clear-contact-is-the-physical-permit
 (equal (m5d-vg-uncancelled prior rx) (equal (m5d-tap-board-clear-n prior rx) 1))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-uncancelled m5d-tap-board-clear-n m5d-kv-board-low) (theory 'minimal-theory)))))
(local (defthmd m5ds-width-projection
 (implies (member-equal width '(1 3 7 8 9))
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5ds-read-one-cursor-field
 (implies (member-equal (caddr row) '(1 3 7 8 9))
  (equal (svex-eval (s14-public-previous-term row) prior) (m5d-kv-entry-count (cadr row) (caddr row) prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-previous-term m5ds-width-projection m5ds-svar-projection m5d-kv-entry-count) (theory 'minimal-theory))))))
(defthmd m5ds-the-original-completion-control-uses-the-exact-cursor-projection
 (let ((s (m5d-vg-cursor-view prior)))
  (equal (m5d-tap-active-operation t prior rx)
    (and (m5d-vg-uncancelled prior rx) (equal (car s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) 103)
      (equal (nth 3 s) 7) (equal (nth 4 s) 511))))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-active-operation m5ds-clear-contact-is-the-physical-permit
      m5d-vg-cursor-view s14-public-read-fields m5ds-read-one-cursor-field nth (:e endp) (:e cdr) (:e car)
      (:e member-equal) car-cons cdr-cons (:e zp) (:e binary-+) (:e s14-public-read-fields)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-target-busy-decoder
 (equal (equal (car (acl2::m5d-pc-target pc age i j k ell pos limit)) 0)
   (and (equal pc 103) (equal (acl2::m5d-pc-class pc age i j k ell pos) :retire)))
 :hints (("Goal" :in-theory (e/d (acl2::m5d-pc-target acl2::m5d-next-block-site acl2::m5d-pc-class)
    (acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-pc-dim acl2::m5d-first-pc acl2::m5d-pc-slot)) :do-not-induct t))))
(local (defthmd m5ds-final-head-constants
 (and (equal (acl2::m5d-pc-slot 103 ell pos) 8)
      (equal (acl2::m5d-pc-dim 103 ell pos 0) 512) (equal (acl2::m5d-pc-dim 103 ell pos 1) 1)
      (equal (acl2::m5d-pc-dim 103 ell pos 2) 1)
      (equal (1+ (acl2::m5d-within-block 103)) (acl2::m5d-body-width 103)))
 :hints (("Goal" :in-theory (enable acl2::m5d-pc-slot acl2::m5d-pc-dim acl2::m5d-source-block acl2::m5d-local-blocks
   acl2::m5d-region-blocks acl2::m5d-source-region acl2::m5d-within-block acl2::m5d-body-width acl2::tp-head
   acl2::tp-block acl2::tp-rms acl2::tp-slot) :do-not-induct t))))
(local (defthmd m5ds-final-live-coordinate
 (implies (acl2::m5d-live-coordinate-p 103 age i j k ell pos limit)
  (equal (equal (acl2::m5d-pc-class 103 age i j k ell pos) :retire) (and (equal age 7) (equal i 511))))
 :hints (("Goal" :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-pc-class m5ds-final-head-constants)
      (acl2::m5d-hardware-coordinate-p acl2::m5d-within-block acl2::m5d-body-width acl2::m5d-pc-dim acl2::m5d-pc-slot))
    :do-not-induct t))))
(defthmd m5ds-decoded-target-retires-only-at-the-last-age-of-the-last-head-token
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
  (equal (equal (car (acl2::m5d-pc-target pc age i j k ell pos limit)) 0)
         (and (equal pc 103) (equal age 7) (equal i 511))))
 :hints (("Goal" :use (m5d-running-hardware-has-the-source-coordinate m5ds-final-live-coordinate)
  :in-theory (union-theories '(m5ds-target-busy-decoder) (theory 'minimal-theory)) :do-not-induct t)))
