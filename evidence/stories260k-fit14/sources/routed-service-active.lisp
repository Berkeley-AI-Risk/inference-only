(in-package "SV")
(include-book "routed-tape-active" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-service-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; The fixed abstract status is solely a witness for the mathematics of the
; decoded target domain. The actual native transition below has its own
; measured ready, valid, fault and range contacts.
(local (fgl::def-fgl-thm m5ds-always-ready-abstract-status-has-no-fault
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (o (car (s14-progress-row s 91))))
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
    (unsigned-byte-p 10 j) (unsigned-byte-p 10 k) (unsigned-byte-p 3 ell)
    (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
   (and (equal (nth 5 o) 0) (equal (nth 6 o) 0)))) :rule-classes nil))
(local (defthmd m5ds-domain-is-finite
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
     (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
       (unsigned-byte-p 10 j) (unsigned-byte-p 10 k) (unsigned-byte-p 3 ell)
       (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)))
 :hints (("Goal" :in-theory (e/d (s14-progress-domain) (s14-progress-decode)) :do-not-induct t))))
(local (defthmd m5ds-canonical-running-list
 (equal (m5d-canonical-running (list 1 0 pc age i j k ell pos limit)) (list 1 0 pc age i j k ell pos limit))
 :hints (("Goal" :in-theory (enable m5d-canonical-running)))))
(local (defthmd m5ds-boolean-control-bit (equal (equal (s14-b x) 1) (if x t nil)) :hints (("Goal" :in-theory (enable s14-b)))))
(defthmd m5ds-decoded-target-stays-active-or-retires
 (let* ((old (list 1 0 pc age i j k ell pos limit)) (next (acl2::m5d-pc-target pc age i j k ell pos limit)))
  (implies (s14-progress-domain old) (or (equal (car next) 0) (m5d-active-state-p next))))
 :hints (("Goal" :use (m5ds-domain-is-finite m5ds-always-ready-abstract-status-has-no-fault
     (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status 91))
     (:instance m5d-active-physical-clock-and-cache-frontier (s (list 1 0 pc age i j k ell pos limit)) (status 91)))
  :in-theory (union-theories '(m5d-active-state-p m5d-clean-observations m5ds-canonical-running-list
      m5ds-boolean-control-bit (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-target-preserves-limit
 (equal (nth 9 (acl2::m5d-pc-target pc age i j k ell pos limit)) limit)
 :hints (("Goal" :in-theory (enable acl2::m5d-pc-target)))))
(local (defthmd m5ds-finished-cursor-frontier
 (implies (equal (car hw) 0)
   (and (equal (acl2::m5d-ordinal-at-clock hw) (* 320 (1+ (nth 9 hw)))) (equal (car (acl2::m5d-logical-cursor hw)) nil)))
 :hints (("Goal" :in-theory (enable acl2::m5d-ordinal-at-clock acl2::m5d-logical-cursor)))))
(local (defthmd m5ds-source-plan-has-a-block
 (implies (acl2::m5d-program-cursor-p foo) (consp (car foo)))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-program-cursor-p) (theory 'minimal-theory))))))
(defthmd m5ds-active-next-plan
 (implies (m5d-active-state-p hw) (consp (car (acl2::m5d-logical-cursor hw))))
 :hints (("Goal" :use ((:instance m5d-running-hardware-has-the-source-coordinate (pc (nth 2 hw)) (age (nth 3 hw)) (i (nth 4 hw))
            (j (nth 5 hw)) (k (nth 6 hw)) (ell (nth 7 hw)) (pos (nth 8 hw)) (limit (nth 9 hw)))
       (:instance acl2::m5d-legal-motion-has-valid-actual-plan-cursor
         (acl2::pc (nth 2 hw)) (acl2::age (nth 3 hw)) (acl2::i (nth 4 hw)) (acl2::j (nth 5 hw)) (acl2::k (nth 6 hw))
         (acl2::ell (nth 7 hw)) (acl2::pos (nth 8 hw)) (acl2::limit (nth 9 hw))))
    :in-theory (union-theories '(m5d-active-state-p m5d-canonical-running m5ds-source-plan-has-a-block)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun m5ds-cache-engine-invariant (rom physical ref)
 (let* ((s (m5d-vg-cursor-view physical)) (tape (acl2::tp-get :tape ref)) (ram (acl2::tp-get :ram ref)))
  (if (acl2::tp-get :plan ref)
      (and (m5d-active-state-p s) (acl2::m5d-engine-valid rom ref)
           (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor s))
           (equal (len tape) (1+ (nth 9 s))) (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock s) physical ram))
    (m5d-rkv-valid-prefix (* 320 (nfix (acl2::tp-get :cached ref))) physical ram))))

