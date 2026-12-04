(in-package "SV")
(include-book "routed-service-completion" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defthmd m5ds-source-plan-in-projection
 (equal (car (acl2::m5d-reference-cursor ref)) (acl2::tp-get :plan ref))
 :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor)))))
(local (defthmd m5ds-valid-engine-has-plan
 (implies (acl2::m5d-engine-valid rom ref) (consp (acl2::tp-get :plan ref)))
 :hints (("Goal" :in-theory (enable acl2::m5d-engine-valid)))))
(local (defthmd m5ds-literal-engine-commits-exactly-when-the-next-cursor-is-empty
 (implies (acl2::m5d-engine-valid rom ref)
  (iff (acl2::m5ds-commit rom ref)
    (not (car (acl2::m5d-next-program-cursor (acl2::m5d-reference-cursor ref))))))
 :hints (("Goal" :use ((:instance acl2::m5d-pipeline-numerical-step (acl2::s ref) (acl2::rom rom))
            (:instance acl2::m5d-actual-engine-projected-one-clock (acl2::s ref) (acl2::rom rom))
            (:instance m5ds-source-plan-in-projection (ref (mv-nth 0 (acl2::tp-engine rom ref))))
            (:instance m5ds-valid-engine-has-plan (ref (mv-nth 0 (acl2::tp-engine rom ref)))))
   :in-theory (union-theories '(acl2::m5ds-commit) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-inactive-target-has-no-plan
 (implies (equal (car target) 0) (equal (car (acl2::m5d-logical-cursor target)) nil))
 :hints (("Goal" :in-theory (enable acl2::m5d-logical-cursor)))))
(local (defthmd m5ds-last-clock-of-the-old-plan-is-the-last-token-and-age
 (let* ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (s14-progress-domain s) (acl2::m5d-engine-valid rom ref)
                (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor s)))
   (iff (acl2::m5ds-commit rom ref) (and (equal pc 103) (equal age 7) (equal i 511)))))
 :hints (("Goal" :use (m5ds-literal-engine-commits-exactly-when-the-next-cursor-is-empty
        m5ds-decoded-target-retires-only-at-the-last-age-of-the-last-head-token
        m5ds-decoded-target-stays-active-or-retires m5d-running-hardware-has-the-source-coordinate
        (:instance m5ds-inactive-target-has-no-plan (target (acl2::m5d-pc-target pc age i j k ell pos limit)))
        (:instance m5ds-active-next-plan (hw (acl2::m5d-pc-target pc age i j k ell pos limit)))
        (:instance acl2::m5d-target-projects-to-the-next-source-clock
          (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
      :in-theory (theory 'minimal-theory) :do-not-induct t))))
(local (defthmd m5ds-canonical-first-two
 (and (equal (car (m5d-canonical-running s)) 1) (equal (nth 1 (m5d-canonical-running s)) 0))
 :hints (("Goal" :in-theory (enable m5d-canonical-running)))))
(local (defthmd m5ds-source-commit-at-the-real-running-cursor
 (implies (and (m5d-active-state-p s) (acl2::m5d-engine-valid rom ref)
               (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor s)))
  (and (equal (car s) 1) (equal (nth 1 s) 0)
       (iff (acl2::m5ds-commit rom ref)
          (and (equal (nth 2 s) 103) (equal (nth 3 s) 7) (equal (nth 4 s) 511)))))
 :hints (("Goal" :use ((:instance m5ds-last-clock-of-the-old-plan-is-the-last-token-and-age
          (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s))
          (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
          m5ds-canonical-first-two)
    :in-theory (union-theories '(m5d-active-state-p m5d-canonical-running) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(defthmd m5ds-the-original-done-wire-asserts-exactly-when-the-m1-service-commits
 (let ((rx (cadr pins)))
  (implies (and (equal (acl2::m5ds-phase pins ref) :run) (m5ds-cache-engine-invariant rom prior ref)
       (m5d-vg-uncancelled prior rx) (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-tap-released-mask t)))
   (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx)
    (if (m5ds-source-commit pins rom ref) 1 0))))
 :hints (("Goal" :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
        (:instance m5ds-source-commit-at-the-real-running-cursor (s (m5d-vg-cursor-view prior))
                    (ref (acl2::m5ds-serial-prepared (cadr pins) ref)))
        (:instance m5d-original-native-tape-read-and-done-use-only-thirteen-named-control-registers (done t) (rx (cadr pins)))
        (:instance m5ds-the-original-completion-control-uses-the-exact-cursor-projection (rx (cadr pins))))
    :in-theory (union-theories '(m5ds-cache-engine-invariant m5ds-source-commit
              acl2::m5ds-serial-preparation-preserves-the-complete-live-engine-condition (:e booleanp)) (theory 'minimal-theory))
      :do-not-induct t)))
