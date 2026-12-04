(in-package "SV")
(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-minimum-asserted-reset (rx)
 (b* (((mv low pre) (s14-native-minimum-half-clock nil 0 0 rx nil))
      ((mv & post) (s14-native-minimum-half-clock low 1 0 rx t)))
   (list pre post)))

(defun s14-asserted-reset-snapshots (physical rx)
 (b* (((mv & pre post) (s14-native-observed-rise physical (list 0 rx))))
   (list pre post)))

(local (defthm s14-minimum-asserted-clock-pair
 (and (consp (s14-native-minimum-half-clock lower level rst rx postp))
      (consp (cdr (s14-native-minimum-half-clock lower level rst rx postp))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-minimum-half-clock cdr-cons) (theory 'minimal-theory))))))

(defthmd s14-any-later-reset-samples-refine-their-computed-bounds
 (let ((bounds (s14-minimum-asserted-reset rx))
       (actual (s14-asserted-reset-snapshots physical rx)))
   (and (svex-env-<<= (car bounds) (car actual))
        (svex-env-<<= (cadr bounds) (cadr actual))))
 :hints (("Goal" :use ((:instance s14-native-minimum-half-clock-is-sound
          (lower nil) (prior physical) (level 0) (rst 0) (postp nil))
       (:instance s14-native-minimum-half-clock-is-sound
          (lower (mv-nth 0 (s14-native-minimum-half-clock nil 0 0 rx nil)))
          (prior (mv-nth 0 (s14-native-half-clock physical 0 0 rx nil)))
          (level 1) (rst 0) (postp t)))
     :in-theory (union-theories '(s14-minimum-asserted-reset s14-asserted-reset-snapshots
       s14-native-observed-rise s14-native-minimum-half-clock-is-sound svex-env-<<=-empty
       s14-minimum-asserted-clock-pair s14-half-clock-has-pair-shape
       car-cons cdr-cons mv-nth (:e car) (:e cdr) (:e mv-nth) (:e zp))
       (theory 'minimal-theory)))))

(defthmd s14-computed-asserted-reset-controls-for-both-rx-values
 (implies (bitp rx)
   (s14-reset-all-checked (car (s14-minimum-asserted-reset rx)) (cadr (s14-minimum-asserted-reset rx))))
 :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-minimum-asserted-reset)
         (:e s14-reset-all-checked) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s14-later-reset-actual-samples-are-bit-environments
 (let ((probes (s14-asserted-reset-snapshots physical rx)))
   (and (svex-env-p (car probes)) (svex-env-p (cadr probes))))
 :hints (("Goal" :in-theory (union-theories '(s14-asserted-reset-snapshots s14-native-observed-rise
          s14-native-half-returns-environments s14-half-clock-has-pair-shape
          mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s14-any-asserted-reset-has-all-checked-bits
 (let ((actual (s14-asserted-reset-snapshots physical rx)))
   (implies (bitp rx) (s14-reset-all-checked (car actual) (cadr actual))))
 :hints (("Goal"
 :use (s14-computed-asserted-reset-controls-for-both-rx-values
       s14-any-later-reset-samples-refine-their-computed-bounds
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-pre-zero*) (value 0)
          (lo (car (s14-minimum-asserted-reset rx)))
          (hi (car (s14-asserted-reset-snapshots physical rx))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-pre-one*) (value 1)
          (lo (car (s14-minimum-asserted-reset rx)))
          (hi (car (s14-asserted-reset-snapshots physical rx))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-post-zero*) (value 0)
          (lo (cadr (s14-minimum-asserted-reset rx)))
          (hi (cadr (s14-asserted-reset-snapshots physical rx))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-post-one*) (value 1)
          (lo (cadr (s14-minimum-asserted-reset rx)))
          (hi (cadr (s14-asserted-reset-snapshots physical rx)))))
 :in-theory (union-theories '(s14-reset-all-checked (:e bitp)) (theory 'minimal-theory)))))

(defthmd s14-asserted-reset-emits-the-authenticated-record-at-every-clock
 (let* ((samples (s14-asserted-reset-snapshots physical rx))
        (pre (car samples)) (post (cadr samples)))
   (implies (bitp rx)
     (equal (s14-observe-verified-board-edge pre post edge ghost)
          (list '(((:uart-tx . 1)) ((:reset))) nil))))
 :hints (("Goal"
    :use (s14-any-asserted-reset-has-all-checked-bits
          s14-later-reset-actual-samples-are-bit-environments
          (:instance s14-reset-probes-imply-the-authenticated-record
                     (pre (car (s14-asserted-reset-snapshots physical rx)))
                     (post (cadr (s14-asserted-reset-snapshots physical rx))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-pre-zero*) (value 0)
                     (snapshot (car (s14-asserted-reset-snapshots physical rx))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-pre-one*) (value 1)
                     (snapshot (car (s14-asserted-reset-snapshots physical rx))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-post-zero*) (value 0)
                     (snapshot (cadr (s14-asserted-reset-snapshots physical rx))))
          (:instance s14-checked-cold-contacts-imply-real-probes
                     (wires *s14-reset-post-one*) (value 1)
                     (snapshot (cadr (s14-asserted-reset-snapshots physical rx)))))
    :in-theory (union-theories '(s14-reset-all-checked (:e bitp)) (theory 'minimal-theory)))))
