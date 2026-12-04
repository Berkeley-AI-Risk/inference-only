(in-package "SV")
(include-book "routed-command-cycle" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun m5ds-released-owner-and-engine-history (history edge rom physical ref)
 (if (atom history) t
  (let* ((pins (car history)) (high (s14-public-native-high physical (car pins) (cadr pins))) (next (acl2::m5ds-next pins edge rom ref)))
   (and (m5ds-released-owner-and-engine-inputs pins rom physical ref)
        (m5ds-released-owner-and-engine-history (cdr history) (1+ edge) rom high next)))))
(defthmd m5ds-real-owner-field-history-preserves-all-three-architectural-projections
 (implies (and (m5ds-cursor-cache-and-tape rom physical ref) (m5ds-released-owner-and-engine-history history edge rom physical ref))
       (m5ds-every-physical-prefix-and-original-state-agree history edge rom physical ref))
 :hints (("Goal" :induct (m5ds-released-owner-and-engine-history history edge rom physical ref)
  :in-theory (e/d (m5ds-every-physical-prefix-and-original-state-agree m5ds-released-owner-and-engine-history
         m5ds-original-service-and-routed-cursor-cache-tape-preserve-every-phase-from-old-fields)
        (m5ds-released-owner-and-engine-inputs m5ds-cursor-cache-and-tape s14-public-native-high acl2::m5ds-next)))))
(defthmd m5ds-reset-and-every-subsequent-native-service-clock-from-old-owner-and-numerical-contacts
 (let ((initial (s14-public-native-high powerup 0 reset-rx)))
  (implies (and (bitp reset-rx) (m5ds-released-owner-and-engine-history history 1 rom initial (acl2::tp-reset)))
       (m5ds-every-physical-prefix-and-original-state-agree history 1 rom initial (acl2::tp-reset))))
 :hints (("Goal" :use ((:instance m5ds-reset-defines-the-empty-cache-and-tape-for-any-cold-physical-state
                 (physical (s14-public-native-high powerup 0 reset-rx)))
      (:instance m5ds-real-owner-field-history-preserves-all-three-architectural-projections
         (physical (s14-public-native-high powerup 0 reset-rx)) (ref (acl2::tp-reset)) (edge 1)))
    :in-theory (theory 'minimal-theory))))
(defthmd m5ds-fitted-service-execution-from-compulsory-reset-has-the-original-cursor-cache-and-tape-at-every-clock
 (let ((initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
  (implies (m5ds-released-owner-and-engine-history history 1 rom initial (acl2::tp-reset))
       (m5ds-every-physical-prefix-and-original-state-agree history 1 rom initial (acl2::tp-reset))))
 :hints (("Goal" :use ((:instance m5ds-reset-and-every-subsequent-native-service-clock-from-old-owner-and-numerical-contacts
       (powerup (s14-native-cold powerup)) (reset-rx 1))) :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))
