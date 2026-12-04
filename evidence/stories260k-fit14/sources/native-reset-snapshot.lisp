(in-package "SV")
(include-book "native-reset-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-computed-reset-minimum-has-all-checked-bits
 (s14-reset-all-checked (car (s14-minimum-reset-samples)) (cadr (s14-minimum-reset-samples)))
 :hints (("Goal" :in-theory (union-theories '((:e s14-minimum-reset-samples)
     (:e s14-reset-all-checked) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthmd s14-arbitrary-cold-physical-reset-has-all-checked-bits
 (let ((actual (s14-native-contact-snapshots powerup '(0 1))))
   (s14-reset-all-checked (car actual) (cadr actual)))
 :hints (("Goal"
 :use (s14-computed-reset-minimum-has-all-checked-bits
       s14-compulsory-reset-snapshots-refine-their-computed-lower-bounds
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-pre-zero*) (value 0)
          (lo (car (s14-minimum-reset-samples)))
          (hi (car (s14-native-contact-snapshots powerup '(0 1)))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-pre-one*) (value 1)
          (lo (car (s14-minimum-reset-samples)))
          (hi (car (s14-native-contact-snapshots powerup '(0 1)))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-post-zero*) (value 0)
          (lo (cadr (s14-minimum-reset-samples)))
          (hi (cadr (s14-native-contact-snapshots powerup '(0 1)))))
       (:instance s14-reset-list-stable-under-refinement
          (wires *s14-reset-post-one*) (value 1)
          (lo (cadr (s14-minimum-reset-samples)))
          (hi (cadr (s14-native-contact-snapshots powerup '(0 1))))))
 :in-theory (union-theories '(s14-reset-all-checked (:e bitp)) (theory 'minimal-theory)))))
