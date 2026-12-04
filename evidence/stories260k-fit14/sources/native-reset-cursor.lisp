(in-package "SV")
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s14-fitted-cursor-state-fields*
 '(("busy_Z" 1) (("core" . "fault") 1) (("core" . "pc") 8) (("core" . "age") 7)
   (("core" . "weight_ii") 9) (("core" . "weight_jj") 8) (("core" . "kk") 3)
   (("core" . "ell") 3) ("tape_addr" 7) (("core" . "last_q") 7)))

(defconst *s14-fitted-iterative-status-fields*
 '((("core" . "busy_q") 1) (("core" . "div_valid") 1)
   (("core" "divider" . "iteration_q") 6)
   (("core" . "busy_q_0") 1) (("core" . "root_valid") 1)
   (("core" "root" . "iteration_q") 5)))

(defconst *s14-fitted-engine-reset-fields*
 (append *s14-fitted-cursor-state-fields* *s14-fitted-iterative-status-fields*))

(defconst *s14-expected-engine-reset-fields*
 (repeat (len *s14-fitted-engine-reset-fields*) 0))

(assert-event (subsetp-equal (s14-reset-field-keys *s14-fitted-engine-reset-fields*)
                            (acl2::alist-keys (car (s14-machine-tables)))))

(local (defthmd s14-computed-native-reset-initializes-the-fitted-engine-controls
 (implies (bitp rx)
   (equal (s14-select-native-state *s14-fitted-engine-reset-fields* (s14-reset-state-minimum rx))
          *s14-expected-engine-reset-fields*))
 :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-select-native-state) (:e s14-reset-state-minimum))
                               (theory 'minimal-theory))))))

(defthm s14-fitted-cursor-and-iterative-engines-are-idle-after-reset
 (implies (bitp rx)
   (equal (s14-select-native-state *s14-fitted-engine-reset-fields* (s14-reset-state-actual prior rx))
          *s14-expected-engine-reset-fields*))
 :hints (("Goal"
   :use ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
         s14-computed-native-reset-initializes-the-fitted-engine-controls
         (:instance s14-known-native-state-vector-survives-refinement
                    (fields *s14-fitted-engine-reset-fields*)
                    (lower (s14-reset-state-minimum rx))
                    (actual (s14-reset-state-actual prior rx))))
   :in-theory (union-theories '((:e integer-listp)) (theory 'minimal-theory)))))
