(in-package "SV")
(include-book "native-exp-rom-full-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-exp-cold-latch-is-one-of-the-binary-powerup-keys
   (let ((key (s14-exp-disabled-lane-register lane "bp_reg_sync"))
         (keys (svex-alist-keys (car (s14-machine-tables)))))
     (implies (and (natp lane) (< lane 8))
       (and (svar-p key) (member-equal key keys))))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories
                  '(natp (:e s14-exp-disabled-lane-register) (:e svex-alist-keys)
                    (:e s14-machine-tables) (:e svar-p) (:e member-equal) (:e car))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-cold-latch-lookup-is-a-binary-word
   (implies (and (svar-p key) (member-equal key keys))
     (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
   :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
     :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p)))))

(defthmd s14-exp-four-low-bits-of-an-integer-are-binary
  (implies (integerp word) (integerp (4vec-concat 4 word 0)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 2vec 4vec->lower 4vec->upper))))

(defthmd s14-every-physical-exp-latch-has-a-binary-cold-word
  (implies (and (natp lane) (< lane 8))
    (integerp (s14-exp-latch-word lane (s14-native-cold powerup))))
  :hints (("Goal"
    :use (s14-exp-cold-latch-is-one-of-the-binary-powerup-keys
          (:instance s14-exp-cold-latch-lookup-is-a-binary-word
            (key (s14-exp-disabled-lane-register lane "bp_reg_sync"))
            (keys (svex-alist-keys (car (s14-machine-tables))))))
    :in-theory (union-theories '(s14-native-cold s14-exp-latch-word
                  s14-exp-four-low-bits-of-an-integer-are-binary)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
