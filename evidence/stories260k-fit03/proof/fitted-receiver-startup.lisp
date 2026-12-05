(in-package "SV")
(include-book "fitted-powerup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-receiver-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund ts-receiver-reset-minimum (rx)
  (b* (((mv low &) (ts-machine-minimum nil 0 0 rx))
       ((mv high &) (ts-machine-minimum low 1 0 rx)))
    high))

(local (defthmd ts-receiver-reset-minimum-bounds-the-circuit
  (svex-env-<<= (ts-receiver-reset-minimum rx)
                (mv-nth 0 (ts-machine-rise prior (list 0 rx))))
  :hints (("Goal"
           :use ((:instance ts-machine-minimum-is-sound (lower nil) (level 0) (reset 0))
                 (:instance ts-machine-minimum-is-sound
                            (prior (mv-nth 0 (ts-machine-half-clock prior 0 0 rx)))
                            (lower (mv-nth 0 (ts-machine-minimum nil 0 0 rx))) (level 1) (reset 0)))
           :in-theory (union-theories '(ts-receiver-reset-minimum ts-machine-rise svex-env-<<=-empty
                                       mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
                                     (theory 'minimal-theory))))))

(local (defthmd ts-receiver-reset-words-in-minimum
  (implies (bitp rx)
           (equal (s14-select-native-state *s14-reset-receiver-registers*
                                          (ts-receiver-reset-minimum rx))
                  '(0 0 0 0 1 1 0 0)))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-select-native-state)
                                             (:e ts-receiver-reset-minimum))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-receiver-zero-offset-slice-is-a-field
  (implies (and (natp width) (4vec-p word))
           (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                                    4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
           :do-not-induct t))))

(local (defthm ts-receiver-state-lookup-is-a-vector
  (4vec-p (svex-env-lookup key env))))

(local (defthmd ts-receiver-view-selects-the-reset-fields
  (equal (s14-fitted-receiver-view env)
         (s14-select-native-state *s14-reset-receiver-registers* env))
  :hints (("Goal"
           :in-theory (union-theories '(s14-fitted-receiver-view s14-public-read-fields
             s14-rx-eval-register-view-word s14-select-native-state s14-native-state-slice
             ts-receiver-state-lookup-is-a-vector s14-public-register-key
             ts-receiver-zero-offset-slice-is-a-field
             (:e nfix) (:e natp) (:e car) (:e cdr) member-equal (:e member-equal)
             car-cons cdr-cons endp)
             (theory 'minimal-theory))))))

(defthmd ts-asserted-reset-initializes-the-fitted-receiver
  (implies (bitp rx)
           (equal (s14-fitted-receiver-view (mv-nth 0 (ts-machine-rise prior (list 0 rx))))
                  '(0 0 0 0 1 1 0 0)))
  :hints (("Goal" :use (ts-receiver-reset-minimum-bounds-the-circuit
                         ts-receiver-reset-words-in-minimum
                         (:instance s14-known-native-state-vector-survives-refinement
                            (fields *s14-reset-receiver-registers*)
                            (lower (ts-receiver-reset-minimum rx))
                            (actual (mv-nth 0 (ts-machine-rise prior (list 0 rx))))))
           :in-theory (union-theories '(ts-receiver-view-selects-the-reset-fields (:e integer-listp))
                                      (theory 'minimal-theory)))))

(defthmd ts-fitted-receiver-refines-serial-inputs-from-configured-powerup
  (implies (and (acl2::s14-pu-row-p row) (acl2::tp-pins-p samples))
           (equal (ts-receiver-history samples
                                       (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
                  (s14-m1-rx-history samples (acl2::tp-rx-reset))))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset
                                  (acl2::fall-first fall-first))
                         (:instance ts-asserted-reset-initializes-the-fitted-receiver
                                    (prior (ts-machine-cold powerup)) (rx (cadddr row)))
                         (:instance ts-fitted-receiver-matches-every-finite-serial-input-history
                                    (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p
             (:e s14-rxp) (:e s14-rx-decode) (:e acl2::tp-rx-reset))
             (theory 'minimal-theory)))))
