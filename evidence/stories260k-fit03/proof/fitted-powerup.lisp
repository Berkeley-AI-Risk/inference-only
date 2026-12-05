(in-package "SV")
(include-book "fitted-reset"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "powerup-boundary" :dir :fit14-startup
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; check_startup.py binds the common boundary model to the exact fit03 cells.
(defun ts-configured-first-rise (powerup fall-first row)
  (ts-machine-rise
   (ts-machine-cold powerup)
   (list (acl2::s14-pu-net acl2::*s14-pu-reset-net*
                          (acl2::s14-pu-before-first-rise fall-first))
         (cadddr row))))

(defthm ts-fitted-configured-startup-initializes-observed-state
  (implies (acl2::s14-pu-row-p row)
           (and (equal (acl2::s14-pu-pad-before-first-rise fall-first tx-powerup) 1)
                (ts-reset-contact-values-p
                 *ts-reset-post-values*
                 (mv-nth 2 (ts-configured-first-rise powerup fall-first row)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance acl2::s14-pu-asynchronous-reset-holds-tx-idle-before-clocking
                            (acl2::fall-first fall-first) (acl2::prior-tx tx-powerup))
                 (:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                 (:instance ts-fitted-asserted-reset-initializes-real-observed-registers
                            (prior (ts-machine-cold powerup)) (rx (cadddr row))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p)
                                     (theory 'minimal-theory)))))
