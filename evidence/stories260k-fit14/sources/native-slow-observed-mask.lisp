(in-package "SV")
(include-book "native-slow-age-progress" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-divider-zero-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defconst *s14-slow-observed-extra-fields*
 (cons *s14-divider-zero-row* (reverse (nthcdr 19 *s14-cursor-slow-status-fields*))))

(defconst *s14-slow-observed-extra-masks* (s14-public-width-masks *s14-slow-observed-extra-fields*))

(assert-event
 (equal (append *s14-slow-observed-extra-masks* *s14-native-cursor-non-exp-mask*)
        *s14-cursor-slow-control-input-masks*))

(defund s14-slow-extra-registers-known (prior)
  (svex-env-check-boolmasks *s14-slow-observed-extra-masks* prior))

(local
 (defthmd s14-slow-extra-pin-bindings-do-not-shadow-an-old-delay
  (equal (svex-env-lookup key (cons (cons pin val) rest))
         (if (equal (svar-fix key) pin) (4vec-fix val)
             (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-slow-extra-preserves-the-prior-lookup-with-static-and-pin-overrides
  (implies (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
                (not (svex-env-boundp key params)))
   (equal (svex-env-lookup key (s14-public-base-env rst rx params prior))
          (svex-env-lookup key prior)))
  :hints (("Goal"
   :in-theory (e/d (s14-public-base-env s14-slow-extra-pin-bindings-do-not-shadow-an-old-delay svex-env-lookup-of-append)
                   (svex-env-lookup))))))

(defun s14-slow-extra-keys-are-unshadowed (masks params)
 (if (endp masks) t
   (and (svar-p (caar masks)) (not (equal (caar masks) "service_rst_n")) (not (equal (caar masks) "uart_rx_d"))
        (not (svex-env-boundp (caar masks) params))
        (s14-slow-extra-keys-are-unshadowed (cdr masks) params))))

(local
 (defthmd s14-slow-extra-mask-is-the-same-on-old-state-or-in-sampled-base
  (implies (s14-slow-extra-keys-are-unshadowed masks params)
    (equal (svex-env-check-boolmasks masks (s14-public-base-env rst rx params prior))
           (svex-env-check-boolmasks masks prior)))
  :hints (("Goal" :induct (s14-slow-extra-keys-are-unshadowed masks params)
     :in-theory (e/d (s14-slow-extra-keys-are-unshadowed svex-env-check-boolmasks
                   s14-slow-extra-preserves-the-prior-lookup-with-static-and-pin-overrides)
                    (s14-public-base-env svex-env-lookup))))))

(defthmd s14-actual-non-exp-and-extra-iterative-bits-type-the-real-slow-control-clock
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-native-non-exp-cursor-status-state-known prior) (s14-slow-extra-registers-known prior))
    (s14-cursor-slow-control-inputs-known (s14-public-native-base rst rx prior)))
  :hints (("Goal"
    :use (s14-non-exp-cursor-mask-follows-from-fitted-prior-state
          (:instance s14-slow-extra-mask-is-the-same-on-old-state-or-in-sampled-base
             (masks *s14-slow-observed-extra-masks*) (params (cadddr (s14-machine-tables))))
          (:instance svex-env-check-boolmasks-correct
             (boolmasks *s14-slow-observed-extra-masks*) (env (s14-public-native-base rst rx prior)))
          (:instance s14-known-bits-cover-the-combined-mask-list
             (front *s14-slow-observed-extra-masks*) (back *s14-native-cursor-non-exp-mask*)
             (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known s14-cursor-slow-control-inputs-known
                 s14-slow-extra-registers-known s14-public-native-base
                 (:e binary-append) (:e s14-machine-tables) (:e car) (:e cdr)
                 (:e s14-slow-extra-keys-are-unshadowed) (:e svar-boolmasks-p))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
