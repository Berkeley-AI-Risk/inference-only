(in-package "SV")
(include-book "native-owner-reset-masks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defun s14-owner-masks-disjoint-from-board-inputs (masks params)
   (if (endp masks) t
     (and (svar-p (caar masks))
          (not (equal (caar masks) "service_rst_n"))
          (not (equal (caar masks) "uart_rx_d"))
          (not (svex-env-boundp (caar masks) params))
          (s14-owner-masks-disjoint-from-board-inputs (cdr masks) params)))))

(local
 (defthmd s14-lookup-ignores-the-two-sampled-inputs
   (implies (and (svar-p key)
                 (not (equal key "service_rst_n"))
                 (not (equal key "uart_rx_d")))
     (equal (svex-env-lookup key
              (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-known-mask-contents-unchanged-by-board-pins-and-params
   (implies (s14-owner-masks-disjoint-from-board-inputs masks params)
     (equal (svex-env-check-boolmasks masks (s14-public-base-env rst rx params prior))
            (svex-env-check-boolmasks masks prior)))
   :hints (("Goal" :induct (svex-env-check-boolmasks masks prior)
     :in-theory (enable s14-owner-masks-disjoint-from-board-inputs
                        svex-env-check-boolmasks s14-public-base-env
                        s14-lookup-ignores-the-two-sampled-inputs svex-env-lookup-of-append)))))

(local
 (defthmd s14-qualified-reset-pin-has-a-known-sampled-bit
   (implies (bitp rst)
     (4vec-boolmaskp (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) 1))
   :hints (("Goal" :in-theory
     (union-theories '(s14-public-native-base s14-public-base-env svex-env-lookup
       hons-get acl2::hons-assoc-equal-of-cons 4vec-boolmaskp bitp 4vec-fix 4vec-p
       (:e svar-fix) (:e svar-p) (:e equal) (:e 4vec->upper) (:e 4vec->lower)
       (:e logand) (:e logxor) car-cons cdr-cons)
      (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-typed-native-control-registers-supply-every-owner-input-mask
   (implies (and (bitp rst) (s14-native-previous-controls-known prior))
     (s14-fitted-owner-inputs-known prior rst rx))
   :hints (("Goal"
     :use (s14-qualified-reset-pin-has-a-known-sampled-bit
           (:instance s14-known-mask-contents-unchanged-by-board-pins-and-params
                 (masks (cdr *s14-fitted-completion-inputs*))
                 (params (cadddr (s14-machine-tables))))
           (:instance svex-env-check-boolmasks-correct
                 (boolmasks *s14-fitted-completion-inputs*)
                 (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-fitted-owner-inputs-known s14-native-previous-controls-known
          s14-public-native-base svex-env-check-boolmasks (:e s14-owner-masks-disjoint-from-board-inputs)
          (:e svar-boolmasks-p) (:e s14-machine-tables) (:e svar-p) (:e car) (:e cdr)
          (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
