(in-package "SV")
(include-book "native-cursor-status-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-exp-scope" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defconst *s14-non-exp-cursor-additional-status-masks*
  (s14-cursor-status-other-than-exp *s14-cursor-additional-status-masks*))

(defund s14-native-non-exp-cursor-status-state-known (prior)
  (svex-env-check-boolmasks *s14-non-exp-cursor-additional-status-masks* prior))

(local
 (defun s14-non-exp-status-keys-belong-to-prior-registers (masks params)
   (if (endp masks) t
     (and (svar-p (caar masks))
          (not (equal (caar masks) "service_rst_n"))
          (not (equal (caar masks) "uart_rx_d"))
          (not (svex-env-boundp (caar masks) params))
          (s14-non-exp-status-keys-belong-to-prior-registers (cdr masks) params)))))

(local
 (defthmd s14-non-exp-cursor-sample-keeps-raw-status-lookup
   (implies (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d")))
     (equal (svex-env-lookup key
             (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) rest))
            (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-non-exp-cursor-sample-preserves-status-masks
   (implies (s14-non-exp-status-keys-belong-to-prior-registers masks params)
     (equal (svex-env-check-boolmasks masks (s14-public-base-env rst rx params prior))
            (svex-env-check-boolmasks masks prior)))
   :hints (("Goal" :induct (svex-env-check-boolmasks masks prior)
     :in-theory (enable s14-non-exp-status-keys-belong-to-prior-registers
                    svex-env-check-boolmasks s14-public-base-env
                    s14-non-exp-cursor-sample-keeps-raw-status-lookup
                    svex-env-lookup-of-append)))))

(local
 (defthmd s14-base-supplies-previous-non-exp-status
   (implies (s14-native-non-exp-cursor-status-state-known prior)
     (svex-env-check-boolmasks *s14-non-exp-cursor-additional-status-masks*
                              (s14-public-native-base rst rx prior)))
   :hints (("Goal"
     :use ((:instance s14-non-exp-cursor-sample-preserves-status-masks
             (masks *s14-non-exp-cursor-additional-status-masks*) (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-native-non-exp-cursor-status-state-known s14-public-native-base
               (:e s14-non-exp-status-keys-belong-to-prior-registers) (:e s14-machine-tables)
               (:e car) (:e cdr)) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-public-plus-non-exp-status-covers-the-cursor
   (implies (and (svex-env-check-boolmasks *s14-native-public-known-input-masks* env)
                 (svex-env-check-boolmasks *s14-non-exp-cursor-additional-status-masks* env))
     (svex-env-check-boolmasks *s14-native-cursor-non-exp-mask* env))
   :hints (("Goal"
     :in-theory (union-theories '(svex-env-check-boolmasks (:e svar-p)
                          (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-non-exp-cursor-row-mask-matches (rows demanded)
   (if (endp rows) t
     (and (equal (svar-boolmasks-lookup (caar rows) demanded) (cdar rows))
          (s14-non-exp-cursor-row-mask-matches (cdr rows) demanded)))))

(local
 (defthmd s14-non-exp-cursor-boolmasks-supply-per-row-check
   (implies (and (svex-env-boolmasks-ok env demanded)
                 (s14-non-exp-cursor-row-mask-matches rows demanded))
     (svex-env-check-boolmasks rows env))
   :hints (("Goal" :induct (svex-env-check-boolmasks rows env)
     :in-theory (e/d (s14-non-exp-cursor-row-mask-matches svex-env-check-boolmasks
                         svex-env-boolmasks-ok-necc) (svar-boolmasks-lookup)))
     ("Subgoal *1/2"
      :use ((:instance svex-env-boolmasks-ok-necc (boolmasks demanded) (v (caar rows))))))))

(local
 (defthmd s14-non-exp-cursor-public-masks-pass-the-checker
   (implies (svex-env-boolmasks-ok env *s14-native-public-known-input-masks*)
     (svex-env-check-boolmasks *s14-native-public-known-input-masks* env))
   :hints (("Goal"
     :use ((:instance s14-non-exp-cursor-boolmasks-supply-per-row-check
              (rows *s14-native-public-known-input-masks*)
              (demanded *s14-native-public-known-input-masks*)))
     :in-theory (union-theories '((:e s14-non-exp-cursor-row-mask-matches))
                       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-non-exp-cursor-mask-follows-from-fitted-prior-state
  (let ((base (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior))
      (s14-native-non-exp-cursor-mask-known base)))
  :hints (("Goal"
     :use (s14-native-legal-control-state-supplies-every-fitted-public-mask
           s14-base-supplies-previous-non-exp-status
           (:instance s14-public-plus-non-exp-status-covers-the-cursor
                 (env (s14-public-native-base rst rx prior)))
           (:instance svex-env-check-boolmasks-correct
                 (boolmasks *s14-native-cursor-non-exp-mask*) (env (s14-public-native-base rst rx prior)))
           (:instance s14-non-exp-cursor-public-masks-pass-the-checker
                 (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known (:e svar-boolmasks-p))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
