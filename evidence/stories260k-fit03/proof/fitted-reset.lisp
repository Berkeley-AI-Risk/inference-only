(in-package "SV")
(include-book "fitted-machine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-known" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun ts-machine-minimum (prior level reset rx)
  (let ((env (list* (cons "core_clk" level) (cons "service_rst_n" reset) (cons "uart_rx_d" rx)
                    (append (caddr (ts-machine-tables)) prior))))
    (with-fast-alist env
      (mv (svex-alist-mono-eval (car (ts-machine-tables)) env)
          (svex-alist-mono-eval (cadr (ts-machine-tables)) env)))))

(defthmd ts-machine-minimum-is-sound
  (implies (svex-env-<<= lower prior)
           (and (svex-env-<<= (mv-nth 0 (ts-machine-minimum lower level reset rx))
                             (mv-nth 0 (ts-machine-half-clock prior level reset rx)))
                (svex-env-<<= (mv-nth 1 (ts-machine-minimum lower level reset rx))
                             (mv-nth 1 (ts-machine-half-clock prior level reset rx)))))
  :hints (("Goal" :in-theory (union-theories
           '(ts-machine-minimum ts-machine-half-clock s14-identical-physical-pin-inputs-preserve-lower-bound
             s14-monotone-snapshot-bounds-actual-equations car-cons cdr-cons (:e mv-nth) mv-nth (:e zp))
           (theory 'minimal-theory)))))

(defund ts-minimum-reset-post (rx)
  (b* (((mv low &) (ts-machine-minimum nil 0 0 rx))
       ((mv & post) (ts-machine-minimum low 1 0 rx)))
    post))

(local (defthmd ts-fitted-reset-bounds
  (svex-env-<<= (ts-minimum-reset-post rx) (mv-nth 2 (ts-machine-rise prior (list 0 rx))))
  :hints (("Goal" :use ((:instance ts-machine-minimum-is-sound (lower nil) (level 0) (reset 0))
                         (:instance ts-machine-minimum-is-sound
                            (prior (mv-nth 0 (ts-machine-half-clock prior 0 0 rx)))
                            (lower (mv-nth 0 (ts-machine-minimum nil 0 0 rx))) (level 1) (reset 0)))
           :in-theory (union-theories
             '(ts-minimum-reset-post ts-machine-rise svex-env-<<=-empty
               car-cons cdr-cons (:e mv-nth) mv-nth (:e zp))
             (theory 'minimal-theory))))))

(defun ts-reset-bit-pairs (name count value)
  (if (zp count) nil
    (let ((index (1- count)))
      (acons (concatenate 'string name "[" (str::natstr index) "]")
             (if (logbitp index value) 1 0)
             (ts-reset-bit-pairs name index value)))))

(defconst *ts-reset-post-values*
  (append '(("uart_tx" . 1) ("rx_valid" . 0) ("sending" . 0) ("core_busy" . 0)
            ("seed_write" . 0) ("commit" . 0) ("tape_write" . 0))
          (ts-reset-bit-pairs "phase" 4 0)
          (ts-reset-bit-pairs "rx_index" 5 0)
          (ts-reset-bit-pairs "length" 8 0)
          (ts-reset-bit-pairs "seed_lo" 64 1) (ts-reset-bit-pairs "seed_hi" 64 0)
          (ts-reset-bit-pairs "state_lo" 64 1) (ts-reset-bit-pairs "state_hi" 64 0)))

(defun ts-reset-contact-values-p (want observed)
  (if (endp want) t
    (and (bitp (cdar want))
         (equal (svex-env-lookup (caar want) observed) (cdar want))
         (ts-reset-contact-values-p (cdr want) observed))))

(local (defthmd ts-reset-contacts-survive-refinement
  (implies (and (svex-env-<<= lo hi) (ts-reset-contact-values-p want lo))
           (ts-reset-contact-values-p want hi))
  :hints (("Goal" :induct (ts-reset-contact-values-p want lo)
           :in-theory (enable s14-fully-known-physical-probe-agrees-in-every-refinement)))))

(local (defthmd ts-reset-contact-values-of-computed-bound
  (implies (bitp rx)
           (ts-reset-contact-values-p *ts-reset-post-values* (ts-minimum-reset-post rx)))
  :hints (("Goal" :in-theory (union-theories
             '(bitp (:e ts-reset-contact-values-p) (:e ts-minimum-reset-post))
             (theory 'minimal-theory))))))

(defthm ts-fitted-asserted-reset-initializes-real-observed-registers
  (implies (bitp rx)
           (ts-reset-contact-values-p *ts-reset-post-values*
                                      (mv-nth 2 (ts-machine-rise prior (list 0 rx)))))
  :rule-classes nil
  :hints (("Goal" :use (ts-reset-contact-values-of-computed-bound ts-fitted-reset-bounds
                         (:instance ts-reset-contacts-survive-refinement
                            (want *ts-reset-post-values*) (lo (ts-minimum-reset-post rx))
                            (hi (mv-nth 2 (ts-machine-rise prior (list 0 rx))))))
           :in-theory (theory 'minimal-theory))))
