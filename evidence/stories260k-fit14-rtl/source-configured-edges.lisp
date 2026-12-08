(in-package "SV")
(include-book "source-startup" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configuration" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s260-extracted-input-has-priority
  (implies (and (svar-p key) (member-equal key (svarlist-fix keys)))
    (equal (svex-env-lookup key (append (svex-env-extract keys fixed) prior))
           (svex-env-lookup key fixed)))
  :hints (("Goal" :induct (len keys)
           :in-theory (enable svex-env-lookup svarlist-fix svex-env-extract))))

(defthmd s260-lookup-beyond-pins
  (implies (and (svar-p key) (not (equal key "clk")) (not (equal key "rst_n")) (not (equal key "uart_rx")))
    (equal (svex-env-lookup key (list* (cons "clk" clk) (cons "rst_n" rst) (cons "uart_rx" rx) rest))
           (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup))))
(defthmd s260-configured-input-visible
  (implies (and (svar-p key) (not (equal key "clk")) (not (equal key "rst_n")) (not (equal key "uart_rx"))
                (member-equal key (svarlist-fix (s260-path-keys *s260-fixed-input-paths*))))
    (equal (svex-env-lookup key (s260-driving-env prior level rst rx fixed))
           (svex-env-lookup key fixed)))
  :hints (("Goal" :in-theory (union-theories '(s260-driving-env s260-lookup-beyond-pins
                                               s260-extracted-input-has-priority)
                                              (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-half-clock-uses-the-same-configured-model
  (implies (member-equal name '(("core" . "weight_rom")
                                ("core" "rotary_rom" . "ram_MEM")
                                ("core" "exponential" . "endpoint_value")
                                ("core" "exponential" . "value_mem")))
    (let ((key (make-svar :name name)))
      (equal (svex-env-lookup key (s260-driving-env prior level rst rx (s260-source-configuration)))
             (svex-env-lookup key (s260-source-configuration)))))
  :hints (("Goal" :use ((:instance s260-configured-input-visible
                       (key (make-svar :name name)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(member-equal (:e svar-p) (:e equal) (:e svarlist-fix)
                      (:e s260-path-keys) (:e svar) (:e member-equal) car-cons cdr-cons)
                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-configured-service-is-quiet-on-every-reset
  (s260-every-reset-sample-p (cons '(0 1) history) (s260-configured-run-from-reset history powerup))
  :hints (("Goal" :in-theory (union-theories '(s260-configured-run-from-reset
                stories260k-rtl-every-reset-edge-drives-idle-tx-and-suppresses-work)
                (theory 'minimal-theory)))))

(defun s260-source-board-trace (rows fall-first before-button before-lock powerup)
  (b* ((q (s260-rtl-boundary-from-initial-phase fall-first before-button before-lock))
       (pins (s260-rtl-service-pins rows q))
       (initial (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)))
    (s260-source-trace pins initial (s260-source-configuration))))

(defthm stories260k-rtl-board-reset-samples-are-quiet-on-the-qualified-history
  (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock))
    (s260-every-reset-sample-p (s260-expected-service-pins rows 0 0)
      (s260-source-board-trace rows fall-first before-button before-lock powerup)))
  :hints (("Goal" :use (stories260k-rtl-startup-pins-follow-two-sample-reset)
           :in-theory (union-theories '(s260-source-board-trace
                 stories260k-rtl-every-reset-edge-drives-idle-tx-and-suppresses-work)
                 (theory 'minimal-theory)))))
