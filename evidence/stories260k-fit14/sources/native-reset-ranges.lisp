(in-package "SV")
(include-book "native-lower" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-machine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-native-minimum-half-clock (lower level rst rx postp)
 (let ((env (list* (cons "core_clk" level) (cons "service_rst_n" rst) (cons "uart_rx_d" rx)
                   (append (cadddr (s14-machine-tables)) lower))))
  (with-fast-alist env
   (mv (svex-alist-mono-eval (car (s14-machine-tables)) env)
       (svex-alist-mono-eval (if postp (caddr (s14-machine-tables)) (cadr (s14-machine-tables))) env)))))

(defthmd s14-native-minimum-half-clock-is-sound
 (implies (svex-env-<<= lower prior)
   (and (svex-env-<<= (mv-nth 0 (s14-native-minimum-half-clock lower level rst rx postp))
                      (mv-nth 0 (s14-native-half-clock prior level rst rx postp)))
        (svex-env-<<= (mv-nth 1 (s14-native-minimum-half-clock lower level rst rx postp))
                      (mv-nth 1 (s14-native-half-clock prior level rst rx postp)))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-minimum-half-clock s14-native-half-clock
             s14-identical-physical-pin-inputs-preserve-lower-bound s14-monotone-snapshot-bounds-actual-equations
             mv-nth (:e zp) (:e mv-nth) car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s14-minimum-reset-samples ()
 (b* (((mv low pre) (s14-native-minimum-half-clock nil 0 0 1 nil))
      ((mv & post) (s14-native-minimum-half-clock low 1 0 1 t)))
   (list pre post)))
(encapsulate ()
 (local (defthm s14-admitted-clock-pair-shape
  (and (consp (s14-native-minimum-half-clock lower level rst rx postp))
       (consp (cdr (s14-native-minimum-half-clock lower level rst rx postp))))
  :hints (("Goal" :in-theory (union-theories '(s14-native-minimum-half-clock cdr-cons) (theory 'minimal-theory))))))
 (defthmd s14-compulsory-reset-snapshots-refine-their-computed-lower-bounds
  (let ((bounds (s14-minimum-reset-samples))
        (concrete (s14-native-contact-snapshots powerup '(0 1))))
    (and (svex-env-<<= (car bounds) (car concrete))
         (svex-env-<<= (cadr bounds) (cadr concrete))))
  :hints (("Goal" :use ((:instance s14-native-minimum-half-clock-is-sound
          (lower nil) (prior (s14-native-cold powerup)) (level 0) (rst 0) (rx 1) (postp nil))
       (:instance s14-native-minimum-half-clock-is-sound
          (lower (mv-nth 0 (s14-native-minimum-half-clock nil 0 0 1 nil)))
          (prior (mv-nth 0 (s14-native-half-clock (s14-native-cold powerup) 0 0 1 nil)))
          (level 1) (rst 0) (rx 1) (postp t)))
     :in-theory (union-theories '(s14-minimum-reset-samples s14-native-contact-snapshots
       s14-native-observed-rise s14-native-minimum-half-clock-is-sound svex-env-<<=-empty
       s14-admitted-clock-pair-shape s14-half-clock-has-pair-shape
       car-cons cdr-cons mv-nth (:e car) (:e cdr) (:e mv-nth) (:e zp) (:e mv-nth)) (theory 'minimal-theory))))))
