(in-package "SV")
(include-book "source-declarations"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil
              :ttags :all)

; Declaration initializers in the authenticated source boundary.sv.
; The field order is the one used by s14-boundary-half.
(defconst *s260-rtl-boundary-initial* (take 3 *s260-declaration-values*))

(defun s260-rtl-boundary-cycle (q button lock)
  (let ((q (list (car q) (cadr q) (caddr q))))
    (s14-boundary-half (s14-boundary-half q 1 button lock) 0 button lock)))

(defun s260-rtl-boundary-from-initial-phase (fall-first button lock)
  (if fall-first
      (s14-boundary-half *s260-rtl-boundary-initial* 0 button lock)
    *s260-rtl-boundary-initial*))

(local
 (defthm s260-rtl-optional-fall-preserves-startup
   (implies (and (bitp button) (bitp lock))
            (equal (s14-boundary-half *s260-rtl-boundary-initial*
                                      0 button lock)
                   *s260-rtl-boundary-initial*))
   :hints (("Goal" :cases ((equal button 1) (equal lock 1))
            :in-theory (enable bitp)))))

(local
 (defthm s260-rtl-first-cycle-closed-form
   (implies (and (bitp button) (bitp lock))
            (equal (s260-rtl-boundary-cycle *s260-rtl-boundary-initial*
                                           button lock)
                   (list lock (+ 2 button) 0)))
   :hints (("Goal"
            :use ((:instance s14-button-and-lock-qualification
                             (old-lock 0) (old-button 3) (old-reset 0)))
            :in-theory (e/d (s260-rtl-boundary-cycle bitp)
                            (s14-boundary-half))))))

(defthm stories260k-rtl-first-two-service-edges-sample-reset
  (implies (and (bitp before-button) (bitp before-lock)
                (bitp first-button) (bitp first-lock))
    (let* ((before (s260-rtl-boundary-from-initial-phase
                    fall-first before-button before-lock))
           (after-one (s260-rtl-boundary-cycle before first-button first-lock)))
      (and (equal (caddr before) 0)
           (equal (caddr after-one) 0))))
  :hints (("Goal"
           :in-theory (e/d (s260-rtl-boundary-from-initial-phase
                            s260-rtl-first-cycle-closed-form
                            s260-rtl-optional-fall-preserves-startup)
                           (s14-boundary-half s260-rtl-boundary-cycle))))
  :rule-classes nil)

(defun s260-rtl-raw-row-p (row)
  (and (true-listp row) (equal (len row) 3)
       (bitp (car row)) (bitp (cadr row)) (bitp (caddr row))))

(defun s260-rtl-raw-history-p (rows)
  (if (atom rows)
      (null rows)
    (and (s260-rtl-raw-row-p (car rows))
         (s260-rtl-raw-history-p (cdr rows)))))

(defun s260-rtl-service-pins (rows boundary)
  (if (endp rows)
      nil
    (let ((row (car rows)))
      (cons (list (caddr boundary) (caddr row))
            (s260-rtl-service-pins
             (cdr rows) (s260-rtl-boundary-cycle boundary (car row) (cadr row)))))))

(defun s260-reset-qualification (button lock)
  (if (and (equal button 0) (equal lock 1)) 1 0))

(defun s260-expected-service-pins (rows current delayed)
  (if (endp rows)
      nil
    (let ((row (car rows)))
      (cons (list current (caddr row))
            (s260-expected-service-pins
             (cdr rows) delayed (s260-reset-qualification (car row) (cadr row)))))))

(defun s260-rtl-boundary-state-p (q)
  (and (unsigned-byte-p 2 (car q))
       (unsigned-byte-p 2 (cadr q))
       (bitp (caddr q))))

(defun s260-rtl-pending-reset-n (q)
  (if (and (logbitp 0 (car q)) (not (logbitp 0 (cadr q)))) 1 0))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local
 (fgl::def-fgl-thm s260-pending-after-shift
   (implies (and (bitp lock) (bitp button)
                 (unsigned-byte-p 2 old-lock) (unsigned-byte-p 2 old-button))
     (equal (s260-rtl-pending-reset-n
             (list (loghead 2 (+ lock (ash old-lock 1)))
                   (loghead 2 (+ button (ash old-button 1))) previous))
            (s260-reset-qualification button lock)))
   :rule-classes :rewrite))

(local
 (defthm s260-rtl-boundary-cycle-for-shaped-state
   (implies (and (s260-rtl-boundary-state-p q) (bitp button) (bitp lock))
     (equal (s260-rtl-boundary-cycle q button lock)
            (list (loghead 2 (+ lock (ash (car q) 1)))
                  (loghead 2 (+ button (ash (cadr q) 1)))
                  (s260-rtl-pending-reset-n q))))
   :hints (("Goal" :use ((:instance s14-button-and-lock-qualification
                                   (old-lock (car q)) (old-button (cadr q))
                                   (old-reset (caddr q))))
            :in-theory (e/d (s260-rtl-boundary-cycle s260-rtl-pending-reset-n
                            s260-reset-qualification)
                            (s14-boundary-half))))))

(local
 (defthm s260-rtl-service-pins-from-shaped-state
   (implies (and (s260-rtl-raw-history-p rows)
                 (s260-rtl-boundary-state-p q))
     (equal (s260-rtl-service-pins rows q)
            (s260-expected-service-pins
             rows (caddr q) (s260-rtl-pending-reset-n q))))
   :hints (("Goal" :induct (s260-rtl-service-pins rows q)
            :in-theory (disable s260-rtl-boundary-cycle s14-boundary-half
                                s260-rtl-pending-reset-n)))))

(defthm stories260k-rtl-startup-pins-follow-two-sample-reset
  (implies (and (s260-rtl-raw-history-p rows)
                (bitp before-button) (bitp before-lock))
    (equal (s260-rtl-service-pins
            rows (s260-rtl-boundary-from-initial-phase
                  fall-first before-button before-lock))
           (s260-expected-service-pins rows 0 0)))
  :hints (("Goal"
           :use ((:instance s260-rtl-service-pins-from-shaped-state
                            (q *s260-rtl-boundary-initial*)))
           :in-theory (disable s260-rtl-service-pins
                               s260-expected-service-pins
                               s14-boundary-half)))
  :rule-classes nil)
