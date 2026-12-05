(in-package "ACL2")
(include-book "service" :ttags nil)

(defun ts-load-scores (scores i s)
  (if (endp scores) s
    (ts-load-scores (cdr scores) (1+ (nfix i)) (ts-score i (car scores) s))))

(defun ts-run-sampler (count rom s)
  (if (zp count) (mv s nil)
    (mv-let (next effects commit) (ts-sample-clock rom s)
      (declare (ignore effects))
      (if commit (mv next (list count commit))
        (ts-run-sampler (1- count) rom next)))))

(defun ts-check-clocked-sample (scores table rng)
  (let* ((rom (list (cons :exp (list (list table)))))
         (seeded (ts-update (list :owner 17 :rng rng :tape '(1)) (ts-reset)))
         (loaded (ts-load-scores scores 0 seeded)) (want (ts-sample scores table rng)))
    (mv-let (next result) (ts-run-sampler 3138 rom loaded)
      (and (equal result (list 1 (append (list '(1) rng) want)))
           (equal (tp-get :rng next) (cadr want))
           (equal (tp-get :tape next) (list 1 (car want)))))))

(defthm ts-clear-discards-any-in-flight-sample
  (let ((packet (tp-frame #xa5 2 0)))
    (mv-let (next events commit) (ts-dispatch rom packet edge s)
      (declare (ignore events))
      (and (not commit) (not (tp-get :plan next)) (not (tp-get :phase next))
           (not (tp-get :tape next))
           (equal (tp-get :rng next) (ts-initial (tp-get :seed s))))))
  :hints (("Goal" :in-theory (e/d (ts-dispatch tp-kind tp-token ts-update tp-reply tp-get tp-set)
                                   (ts-core-clock ts-sample-clock ts-initial tp-dispatch)))))

(assert-event
 (and
  (equal (mv-list 3 (ts-parse nil '(165 3 2 99) 9359)) '(:timeout nil 0))
  (equal (mv-list 3 (ts-parse 0 '(165 3 2 99) 9359)) '(nil (165 3 2 99 0) 0))
  (equal (mv-list 3 (ts-parse nil '(165) 9359)) '(nil (165) 0))
  (let* ((s (ts-update '(:phase :cross :row 511 :rng (7 9) :seed 17 :tape (1)) nil))
         (res (mv-list 3 (ts-cycle '(0 0) 40 nil s))))
    (and (equal (car res) (ts-reset)) (equal (cadr res) '((:reset))) (null (caddr res))))))

(assert-event
 (let* ((s (ts-update '(:phase :cross :row 511 :rng (7 9) :tape (1)
                        :partial (165 3 2 99) :wait 20)
                      (ts-reset)))
        (result (mv-list 3 (ts-cycle '(1 1) 40 nil s)))
        (next (car result)))
   (and (consp (caddr result))
        (null (tp-get :partial next))
        (equal (tp-get :wait next) 0))))
