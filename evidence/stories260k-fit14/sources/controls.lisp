(in-package "ACL2")
(include-book "service" :ttags nil)

(defun tp-repeat (n x)
  (if (zp n) nil (cons x (tp-repeat (1- n) x))))
(defun tp-bit (n x) (if (logbitp n x) 1 0))

(defun tp-byte-pins (b)
  (append (tp-repeat *tp-bit-clocks* '(1 0))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 0 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 1 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 2 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 3 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 4 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 5 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 6 b)))
          (tp-repeat *tp-bit-clocks* (list 1 (tp-bit 7 b)))
          (tp-repeat *tp-bit-clocks* '(1 1))))
(defun tp-wire (bytes)
  (if (endp bytes) nil (append (tp-byte-pins (car bytes)) (tp-wire (cdr bytes)))))
(defun tp-drive (pins edge s)
  (if (endp pins) s
    (mv-let (s2 effects commit) (tp-cycle (car pins) edge nil s)
      (declare (ignore effects commit))
      (tp-drive (cdr pins) (1+ edge) s2))))
(defun tp-command (code tok s)
  (tp-drive (tp-wire (tp-frame #xa5 code tok)) 1 s))
(defun tp-idle (s)
  (tp-drive (tp-repeat (* 51 *tp-bit-clocks*) '(1 1)) 20000 s))
(defun tp-answer (s) (car (tp-get :tx s)))

; Literal from the published post-CLEAR example. Also checks byte order.
(assert-event (equal (tp-frame #x5a #x81 85) '(90 129 85 0 77)))
(assert-event (equal (tp-root-iter 65535 16 0) 255))
(assert-event (equal (tp-value :div '((:immediate -5) (:immediate 2))) -2))
(assert-event (equal (tp-value :div '((:immediate 7) (:immediate 2))) 4))

(defconst *tp-append-test* (tp-command 0 511 (tp-reset)))
(assert-event (equal (tp-get :tape *tp-append-test*) '(511)))
(assert-event (equal (tp-answer *tp-append-test*) (tp-frame #x5a #x80 0)))
(assert-event (equal (tp-answer (tp-command 1 0 (tp-reset))) (tp-frame #x5a #xc1 0)))
(assert-event (equal (tp-answer (tp-command 0 512 (tp-reset))) (tp-frame #x5a #xc0 0)))
(assert-event (equal (tp-answer (tp-command 2 7 (tp-reset))) (tp-frame #x5a #xc2 0)))
(assert-event (equal (tp-answer (tp-drive (tp-wire '(165 0 3 0 0)) 1 (tp-reset)))
                     (tp-frame #x5a #xcf 0)))
(assert-event (equal (tp-answer (tp-command 0 0 (tp-set :tape (tp-repeat 128 1) (tp-reset))))
                     (tp-frame #x5a #xc0 0)))
(assert-event (equal (tp-answer (tp-command 1 0 (tp-set :tape (tp-repeat 129 1) (tp-reset))))
                     (tp-frame #x5a #xc1 0)))

; A reset-reachable busy CLEAR, with real pin histories for all three frames.
(defconst *tp-busy-test* (tp-command 1 0 (tp-idle *tp-append-test*)))
(assert-event (consp (tp-get :plan *tp-busy-test*)))
(defconst *tp-clear-test* (tp-command 2 0 *tp-busy-test*))
(assert-event (and (equal (tp-answer *tp-clear-test*) (tp-frame #x5a #x82 0))
                   (not (tp-get :tape *tp-clear-test*))
                   (not (tp-get :plan *tp-clear-test*))
                   (not (tp-get :ram *tp-clear-test*))))
(assert-event (equal (tp-answer (tp-command 1 0 (tp-idle *tp-clear-test*)))
                     (tp-frame #x5a #xc1 0)))

; Force these failures on the same idle prefix, where TX always looks right.
(assert-event (tp-matches '((1 1)) '((((:uart-tx . 1)) nil)) 1 nil (tp-reset)))
(assert-event (not (tp-matches '((1 1)) '((((:uart-tx . 1)) ((:read 0 (:kc 0 0 0) 0))))
                               1 nil (tp-reset))))
(assert-event (not (tp-matches '((1 1)) '((((:uart-tx . 1) (:debug . 0)) nil))
                               1 nil (tp-reset))))
(assert-event (not (tp-matches '((1 1)) nil 1 nil (tp-reset))))
(assert-event (not (tp-matches '((1 1)) '((((:uart-tx . 0)) nil)) 1 nil (tp-reset))))

(defthm tp-rms-radicand-fits-original-u45-port
  (implies (and (natp sum-of-squares) (<= sum-of-squares (* 64 32768 32768)))
           (unsigned-byte-p 45 (+ (* 256 sum-of-squares) 10737)))
  :rule-classes nil)

; Interrupt the iterative divider after issue. No architectural result is
; visible before the destination write, including on the truncated prefix.
(defconst *tp-div-slot*
  (tp-set :plan (list (tp-block nil '((:div (:a) 7 2)) 0 0))
          (tp-set :owner 19 (tp-reset))))
(defconst *tp-div-issued*
  (tp-drive '((1 1) (1 1)) 20 *tp-div-slot*))
(defun tp-test-effects (pins edge s)
  (mv-let (next effects commit) (tp-cycle pins edge nil s)
    (declare (ignore next commit))
    effects))
(assert-event (equal (tp-test-effects '(1 1) 22 *tp-div-issued*)
                     '((:issue 19 :div ((:immediate 7) (:immediate 2)) (:a)))))
(assert-event (equal (tp-test-effects '(0 1) 23 (tp-drive '((1 1)) 22 *tp-div-issued*))
                     '((:reset))))
(assert-event (not (tp-get :ram (tp-drive '((1 1) (0 1)) 22 *tp-div-issued*))))

(defun tp-body-clocks (body)
  (if (endp body) 0
    (+ (tp-slot (caar body)) (tp-body-clocks (cdr body)))))
(defun tp-plan-clocks (plan)
  (if (endp plan) 0
    (+ (* (tp-product (caar plan)) (tp-body-clocks (cadar plan)))
       (tp-plan-clocks (cdr plan)))))
