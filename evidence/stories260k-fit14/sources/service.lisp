(in-package "ACL2")
(include-book "program" :ttags nil)

(defconst *tp-context* 128)
(defconst *tp-bit-clocks* 234)

(defun tp-crc-bits (n v)
  (if (zp n) v
    (tp-crc-bits (1- n) (logxor (logand 255 (ash v 1))
                                 (if (logbitp 7 v) 7 0)))))
(defun tp-crc (bytes acc)
  (if (endp bytes) acc
    (tp-crc (cdr bytes) (tp-crc-bits 8 (logxor acc (car bytes))))))
(defun tp-frame (magic code tok)
  (let ((bytes (list magic code (mod tok 256) (floor tok 256))))
    (append bytes (list (tp-crc bytes 0)))))

; RX samples one binary level per rising edge, through two synchronizer FFs.
; The byte becomes available to the command parser one clock after sampling
; the stop bit, as for a clocked consumer of fixed_uart_rx.byte_valid_o.
(defun tp-rx-reset () '(1 1 :idle 0 0 0 nil))
(defun tp-rx (pin rx)
  (let* ((sample (nth 1 rx)) (mode (nth 2 rx)) (left (nth 3 rx))
         (bit (nth 4 rx)) (data (nth 5 rx)) (period *tp-bit-clocks*)
         (s (cond ((eq mode :idle)
                   (if (eql sample 1) '(:idle 0 0 0 nil)
                     (list :start (1- (floor period 2)) 0 0 nil)))
                  ((posp left) (list mode (1- left) bit data nil))
                  ((eq mode :start)
                   (if (eql sample 1) '(:idle 0 0 0 nil)
                     (list :data (1- period) 0 0 nil)))
                  ((eq mode :data)
                   (list (if (eql bit 7) :stop :data) (1- period) (1+ bit)
                         (+ data (ash sample bit)) nil))
                  (t (list :idle 0 0 0 (and (eql sample 1) data))))))
    (list* pin (car rx) s)))

(defun tp-packet (byte partial)
  (cond ((null byte) (mv nil partial))
        ((and (null partial) (not (eql byte #xa5))) (mv nil nil))
        ((equal (len partial) 4) (mv (append partial (list byte)) nil))
        (t (mv nil (append partial (list byte))))))

(defun tp-kind (frame)
  (cond ((not frame) nil)
        ((or (not (eql (tp-crc (take 4 frame) 0) (nth 4 frame)))
             (> (nth 3 frame) 15) (> (nth 1 frame) 2)) :malformed)
        (t (nth 1 frame))))
(defun tp-token (frame) (+ (nfix (nth 2 frame)) (* 256 (nfix (nth 3 frame)))))

(defun tp-tx-pin (tx)
  (if (atom (car tx)) 1
    (let ((bit (floor (nfix (cadr tx)) *tp-bit-clocks*)))
      (cond ((zp bit) 0)
            ((<= bit 8) (if (logbitp (1- bit) (caar tx)) 1 0))
            (t 1)))))
(defun tp-tx-advance (tx)
  (if (atom (car tx)) nil
    (if (< (cadr tx) (* 10 *tp-bit-clocks*))
        (list (car tx) (1+ (cadr tx)))
      (and (cdar tx) (list (cdar tx) 0)))))

(defun tp-set (key val s) (put-assoc-equal key val s))
(defun tp-reply (kind tok s)
  (tp-set :partial nil (tp-set :tx (list (tp-frame #x5a kind tok) 0) s)))
(defun tp-reset () (list (cons :rx (tp-rx-reset))))

(defun tp-slot (op) (if (member-eq op '(:isqrt :div)) 128 8))

(defun tp-reads (args owner)
  (if (endp args) nil
    (if (eq (caar args) :immediate) (tp-reads (cdr args) owner)
      (cons (list :read owner (caar args) (cadar args))
            (tp-reads (cdr args) owner)))))

; The program counter is direct evidence of which compiled operation owns
; each port use, including on finite prefixes ending halfway through a slot.
(defun tp-engine (rom s)
  (let* ((plan (tp-get :plan s)) (block (car plan)) (n (nfix (tp-get :index s)))
         (age (nfix (tp-get :age s))) (owner (tp-get :owner s))
         (tape (tp-get :tape s)) (ram (tp-get :ram s))
         (tx (if (zp age) (tp-transaction (tp-decode block n) ram rom tape)
               (tp-get :txn s)))
         (op (car tx)) (args (cadr tx)) (dst (nth 2 tx)) (val (nth 3 tx))
         (indexed (member-eq op '(:embed :lut)))
         (lastp (equal age (1- (tp-slot op))))
         (end-block (equal (1+ n) (tp-count block)))
         (done (and lastp end-block (endp (cdr plan))))
         (events (cond ((zp age) (tp-reads (if indexed (butlast args 1) args) owner))
                       ((and (equal age 1) indexed) (tp-reads (last args) owner))
                       ((equal age 2) (list (list :issue owner op args dst)))
                       (lastp (list (list :write owner dst val)))
                       (t nil)))
         (s (if (zp age) (tp-set :txn tx s) s)))
    (if (not lastp) (mv (tp-set :age (1+ age) s) events nil)
      (let* ((ram (tp-write dst val ram))
             (s (tp-set :ram ram
                        (tp-set :index (if end-block 0 (1+ n))
                                (tp-set :plan (if end-block (cdr plan) plan)
                                        (tp-set :age 0 s))))))
        (if (not done) (mv s events nil)
          (let* ((ans (tp-read '(:winner) ram rom tape))
                 (s (tp-reply #x81 ans (tp-set :cached (len tape)
                                               (tp-set :tape (append tape (list ans)) s)))))
            (mv s (append events (list (list :read owner '(:winner) ans)
                                       (list :write owner (list :tape (len tape)) ans)))
                (list tape ans))))))))

(defun tp-dispatch (rom packet edge s)
  (let* ((op (tp-kind packet)) (tok (tp-token packet))
         (tape (tp-get :tape s)) (busy (tp-get :plan s)))
    (cond
     ((and (eql op 2) (eql tok 0))
      (mv (tp-reply #x82 0 (tp-set :rx (tp-get :rx s) nil))
          (list (list :invalidate edge)) nil))
     (busy (tp-engine rom s))
     ((null op) (mv s nil nil))
     ((eq op :malformed) (mv (tp-reply #xcf 0 s) nil nil))
     ((eql op 0)
      (if (and (< tok 512) (< (len tape) *tp-context*))
          (mv (tp-reply #x80 0 (tp-set :tape (append tape (list tok)) s))
              (list (list :write edge (list :tape (len tape)) tok)) nil)
        (mv (tp-reply #xc0 0 s) nil nil)))
     ((eql op 1)
      (if (and (eql tok 0) (consp tape) (<= (len tape) *tp-context*))
          (let ((start (nfix (tp-get :cached s))))
            (mv (tp-set :plan (tp-plan start (- (len tape) start))
                        (tp-set :index 0 (tp-set :age 0 (tp-set :owner edge s)))) nil nil))
        (mv (tp-reply #xc1 0 s) nil nil)))
     (t (mv (tp-reply #xc2 0 s) nil nil)))))

; Input pair (reset_n RX). Start immediately after one compulsory reset edge.
; A low reset cancels any partial frame, transmission or model operation.
(defun tp-cycle (pins edge rom s)
  (if (not (eql (car pins) 1)) (mv (tp-reset) '((:reset)) nil)
    (let* ((rx (tp-get :rx s)) (byte (nth 6 rx))
           (s (tp-set :rx (tp-rx (cadr pins) rx) s)))
      (if (tp-get :tx s)
          (mv (tp-set :tx (tp-tx-advance (tp-get :tx s)) s) nil nil)
        (mv-let (packet partial) (tp-packet byte (tp-get :partial s))
          (tp-dispatch rom packet edge (tp-set :partial partial s)))))))

(defun tp-pins-p (xs)
  (if (atom xs) (null xs)
    (and (true-listp (car xs)) (equal (len (car xs)) 2)
         (bitp (caar xs)) (bitp (cadar xs)) (tp-pins-p (cdr xs)))))

; The implementation supplies ALL driven pins and monitored scalar events at
; each edge, in fixed port order. Equality rejects extra pins, extra accesses,
; duplicate operations, late bits, silent completions and suffix truncation.
(defun tp-matches (history records edge rom s)
  (if (endp history) (null records)
    (mv-let (next effects commit) (tp-cycle (car history) edge rom s)
      (and (consp records)
           (equal (car records)
                  (list (list (cons :uart-tx (tp-tx-pin (tp-get :tx next)))) effects))
           (or (not commit)
               (equal (cadr commit) (tp-greedy rom (car commit))))
           (tp-matches (cdr history) (cdr records) (1+ edge) rom next)))))

; Inert ACL2 event data. M5 binds the two implementation symbols to the
; pinned elaboration and image, then submits THIS event for certification.
; The reset edge itself is observed, including its physical enables.
(defconst *tp-top-event*
  '(defthm stories260k-inference-only
     (implies (tp-pins-p history)
              (let ((observed (stories260k-board-run-from-reset powerup history)))
                (and (consp observed)
                     (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
                     (tp-matches history (cdr observed) 1
                                 (stories260k-fixed-rom) (tp-reset)))))
     :rule-classes nil))
