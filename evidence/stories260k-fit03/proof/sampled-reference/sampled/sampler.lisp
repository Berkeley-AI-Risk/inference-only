(in-package "ACL2")
(include-book "../program" :ttags nil)

; The model's raw head scores have 16 fractional bits. The Q30 ROM is
; spaced at 1/256. Sampling cuts off the tail at index 4096.
(defun ts-mass (best score table)
  (let ((index (ash (nfix (- (ifix best) (ifix score))) -8)))
    (if (< index 4096) (nfix (nth index table)) 0)))

(defun ts-maximum (scores)
  (if (endp (cdr scores)) (ifix (car scores))
    (max (ifix (car scores)) (ts-maximum (cdr scores)))))

(defun ts-masses (scores best table)
  (if (endp scores) nil
    (cons (ts-mass best (car scores) table)
          (ts-masses (cdr scores) best table))))

(defun ts-total (masses)
  (if (endp masses) 0 (+ (nfix (car masses)) (ts-total (cdr masses)))))

; Subtracting completed intervals selects the first prefix strictly above
; target. A nil tail returns the out-of-range index on invalid input.
(defun ts-select (masses target)
  (if (or (endp masses) (< (nfix target) (nfix (car masses)))) 0
    (1+ (ts-select (cdr masses) (- (nfix target) (nfix (car masses)))))))

(defun ts-u64 (x) (logand (ifix x) #xffffffffffffffff))
(defun ts-rotl (x n)
  (let ((a (ts-u64 x)) (b (mod (nfix n) 64)))
    (ts-u64 (logior (ash a b) (ash a (- b 64))))))

(defun ts-initial (seed)
  (let ((lo (ts-u64 seed)) (hi (ts-u64 (ash (ifix seed) -64))))
    (if (and (= lo 0) (= hi 0)) '(1 0) (list lo hi))))

(defun ts-draw (state-words)
  (let ((lo (ts-u64 (car state-words))) (hi (ts-u64 (cadr state-words))))
    (ts-u64 (+ (ts-rotl (+ lo hi) 17) lo))))

(defun ts-advance (state-words)
  (let* ((lo (ts-u64 (car state-words)))
         (mixed (logxor lo (ts-u64 (cadr state-words)))))
    (list (ts-u64 (logxor (ts-rotl lo 49) mixed (ash mixed 21)))
          (ts-rotl mixed 28))))

(defun ts-target (word total)
  (ash (* (ts-u64 word) (nfix total)) -64))

(defun ts-product-step (work total bit)
  (floor (+ (nfix work) (* (nfix bit) (nfix total))) 2))

(defun ts-cdf-cross-p (prefix mass target)
  (and (<= (nfix prefix) (nfix target))
       (< (nfix target) (+ (nfix prefix) (ifix mass)))))

(defun ts-sample (scores table state-words)
  (let* ((masses (ts-masses scores (ts-maximum scores) table))
         (target (ts-target (ts-draw state-words) (ts-total masses))))
    (list (ts-select masses target) (ts-advance state-words))))

(defun ts-read-logits (count ram rom tape)
  (if (zp count) nil
    (cons (tp-read (list :logit (- 512 count)) ram rom tape)
          (ts-read-logits (1- count) ram rom tape))))

; This side of the token theorem recomputes the scores from the full tape.
; It uses neither the serving cache nor scores provided by the host.
(defun ts-fresh-sample (rom tape state-words)
  (let* ((ram (tp-run-plan (tp-plan 0 (len tape)) nil rom tape))
         (scores (ts-read-logits 512 ram rom tape)))
    (ts-sample scores (car (car (tp-get :exp rom))) state-words)))

(defthm ts-positive-interval-selects-a-row
  (implies (and (natp target) (< target (ts-total masses)))
           (< (ts-select masses target) (len masses)))
  :hints (("Goal" :induct (ts-select masses target))))

(assert-event (and (equal (ts-initial 0) '(1 0))
                   (equal (ts-draw (ts-initial 0)) #x20001)
                   (equal (ts-draw (ts-initial #x123456789abcdef)) #x8bf258bf2589d035)
                   (equal (ts-draw (ts-initial (1- (expt 2 128)))) #xfffffffffffdfffe)
                   (equal (ts-select '(0 5 0 7) 5) 3)
                   (equal (ts-select '(0 0 0 1) 0) 3)
                   (equal (ts-total (make-list 512 :initial-element (expt 2 30))) (expt 2 39))
                   (equal (ts-target #xffffffffffffffff (expt 2 39)) (1- (expt 2 39)))
                   (equal (ts-mass 0 (- (ash 4096 8)) '(17)) 0)))
