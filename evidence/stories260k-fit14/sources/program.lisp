(in-package "ACL2")

; A block is (extents instructions layer position). Its loop indices i, j, k
; run in row-major order. Each instruction is (operator destination source...).
; All addresses are logical scalar ports. The only data-indexed ROMs are the
; token embedding and the bounded exponential lookup.
(defun tp-block (dims body layer pos)
  (list dims body layer pos))

(defun tp-rms (gain input width layer pos)
  (list
   (tp-block nil '((:copy (:ss) 0)) layer pos)
   (tp-block (list width) `((:mac (:ss) (:ss) (,input i) (,input i))) layer pos)
   (tp-block nil '((:mac (:den) 10737 (:ss) 256)
                   (:isqrt (:den) (:den))) layer pos)
   (tp-block (list width)
             `((:mul (:a) (,input i) (:rom ,gain ell 0 i))
               (:mul (:a) (:a) 512)
               (:div (:a) (:a) (:den))
               (:sat (:n i) (:a))) layer pos)))

(defun tp-project (weights src dst rows cols divisor layer pos)
  (list
   (tp-block (list rows) `((:copy (,dst i) 0)) layer pos)
   (tp-block (list rows cols)
             `((:mac (,dst i) (,dst i) (:rom ,weights ell i j) (,src j)))
             layer pos)
   (tp-block (list rows) `((:div (:a) (,dst i) ,divisor)
                           (:sat (,dst i) (:a))) layer pos)))

(defun tp-rope (src n layer pos)
  ; The even element must remain available until the odd result is formed.
  (list (tp-block (list n)
                  `((:mul (:a) (,src (twice i)) (:rom :cos 0 pos (pair i)))
                    (:msub (:b) (:a) (,src (odd i)) (:rom :sin 0 pos (pair i)))
                    (:mul (:a) (,src (twice i)) (:rom :sin 0 pos (pair i)))
                    (:mac (:c) (:a) (,src (odd i)) (:rom :cos 0 pos (pair i)))
                    (:div (:b) (:b) 16384)
                    (:div (:c) (:c) 16384)
                    (:sat (,src (twice i)) (:b))
                    (:sat (,src (odd i)) (:c))) layer pos)))

(defun tp-attend (layer pos)
  (let ((times (+ 1 (nfix pos))))
    (list
     (tp-block '(32) '((:copy (:kc ell pos i) (:k i))
                       (:copy (:vc ell pos i) (:v i))) layer pos)
     (tp-block '(8) '((:copy (:max i) -1099511627776)
                      (:copy (:sum i) 0)) layer pos)
     (tp-block (list 8 times) '((:copy (:score i j) 0)) layer pos)
     (tp-block (list 8 times 8)
               '((:mac (:score i j) (:score i j) (:q (qcoord i k))
                       (:kc ell j (kvcoord i k)))) layer pos)
     (tp-block (list 8 times)
               '((:mul (:a) (:score i j) 11585)
                 (:div (:score i j) (:a) 8388608)
                 (:max (:max i) (:max i) (:score i j))) layer pos)
     (tp-block (list 8 times)
               '((:sub (:a) (:max i) (:score i j))
                 (:lut (:prob i j) (:a))
                 (:add (:sum i) (:sum i) (:prob i j))) layer pos)
     (tp-block '(64) '((:copy (:att i) 0)) layer pos)
     (tp-block (list 8 times 8)
               '((:mac (:att (qcoord i k)) (:att (qcoord i k)) (:prob i j)
                       (:vc ell j (kvcoord i k)))) layer pos)
     (tp-block '(64) '((:div (:att i) (:att i) (:sum (head i)))) layer pos))))

(defun tp-layer (layer pos)
  (append (tp-rms :an :x 64 layer pos)
          (tp-project :wq :n :q 64 64 256 layer pos)
          (tp-project :wk :n :k 32 64 256 layer pos)
          (tp-project :wv :n :v 32 64 512 layer pos)
          (tp-rope :q 32 layer pos)
          (tp-rope :k 16 layer pos)
          (tp-attend layer pos)
          (tp-project :wo :att :out 64 64 512 layer pos)
          (list (tp-block '(64) '((:add (:a) (:x i) (:out i))
                                  (:sat (:x i) (:a))) layer pos))
          (tp-rms :fn :x 64 layer pos)
          (tp-project :w1 :n :gate 172 64 512 layer pos)
          (tp-project :w3 :n :up 172 64 512 layer pos)
          (list (tp-block '(172)
                          '((:abs (:a) (:gate i))
                            (:lut (:e) (:a))
                            (:sign-select (:a) (:gate i) (:e) 1073741824)
                            (:mul (:b) (:gate i) (:up i))
                            (:mul (:b) (:b) (:a))
                            (:add (:a) 1073741824 (:e))
                            (:mul (:a) (:a) 256)
                            (:div (:b) (:b) (:a))
                            (:sat (:gate i) (:b))) layer pos))
          (tp-project :w2 :gate :out 64 172 512 layer pos)
          (list (tp-block '(64) '((:add (:a) (:x i) (:out i))
                                  (:sat (:x i) (:a))) layer pos))))

(defun tp-layers (remaining pos)
  (if (zp remaining) nil
    (append (tp-layer (- 5 remaining) pos)
            (tp-layers (1- remaining) pos))))

(defun tp-position (pos)
  (append (list (tp-block nil '((:copy (:token) (:tape pos))) 0 pos)
                (tp-block '(64) '((:embed (:x i) (:token) i)) 0 pos))
          (tp-layers 5 pos)))

(defun tp-head (pos)
  (append (tp-rms :final :x 64 0 pos)
          (list (tp-block '(512) '((:copy (:logit i) 0)) 0 pos)
                (tp-block '(512 64)
                          '((:mac (:logit i) (:logit i) (:rom :emb 0 i j) (:n j))) 0 pos)
                (tp-block nil '((:copy (:best) (:logit 0))
                                (:copy (:winner) 0)) 0 pos)
                (tp-block '(512) '((:winner (:winner) (:logit i) (:best) i (:winner))
                                   (:max (:best) (:best) (:logit i))) 0 pos))))

(defun tp-plan (pos remaining)
  (if (zp remaining) (tp-head (1- pos))
    (append (tp-position pos) (tp-plan (1+ pos) (1- remaining)))))

(defun tp-get (key alist) (cdr (assoc-equal key alist)))

(defun tp-index (x env)
  (if (atom x) (if (integerp x) x (nfix (tp-get x env)))
    (let ((a (nfix (tp-get (cadr x) env))) (b (nfix (tp-get (caddr x) env))))
      (case (car x)
        (twice (* 2 a)) (odd (+ 1 (* 2 a))) (pair (mod a 4)) (head (floor a 8))
        (qcoord (+ (* 8 a) b)) (kvcoord (+ (* 8 (floor a 2)) b))
        (otherwise 0)))))

(defun tp-indices (xs env)
  (if (atom xs) nil (cons (tp-index (car xs) env) (tp-indices (cdr xs) env))))

(defun tp-address (x env)
  (if (eq (car x) :rom)
      (list* :rom (cadr x) (tp-indices (cddr x) env))
    (cons (car x) (tp-indices (cdr x) env))))

(defun tp-product (xs)
  (if (atom xs) 1 (* (nfix (car xs)) (tp-product (cdr xs)))))

(defun tp-loop-env (dims vars index)
  (if (atom dims) nil
    (let ((stride (max 1 (tp-product (cdr dims)))))
      (acons (car vars) (floor (nfix index) stride)
             (tp-loop-env (cdr dims) (cdr vars) (mod (nfix index) stride))))))

(defun tp-decode (block n)
  (let* ((body (cadr block)) (width (max 1 (len body)))
         (env (list* (cons 'ell (nth 2 block)) (cons 'pos (nth 3 block))
                     (tp-loop-env (car block) '(i j k) (floor (nfix n) width)))))
    (list (nth (mod (nfix n) width) body) env)))

(defun tp-count (block) (* (tp-product (car block)) (len (cadr block))))

; ROM tensor layout is layer / row / column. Other storage is banked by
; object and indices; each bank's last index addresses its scalar words.
(defun tp-read (addr ram rom tape)
  (case (car addr)
    (:rom (ifix (nth (nth 4 addr) (nth (nth 3 addr) (nth (nth 2 addr)
                                                        (tp-get (cadr addr) rom))))))
    (:tape (ifix (nth (cadr addr) tape)))
    (otherwise (let ((bank (butlast addr 1)))
                 (ifix (tp-get (car (last addr)) (tp-get bank ram)))))))

(defun tp-write (addr val ram)
  (let ((bank (butlast addr 1)))
    (put-assoc-equal bank
                     (put-assoc-equal (car (last addr)) val (tp-get bank ram)) ram)))

(defun tp-args (operands env ram rom tape)
  (if (atom operands) nil
    (let* ((x (car operands)) (ref (if (consp x) (tp-address x env) :immediate))
           (val (if (consp x) (tp-read ref ram rom tape) (tp-index x env))))
      (cons (list ref val) (tp-args (cdr operands) env ram rom tape)))))

(defun tp-root-iter (n bit acc)
  (declare (xargs :measure (nfix bit)))
  (if (zp bit) (nfix acc)
    (let ((trial (+ (nfix acc) (ash 1 (1- bit)))))
      (tp-root-iter n (1- bit) (if (<= (* trial trial) (nfix n)) trial acc)))))

(defun tp-value (op args)
  (let ((a (cadar args)) (b (cadadr args)) (c (cadr (nth 2 args))))
    (case op
      (:copy a) (:add (+ a b)) (:sub (- a b)) (:mul (* a b))
      (:mac (+ a (* b c))) (:msub (- a (* b c))) (:abs (abs a))
      (:div (round a (max 1 b))) (:sat (max -32768 (min 32767 a)))
      (:isqrt (tp-root-iter a (integer-length (nfix a)) 0))
      (:max (max a b)) (:sign-select (if (< a 0) b c))
      (:winner (if (> a b) c (cadr (nth 3 args))))
      (otherwise 0))))

(defun tp-transaction (decoded ram rom tape)
  (let* ((ins (car decoded)) (env (cadr decoded)) (op (car ins))
         (dst (tp-address (cadr ins) env)) (args (tp-args (cddr ins) env ram rom tape))
         (addr (case op (:embed (list :rom :emb 0 (cadar args) (cadadr args)))
                        (:lut (list :rom :exp 0 0 (max 0 (min 4096 (cadar args)))))
                        (otherwise nil))))
    (if addr
        (let ((val (tp-read addr ram rom tape)))
          (list op (append args (list (list addr val))) dst val))
      (list op args dst (tp-value op args)))))

(defun tp-run-block (remaining block ram rom tape)
  (if (zp remaining) ram
    (let ((tx (tp-transaction (tp-decode block (- (tp-count block) remaining))
                              ram rom tape)))
      (tp-run-block (1- remaining) block (tp-write (nth 2 tx) (nth 3 tx) ram) rom tape))))

(defun tp-run-plan (plan ram rom tape)
  (if (atom plan) ram
    (tp-run-plan (cdr plan) (tp-run-block (tp-count (car plan)) (car plan) ram rom tape)
                 rom tape)))

(defun tp-greedy (rom tape)
  (tp-read '(:winner) (tp-run-plan (tp-plan 0 (len tape)) nil rom tape) rom tape))
