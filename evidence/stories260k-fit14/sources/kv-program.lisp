(in-package "ACL2")
(include-book "program" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic-3/top" :dir :system))
(local (in-theory (disable tp-read tp-write tp-value tp-transaction tp-decode tp-attend)))
; The first attention block writes K then V for each of its 32 lanes.
; The fourth and eighth blocks consume those K and V words respectively.
(defun m5d-source-kv-copy (valuep ell pos lane ram rom tape)
  (let ((block (car (tp-attend ell pos))))
    (tp-transaction (tp-decode block (+ (* 2 lane) (if valuep 1 0))) ram rom tape)))
(defthm m5d-actual-m1-cache-fill-block-has-64-copies
 (equal (tp-count (car (tp-attend ell pos))) 64)
 :hints (("Goal" :in-theory (enable tp-attend tp-count))))
(defthm m5d-actual-m1-cache-copy-value-and-destination
 (implies (and (natp lane) (< lane 32) (natp ell) (natp pos))
  (let* ((src (list (if valuep :v :k) lane)) (dst (list (if valuep :vc :kc) ell pos lane))
         (data (tp-read src ram rom tape)))
    (equal (m5d-source-kv-copy valuep ell pos lane ram rom tape)
           (list :copy (list (list src data)) dst data))))
 :hints (("Goal" :cases (valuep) :in-theory (enable tp-attend m5d-source-kv-copy tp-decode tp-transaction tp-value))))
(defun m5d-source-attention-read (valuep ell pos head j k ram rom tape)
 (let* ((ins (car (cadr (nth (if valuep 7 3) (tp-attend ell pos)))))
        (env (list (cons 'ell ell) (cons 'pos pos) (cons 'i head) (cons 'j j) (cons 'k k))))
   (tp-transaction (list ins env) ram rom tape)))
(defthm m5d-actual-m1-attention-mac-consumes-cache
 (implies (and (natp ell) (natp pos) (natp head) (natp j) (natp k))
  (let* ((tx (m5d-source-attention-read valuep ell pos head j k ram rom tape))
         (src (list (if valuep :vc :kc) ell j (+ (* 8 (floor head 2)) k))))
   (and (equal (car tx) :mac)
        (equal (nth 2 (cadr tx)) (list src (tp-read src ram rom tape))))))
 :hints (("Goal" :cases (valuep) :in-theory (enable m5d-source-attention-read tp-attend tp-transaction))))
; Within the M1 decode, i/j/k are row-major. This theorem identifies the
; literal flat instruction index supplied to TP-DECODE for every attention
; MAC. The selected block is exactly the one that follows this layer's fill.
(local (defthm m5d-source-division-with-remainder
 (implies (and (natp q) (posp stride) (natp r) (< r stride))
     (and (equal (floor (+ (* q stride) r) stride) q)
          (equal (mod (+ (* q stride) r) stride) r)))
 :hints (("Goal" :nonlinearp t))
 :rule-classes nil))
(defthm m5d-actual-m1-attention-decoded-flat-index
 (implies (and (natp ell) (natp pos) (natp head) (< head 8) (natp j) (<= j pos) (natp k) (< k 8))
  (let* ((block (nth (if valuep 7 3) (tp-attend ell pos)))
         (index (+ (* 8 (+ (* head (1+ pos)) j)) k)))
    (equal (tp-transaction (tp-decode block index) ram rom tape)
           (m5d-source-attention-read valuep ell pos head j k ram rom tape))))
 :hints (("Goal" :cases (valuep)
           :use ((:instance m5d-source-division-with-remainder (q head) (stride (* 8 (1+ pos))) (r (+ (* 8 j) k)))
                 (:instance m5d-source-division-with-remainder (q j) (stride 8) (r k)))
           :in-theory (enable tp-attend tp-decode tp-transaction m5d-source-attention-read))))

