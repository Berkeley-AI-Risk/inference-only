(in-package "ACL2")
(include-book "cursor-arguments" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "kv-program" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(defun m5d-kv-source-row (pc ell pos)
 (let* ((b (m5d-source-block pc ell pos)) (ni (m5d-pc-dim pc ell pos 0)) (nj (m5d-pc-dim pc ell pos 1)) (nk (m5d-pc-dim pc ell pos 2))
        (off (m5d-within-block pc)) (ins (nth off (cadr b))))
   (and (<= ni 512) (<= nj 256) (<= nk 8)
     (if (or (equal pc 38) (equal pc 39))
       (and (equal ni 32) (equal nj 1) (equal nk 1) (equal (m5d-pc-slot pc ell pos) 8)
            (equal b (car (tp-attend ell pos))) (equal (m5d-body-width pc) 2) (equal off (if (equal pc 39) 1 0)))
       (not (member-equal (car (cadr ins)) '(:kc :vc))))
     (implies (or (equal pc 43) (equal pc 51))
       (and (equal ni 8) (equal nj (1+ pos)) (equal nk 8)
            (equal b (nth (if (equal pc 51) 7 3) (tp-attend ell pos))) (equal off 0) (equal (m5d-body-width pc) 1))))))
(defun m5d-kv-source-pcs (n ell pos) (or (zp n) (and (m5d-kv-source-row (1- n) ell pos) (m5d-kv-source-pcs (1- n) ell pos))))
(defun m5d-kv-source-layers (n pos) (or (zp n) (and (m5d-kv-source-pcs 104 (1- n) pos) (m5d-kv-source-layers (1- n) pos))))
(defun m5d-kv-source-positions (n) (or (zp n) (and (m5d-kv-source-layers 5 (1- n)) (m5d-kv-source-positions (1- n)))))
(assert-event (m5d-kv-source-positions 128))
(local (in-theory (disable m5d-kv-source-pcs m5d-kv-source-layers m5d-kv-source-row tp-attend tp-decode tp-transaction tp-args tp-address tp-value tp-read tp-write
 m5d-source-block m5d-remaining-plan m5d-within-block m5d-body-width m5d-pc-slot m5d-pc-dim m5d-pc-index m5d-flat-index m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-source-kv-copy m5d-logical-cursor m5d-inflight tp-engine m5d-reference-cursor)))
(local (defthm m5d-kv-source-at-pos
 (implies (and (natp n) (natp pos) (< pos n) (m5d-kv-source-positions n)) (m5d-kv-source-layers 5 pos)) :hints (("Goal" :induct (m5d-kv-source-positions n)))))
(local (defthm m5d-kv-source-at-layer
 (implies (and (natp n) (natp ell) (< ell n) (m5d-kv-source-layers n pos)) (m5d-kv-source-pcs 104 ell pos))
 :hints (("Goal" :induct (m5d-kv-source-layers n pos) :in-theory (enable m5d-kv-source-layers)))))
(local (defthm m5d-kv-source-at-pc
 (implies (and (natp n) (natp pc) (< pc n) (m5d-kv-source-pcs n ell pos)) (m5d-kv-source-row pc ell pos))
 :hints (("Goal" :induct (m5d-kv-source-pcs n ell pos) :in-theory (enable m5d-kv-source-pcs)))))
(defthm m5d-kv-cursor-uses-exact-store-and-read-sites
 (implies (m5d-hardware-coordinate-p pc ell pos limit) (m5d-kv-source-row pc ell pos))
 :hints (("Goal" :use ((:instance m5d-kv-source-at-pos (n 128)) (:instance m5d-kv-source-at-layer (n 5)) (:instance m5d-kv-source-at-pc (n 104)))
 :in-theory (e/d (m5d-hardware-coordinate-p (:e m5d-kv-source-positions)) (m5d-kv-source-positions m5d-kv-source-at-pos m5d-kv-source-at-layer m5d-kv-source-at-pc)))) :rule-classes nil)
(defun m5d-cursor-transaction (pc i j k ell pos ram rom tape)
 (tp-transaction (tp-decode (m5d-source-block pc ell pos) (m5d-pc-index pc ell pos i j k)) ram rom tape))
(defun m5d-retiring-source-p (pc age ell pos) (equal (1+ age) (m5d-pc-slot pc ell pos)))
(defun m5d-ram-after-cursor-clock (pc age i j k ell pos ram rom tape)
 (let ((tx (m5d-cursor-transaction pc i j k ell pos ram rom tape)))
   (if (m5d-retiring-source-p pc age ell pos) (tp-write (nth 2 tx) (nth 3 tx) ram) ram)))
(local (defthm m5d-tx-destination
 (equal (nth 2 (tp-transaction (list ins env) ram rom tape)) (tp-address (cadr ins) env))
 :hints (("Goal" :in-theory (enable tp-transaction)))))
(local (defthm m5d-addr-register-equals-template
 (equal (car (tp-address form env)) (car form)) :hints (("Goal" :in-theory (enable tp-address)))))
(local (defthm m5d-bank-name-of-long-address
 (implies (member-equal (car (butlast addr 1)) '(:kc :vc)) (equal (car (butlast addr 1)) (car addr)))
 :hints (("Goal" :in-theory (enable butlast take))) :rule-classes nil))
(defthm m5d-non-store-row-has-a-disjoint-m1-destination
 (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit) (not (equal pc 38)) (not (equal pc 39)))
  (let ((tx (m5d-cursor-transaction pc i j k ell pos ram rom tape)))
   (not (member-equal (car (butlast (nth 2 tx) 1)) '(:kc :vc)))))
 :hints (("Goal" :use (m5d-kv-cursor-uses-exact-store-and-read-sites m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
   (:instance m5d-bank-name-of-long-address (addr (nth 2 (m5d-cursor-transaction pc i j k ell pos ram rom tape)))))
   :in-theory (enable m5d-cursor-transaction m5d-live-coordinate-p m5d-kv-source-row)
   :do-not-induct t)) :rule-classes nil)
(defthm m5d-cache-copy-is-the-current-actual-source-transaction
 (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit) (or (equal pc 38) (equal pc 39)))
  (equal (m5d-cursor-transaction pc i j k ell pos ram rom tape) (m5d-source-kv-copy (equal pc 39) ell pos i ram rom tape)))
 :hints (("Goal" :use (m5d-kv-cursor-uses-exact-store-and-read-sites)
   :in-theory (e/d (m5d-kv-source-row m5d-cursor-transaction m5d-source-kv-copy m5d-live-coordinate-p m5d-pc-index m5d-flat-index)
                   (m5d-actual-m1-cache-copy-value-and-destination)) :do-not-induct t)) :rule-classes nil)
(local (defthm m5d-cache-get-set-fields (equal (tp-get k (tp-set h v s)) (if (equal h k) v (tp-get k s)))
 :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-set tp-get)))))
(local (defthm m5d-running-m1-ram-step
 (implies (m5d-engine-valid rom s)
  (let ((tx (m5d-inflight rom s)) (ram (tp-get :ram s)))
    (equal (tp-get :ram (mv-nth 0 (tp-engine rom s)))
           (if (equal (1+ (tp-get :age s)) (tp-slot (car tx))) (tp-write (nth 2 tx) (nth 3 tx) ram) ram))))
 :hints (("Goal" :in-theory (e/d (tp-engine m5d-inflight m5d-engine-valid tp-reply) (tp-slot tp-get tp-set tp-transaction tp-decode tp-write tp-read tp-frame tp-reads m5d-positive-blocks)) :do-not-induct t)) :rule-classes nil))
(local (defthm m5d-tx-op (equal (car (tp-transaction decoded ram rom tape)) (caar decoded)) :hints (("Goal" :in-theory (enable tp-transaction)))))
(local (defthm m5d-valid-index-natural
 (implies (m5d-engine-valid rom s) (natp (tp-get :index s))) :hints (("Goal" :in-theory (enable m5d-engine-valid))) :rule-classes nil))
(defthm m5d-refining-cursor-clock-computes-actual-engine-ram
 (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
  (m5d-engine-valid rom s) (equal (m5d-reference-cursor s) (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))))
  (equal (tp-get :ram (mv-nth 0 (tp-engine rom s)))
         (m5d-ram-after-cursor-clock pc age i j k ell pos (tp-get :ram s) rom (tp-get :tape s))))
 :hints (("Goal" :use (m5d-running-m1-ram-step m5d-valid-index-natural m5d-source-current-block-and-extents
  m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position)
  :in-theory (e/d (m5d-live-coordinate-p m5d-inflight m5d-reference-cursor m5d-logical-cursor m5d-pc-index m5d-pc-dim m5d-within-block m5d-body-width
          m5d-retiring-source-p m5d-pc-slot m5d-cursor-transaction m5d-ram-after-cursor-clock)
     (m5d-layout tp-slot m5d-engine-valid tp-get tp-set m5d-flat-index tp-decode tp-transaction tp-product tp-count m5d-loop-bindings))
    :do-not-induct t)) :rule-classes nil)



