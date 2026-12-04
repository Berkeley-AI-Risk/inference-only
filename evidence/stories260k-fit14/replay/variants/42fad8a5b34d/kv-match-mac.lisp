(in-package "ACL2")
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable m5d-source-block m5d-pc-dim m5d-body-width m5d-within-block tp-attend tp-decode tp-transaction m5d-pc-slot m5d-hardware-coordinate-p)))
(defthm m5d-active-attention-row-is-the-actual-flat-m1-mac
 (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit) (or (equal pc 43) (equal pc 51)))
  (let* ((block (nth (if (equal pc 51) 7 3) (tp-attend ell pos))) (index (+ k (* 8 (+ j (* (1+ pos) i))))))
   (and (equal (m5d-cursor-transaction pc i j k ell pos ram rom tape) (tp-transaction (tp-decode block index) ram rom tape))
        (< i 8) (<= j pos) (< k 8))))
 :hints (("Goal" :use (m5d-kv-cursor-uses-exact-store-and-read-sites)
   :in-theory (enable m5d-hardware-coordinate-p m5d-kv-source-row m5d-cursor-transaction m5d-live-coordinate-p m5d-pc-index m5d-flat-index)
   :do-not-induct t)) :rule-classes nil)


