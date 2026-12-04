; Apply the memory bounds to the third operand of the actual original
; K/V read instructions, including a transaction retained past age zero.
(in-package "ACL2")

(include-book "reference-fitted-kv-read-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "kv-match-mac" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local
 (defthmd m5d-attention-key-lane-is-a-natural
   (implies (and (natp i) (natp k)) (natp (+ (* 8 (floor i 2)) k)))
   :hints (("Goal"
     :use ((:instance floor-bounded-by-/ (x i) (y 2)))
     :in-theory (disable floor)
     :do-not-induct t))))

(defthmd m5d-pc43-and-pc51-canonical-transaction-cache-arguments-are-signed16
  (let* ((index (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc index ell pos rom tape))
         (tx (m5d-cursor-transaction pc i j k ell pos ram rom tape)))
    (implies (and (member-equal pc '(43 51)) (m5d-live-coordinate-p pc age i j k ell pos limit))
      (signed-byte-p 16 (cadr (nth 2 (cadr tx))))))
  :hints (("Goal"
    :cases ((equal pc 43))
    :use ((:instance m5d-active-attention-row-is-the-actual-flat-m1-mac
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
          (:instance s14-real-score-mac-at-every-channel
            (h i) (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
          (:instance s14-every-real-attention-value-mac-uses-its-own-p-and-v
            (h i) (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
          (:instance m5d-live-pc43-and-pc51-cache-read-words-fit-the-signed16-lanes
            (bank (if (equal pc 43) :kc :vc)) (layer ell) (time j) (lane (+ (* 8 (floor i 2)) k)))
          m5d-attention-key-lane-is-a-natural)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p s14-cache-bank-p s14-att-mac-index)
                   (m5d-pc-index m5d-pc-dim m5d-pc-slot m5d-computational-prefix-at-site
                    m5d-cursor-transaction tp-transaction tp-decode tp-read tp-attend floor signed-byte-p))
    :do-not-induct t)))

(defthmd m5d-the-original-reached-attention-transaction-has-a-signed16-cache-argument
  (let* ((view (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))
         (s (car view)))
    (implies (and (member-equal pc '(43 51)) (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (equal (m5d-reference-cursor s)
                         (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))
                  (equal (len (tp-get :tape s)) (1+ limit)))
      (signed-byte-p 16 (cadr (nth 2 (cadr (m5d-inflight rom s)))))))
  :hints (("Goal"
    :use (m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
          (:instance m5d-pc43-and-pc51-canonical-transaction-cache-arguments-are-signed16
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through
                                      history edge rom (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-cursor-transaction) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
