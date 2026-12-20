(in-package "SV")

(include-book "attention-score-dot" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-attention-exp-terms-legal (terms)
  (if (endp terms)
      t
    (and (posp (car terms)) (<= (car terms) 1073741824)
         (fq468-attention-exp-terms-legal (cdr terms)))))

(defun fq468-attention-exp-sum (count terms)
  (if (zp count)
      0
    (+ (fq468-attention-exp-sum (1- count) terms) (nfix (nth (1- count) terms)))))

(local (defthm fq468-attention-indexed-exp-term-is-positive-and-bounded
  (implies (and (natp index) (< index (len terms)) (fq468-attention-exp-terms-legal terms))
           (and (posp (nth index terms)) (<= (nth index terms) 1073741824)))
  :hints (("Goal" :induct (nth index terms)))
  :rule-classes nil))

(local (defthm fq468-attention-exp-sum-advances-by-one-term
  (implies (natp count)
           (equal (fq468-attention-exp-sum (+ 1 count) terms)
                  (+ (fq468-attention-exp-sum count terms) (nfix (nth count terms)))))
  :hints (("Goal" :expand ((fq468-attention-exp-sum (+ 1 count) terms))
           :in-theory (disable fq468-attention-exp-sum)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-positive-exponential-prefix-fits-its-denominator
  (implies (and (natp count) (<= count (len terms)) (fq468-attention-exp-terms-legal terms))
           (and (natp (fq468-attention-exp-sum count terms))
                (<= count (fq468-attention-exp-sum count terms))
                (<= (fq468-attention-exp-sum count terms) (* 1073741824 count))))
  :hints (("Goal" :induct (fq468-attention-exp-sum count terms)
           :in-theory (disable fq468-attention-exp-terms-legal nth))
          ("Subgoal *1/2" :use ((:instance fq468-attention-indexed-exp-term-is-positive-and-bounded
                                           (index (1- count))))))
  :rule-classes nil)

(defund fq468-attention-exp-take (attention lut k outs)
  (and (equal (fq468-attention-pin 'phase attention k outs) 22)
       (equal (fq468-attention-pin 'reply-valid lut k outs) 1)))

; Each accepted exponential belongs to the active head and context index.
; The look-up operand and the saved fitted score selected for that index
; are supplied by the earlier arithmetic/ROM contracts.
(defun fq468-attention-exp-window (n k rank head terms attention lut outs)
  (if (zp n)
      t
    (let* ((take (fq468-attention-exp-take attention lut k outs))
           (term (fq468-attention-pin 'reply-value lut k outs))
           (denominator (fq468-attention-pin 'denominator attention k outs)))
      (and (implies take
                    (and (< rank (len terms))
                         (equal (fq468-attention-pin 'head attention k outs) head)
                         (equal (fq468-attention-pin 'element attention k outs) rank)
                         (equal (fq468-attention-pin 'reply-fault lut k outs) 0)
                         (equal term (nth rank terms))))
           (equal (fq468-attention-pin 'denominator attention (+ 2 k) outs)
                  (if take (loghead 42 (+ denominator term)) denominator))
           (fq468-attention-exp-window (1- n) (+ 2 k) (if take (+ 1 rank) rank) head terms attention lut outs)))))

(defun fq468-attention-exp-count (n k attention lut outs)
  (if (zp n)
      0
    (+ (if (fq468-attention-exp-take attention lut k outs) 1 0)
       (fq468-attention-exp-count (1- n) (+ 2 k) attention lut outs))))

(local (defthm fq468-attention-next-denominator-is-exact
  (implies (and (natp rank) (< rank (len terms)) (<= (len terms) 2048)
                (fq468-attention-exp-terms-legal terms))
           (equal (loghead 42 (+ (fq468-attention-exp-sum rank terms) (nth rank terms)))
                  (fq468-attention-exp-sum (+ 1 rank) terms)))
  :hints (("Goal"
           :use ((:instance fq468-attention-exp-sum-advances-by-one-term (count rank))
                 (:instance fq468-attention-indexed-exp-term-is-positive-and-bounded (index rank))
                 (:instance fq468-attention-positive-exponential-prefix-fits-its-denominator (count (+ 1 rank))))
           :in-theory (e/d (acl2::loghead-identity unsigned-byte-p acl2::integer-range-p)
                           (fq468-attention-exp-sum fq468-attention-exp-terms-legal loghead nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-denominator-follows-the-ordered-exponential-prefix
  (implies (and (natp n) (natp k) (natp rank) (<= rank (len terms)) (<= (len terms) 2048)
                (fq468-attention-exp-terms-legal terms)
                (equal (fq468-attention-pin 'denominator attention k outs) (fq468-attention-exp-sum rank terms))
                (fq468-attention-exp-window n k rank head terms attention lut outs))
           (and (<= (+ rank (fq468-attention-exp-count n k attention lut outs)) (len terms))
                (equal (fq468-attention-pin 'denominator attention (+ k (* 2 n)) outs)
                       (fq468-attention-exp-sum
                        (+ rank (fq468-attention-exp-count n k attention lut outs)) terms))))
  :hints (("Goal"
           :induct (fq468-attention-exp-window n k rank head terms attention lut outs)
           :in-theory (disable fq468-attention-exp-sum fq468-attention-exp-take
                               fq468-attention-exp-terms-legal loghead nth))
          ("Subgoal *1/2"
           :use (fq468-attention-next-denominator-is-exact)))
  :rule-classes nil)

(local (defthm fq468-attention-exp-sum-is-natural
  (natp (fq468-attention-exp-sum count terms))
  :rule-classes :type-prescription))

(local (defthm fq468-attention-exp-sum-is-monotone
  (implies (and (natp prefix) (natp total) (<= prefix total))
           (<= (fq468-attention-exp-sum prefix terms) (fq468-attention-exp-sum total terms)))
  :hints (("Goal" :induct (fq468-attention-exp-sum total terms)
           :in-theory (disable nth)))
  :rule-classes nil))

(defthm fq468-attention-probability-operand-bounds
  (let ((term (nth index terms))
        (denominator (fq468-attention-exp-sum (len terms) terms)))
    (implies (and (natp index) (< index (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms))
             (and (unsigned-byte-p 46 (* 32767 term))
                  (posp denominator) (unsigned-byte-p 42 denominator)
                  (<= term denominator))))
  :hints (("Goal"
           :use ((:instance fq468-attention-indexed-exp-term-is-positive-and-bounded)
                 (:instance fq468-attention-exp-sum-advances-by-one-term (count index))
                 (:instance fq468-attention-exp-sum-is-monotone (prefix (+ 1 index)) (total (len terms)))
                 (:instance fq468-attention-positive-exponential-prefix-fits-its-denominator (count (len terms))))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p) (fq468-attention-exp-sum nth))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-attention-probability-request-clock (attention divider k outs)
  (let ((term (fq468-attention-pin 'workspace-exponential attention k outs)))
    (and (equal (fq468-attention-pin 'phase attention k outs) 10)
         (equal (fq468-attention-pin 'request-valid divider k outs) 1)
         (equal (fq468-attention-pin 'request-ready divider k outs) 1)
         (equal (fq468-attention-pin 'numerator divider k outs)
                (loghead 46 (- (* 32768 term) term)))
         (equal (fq468-attention-pin 'divisor divider k outs)
                (fq468-attention-pin 'denominator attention k outs)))))

(defthm fq468-attention-probability-divider-takes-the-indexed-exp-and-full-denominator
  (let* ((index (fq468-attention-pin 'element attention k outs))
         (denominator (fq468-attention-exp-sum (len terms) terms)))
    (implies (and (natp index) (< index (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms)
                  (fq468-attention-probability-request-clock attention divider k outs)
                  (equal (fq468-attention-pin 'workspace-exponential attention k outs) (nth index terms))
                  (equal (fq468-attention-pin 'denominator attention k outs) denominator))
             (and (equal (fq468-attention-pin 'numerator divider k outs) (* 32767 (nth index terms)))
                  (equal (fq468-attention-pin 'divisor divider k outs) denominator)
                  (posp denominator))))
  :hints (("Goal"
           :use ((:instance fq468-attention-probability-operand-bounds
                            (index (fq468-attention-pin 'element attention k outs))))
           :in-theory (e/d (fq468-attention-probability-request-clock acl2::loghead-identity)
                           (fq468-attention-exp-sum loghead nth))
           :do-not-induct t))
  :rule-classes nil)
