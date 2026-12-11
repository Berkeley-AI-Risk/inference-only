(in-package "SV")
(include-book "sampler-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampler-draw-from-two-source-clocks (lo hi)
  (let* ((sum (svexlist-eval *s03-draw-sum-equations*
                    (s03-live-sampler-env 5 (list (cons "state_lo" lo) (cons "state_hi" hi)))))
         (draw (svexlist-eval *s03-draw-rotate-equations*
                    (s03-live-sampler-env (cadr sum)
                                          (list (cons "state_lo" lo) (cons "sum_words" (car sum)))))))
    (car draw)))

(local (defthmd s03-truncating-the-word-again-does-not-change-it
  (equal (acl2::ts-u64 (acl2::ts-u64 x)) (acl2::ts-u64 x))
  :hints (("Goal" :in-theory (enable acl2::ts-u64)))))

(local (defthmd s03-rotation-of-the-truncated-sum-keeps-the-same-bits
  (equal (acl2::ts-rotl (acl2::ts-u64 x) n) (acl2::ts-rotl x n))
  :hints (("Goal" :in-theory (enable acl2::ts-rotl s03-truncating-the-word-again-does-not-change-it)))))

(local (defthmd s03-sampler-u64-is-a-word
  (and (unsigned-byte-p 64 (acl2::ts-u64 x))
       (implies (unsigned-byte-p 64 x) (equal (acl2::ts-u64 x) x)))
  :hints (("Goal" :in-theory (enable acl2::ts-u64)))))

(defthm stories260k-fit03-two-source-draw-clocks-produce-the-reference-random-word
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (let ((draw (s03-sampler-draw-from-two-source-clocks lo hi)))
      (and (unsigned-byte-p 64 draw) (equal draw (acl2::ts-draw (list lo hi))))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-draw-sum-rise
                 (:instance stories260k-fit03-sampler-draw-rotate-rise (sum (acl2::ts-u64 (+ lo hi)))))
           :in-theory (e/d (s03-sampler-draw-from-two-source-clocks s03-sampler-u64-is-a-word
                            s03-rotation-of-the-truncated-sum-keeps-the-same-bits acl2::ts-draw)
                           (svexlist-eval s03-live-sampler-env acl2::ts-u64 acl2::ts-rotl))))
  :rule-classes nil)
