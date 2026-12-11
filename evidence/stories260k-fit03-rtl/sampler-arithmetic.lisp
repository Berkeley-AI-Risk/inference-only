(in-package "SV")
(include-book "sampler-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/product"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "sampled-reference/sampled/cdf"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-live-rise*
  (list (cons "rst_n" 1)
        (cons "clear" 0) (cons "seed_write" 0) (cons "score_write" 0)))

(defun s03-live-sampler-env (phase fields)
  (cons (s14-old-pin "phase" phase)
        (append *s03-live-rise* (s14-delay-vars fields))))

(defconst *s03-draw-sum-equations*
  (s03-sampler-rising-equations '("sum_words" "phase")))
(defconst *s03-draw-rotate-equations*
  (s03-sampler-rising-equations '("draw_bits" "bit_index" "target_work" "phase")))

(fgl::def-fgl-thm stories260k-fit03-sampler-draw-sum-rise
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
    (equal (svexlist-eval *s03-draw-sum-equations*
                          (s03-live-sampler-env 5 (list (cons "state_lo" lo) (cons "state_hi" hi))))
           (list (acl2::ts-u64 (+ lo hi)) 6)))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-sampler-draw-rotate-rise
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 sum))
    (equal (svexlist-eval *s03-draw-rotate-equations*
                          (s03-live-sampler-env 6 (list (cons "state_lo" lo) (cons "sum_words" sum))))
           (list (acl2::ts-u64 (+ (acl2::ts-rotl sum 17) lo)) 0 0 7)))
  :rule-classes nil)

(defconst *s03-target-equations*
  (s03-sampler-rising-equations '("target_work" "draw_bits" "bit_index" "phase")))

(fgl::def-fgl-thm stories260k-fit03-sampler-product-clock
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                (unsigned-byte-p 64 draw) (unsigned-byte-p 6 index))
    (let* ((env (s03-live-sampler-env 7 (list (cons "target_work" work) (cons "total" total)
                                            (cons "draw_bits" draw) (cons "bit_index" index))))
           (addend (if (logbitp 0 draw) total 0)))
      (equal (svexlist-eval *s03-target-equations* env)
             (list (ash (+ work addend) -1) (ash draw -1)
                   (loghead 6 (1+ index)) (if (equal index 63) 8 7)))))
  :rule-classes nil)

(defconst *s03-cross-equations*
  (append (s03-sampler-pre-equations '("token" "done"))
          (s03-sampler-rising-equations '("prefix" "selected" "row" "phase"))))

(fgl::def-fgl-thm stories260k-fit03-sampler-cdf-crossing-clock
  (implies (and (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
                (unsigned-byte-p 40 target) (unsigned-byte-p 9 row)
                (unsigned-byte-p 9 selected))
    (let* ((env (s03-live-sampler-env 9 (list (cons "prefix" prefix) (cons "row_data" mass)
                                            (cons "target_work" target) (cons "row" row)
                                            (cons "selected" selected))))
           (next-prefix (+ prefix mass))
           (choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
      (equal (svexlist-eval *s03-cross-equations* env)
             (list choice (if (equal row 511) 1 0)
                   next-prefix choice (loghead 9 (1+ row)) (if (equal row 511) 0 8)))))
  :rule-classes nil)
