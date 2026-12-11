(in-package "SV")
(include-book "sampler-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-score-equations* (s03-sampler-rising-equations '("maximum" "phase")))

(fgl::def-fgl-thm stories260k-fit03-sampler-score-write-updates-the-maximum
  (implies (and (unsigned-byte-p 9 index)
                (unsigned-byte-p 40 word) (unsigned-byte-p 40 prior-max))
    (let* ((env (list* (cons "score_write" 1)
                      (cons "score_index" index)
                      (cons "score" word)
                      (s03-live-sampler-env 0 (list (cons "maximum" prior-max)))))
           (maximum (if (or (equal index 0) (> (logext 40 word) (logext 40 prior-max)))
                        word prior-max)))
      (equal (svexlist-eval *s03-score-equations* env)
             (list maximum (if (equal index 511) 1 0)))))
  :rule-classes nil)

(defconst *s03-gap-equations* (s03-sampler-rising-equations '("difference" "phase")))

(fgl::def-fgl-thm stories260k-fit03-sampler-mass-gap-clock
  (implies (and (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 word))
    (equal (svexlist-eval
            *s03-gap-equations*
            (s03-live-sampler-env 2 (list (cons "maximum" maximum) (cons "row_data" word))))
           (list (loghead 40 (- (logext 40 maximum) (logext 40 word))) 3)))
  :rule-classes nil)

(defconst *s03-mass-sum-equations* (s03-sampler-rising-equations '("total" "row" "phase")))

(fgl::def-fgl-thm stories260k-fit03-sampler-mass-sum-clock
  (implies (and (unsigned-byte-p 39 total) (unsigned-byte-p 31 mass) (unsigned-byte-p 9 row))
    (equal (svexlist-eval
            *s03-mass-sum-equations*
            (s03-live-sampler-env 4 (list (cons "total" total) (cons "mass" mass) (cons "row" row))))
           (list (+ total mass) (loghead 9 (1+ row)) (if (equal row 511) 5 1))))
  :rule-classes nil)

(defconst *s03-done-equations* (s03-sampler-pre-equations '("done" "busy")))
(defconst *s03-phase-equations* (s03-sampler-rising-equations '("phase")))

(fgl::def-fgl-thm stories260k-fit03-source-done-is-exactly-the-live-terminal-crossing
  (implies (and (bitp rst) (bitp clear) (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row))
    (equal (svexlist-eval *s03-done-equations*
                          (list (cons "rst_n" rst) (cons "clear" clear)
                                (s14-old-pin "phase" phase) (s14-old-pin "row" row)))
           (list (if (and (eql rst 1) (eql clear 0) (eql phase 9) (eql row 511)) 1 0)
                 (if (eql phase 0) 0 1))))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-source-reset-and-clear-abort-sampler-control
  (implies (and (bitp rst) (bitp clear) (or (equal rst 0) (equal clear 1)))
    (equal (svexlist-eval *s03-phase-equations*
                          (list (cons "rst_n" rst) (cons "clear" clear)
                                (s14-old-pin "phase" phase)))
           '(0)))
  :rule-classes nil)
