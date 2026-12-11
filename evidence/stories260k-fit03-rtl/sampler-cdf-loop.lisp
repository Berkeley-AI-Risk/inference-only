(in-package "SV")
(include-book "sampler-mass-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampler-cross-row (row prefix target selected mass)
  (svexlist-eval *s03-cross-equations*
    (s03-live-sampler-env 9
      (list (cons "prefix" prefix) (cons "row_data" mass) (cons "target_work" target)
            (cons "row" row) (cons "selected" selected)))))

(defun s03-sampler-cross-rows (masses prefix target row selected)
  (if (endp masses) selected
    (let ((next (s03-sampler-cross-row row prefix target selected (car masses))))
      (if (endp (cdr masses)) (car next)
        (s03-sampler-cross-rows (cdr masses) (nth 2 next) target (nth 4 next) (nth 3 next))))))

(local (defthmd s03-sampler-cross-row-follows-the-reference
  (implies (and (natp row) (< row 512)
                (natp prefix) (<= prefix (* row #x40000000))
                (natp mass) (<= mass #x40000000)
                (unsigned-byte-p 40 target) (unsigned-byte-p 9 selected))
    (let* ((next (s03-sampler-cross-row row prefix target selected mass))
           (choice (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))
      (and (equal next (list choice (if (equal row 511) 1 0)
                             (+ prefix mass) choice (if (equal row 511) 0 (1+ row))
                             (if (equal row 511) 0 8)))
           (unsigned-byte-p 9 choice)
           (natp (+ prefix mass))
           (<= (+ prefix mass) (* (1+ row) #x40000000)))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-cdf-crossing-clock)
           :in-theory (e/d (s03-sampler-cross-row unsigned-byte-p integer-range-p)
                           (svexlist-eval s03-live-sampler-env acl2::ts-cdf-cross-p loghead))))))

(local (defthmd s03-sampler-cross-rows-follow-the-reference-scan
  (implies (and (natp row) (<= (+ row (len masses)) 512)
                (natp prefix) (<= prefix (* row #x40000000))
                (acl2::ts-q30-masses-p masses)
                (unsigned-byte-p 40 target) (unsigned-byte-p 9 selected))
    (equal (s03-sampler-cross-rows masses prefix target row selected)
           (acl2::ts-scan-cdf masses prefix target row selected)))
  :hints (("Goal"
           :induct (s03-sampler-cross-rows masses prefix target row selected)
           :in-theory (e/d (s03-sampler-cross-row-follows-the-reference)
                           (s03-sampler-cross-row acl2::ts-cdf-cross-p))))))

(defthm stories260k-fit03-source-crossing-clocks-select-the-first-mass-interval
  (implies (and (equal (len masses) 512) (acl2::ts-q30-masses-p masses)
                (unsigned-byte-p 40 target) (< target (acl2::ts-total masses)))
    (equal (s03-sampler-cross-rows masses 0 target 0 0)
           (acl2::ts-select masses target)))
  :hints (("Goal"
           :use ((:instance s03-sampler-cross-rows-follow-the-reference-scan
                            (prefix 0) (row 0) (selected 0))
                 acl2::ts-scanning-all-masses-returns-the-first-strict-crossing)
           :in-theory (disable s03-sampler-cross-rows acl2::ts-scan-cdf acl2::ts-select acl2::ts-total)))
  :rule-classes nil)
