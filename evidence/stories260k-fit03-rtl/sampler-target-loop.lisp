(in-package "SV")
(include-book "sampler-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-sampler-product-next (work draw total index)
  (svexlist-eval *s03-target-equations*
    (s03-live-sampler-env 7 (list (cons "target_work" work) (cons "total" total)
                                (cons "draw_bits" draw) (cons "bit_index" index)))))

(defun s03-sampler-product-run (clocks regs total)
  (if (zp clocks) regs
    (s03-sampler-product-run (1- clocks)
      (s03-sampler-product-next (car regs) (cadr regs) total (caddr regs)) total)))

(local (fgl::def-fgl-thm s03-sampler-product-bit-arithmetic
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                (<= work total) (unsigned-byte-p 64 draw))
    (let ((addend (if (logbitp 0 draw) total 0)))
      (and (equal addend (* (loghead 1 draw) total))
           (unsigned-byte-p 40 (ash (+ work addend) -1))
           (<= (ash (+ work addend) -1) total)
           (unsigned-byte-p 64 (ash draw -1)))))
  :rule-classes nil))

(local (defthmd s03-product-half-and-remainder
  (implies (natp word)
    (and (equal (ash word -1) (floor word 2))
         (equal (loghead 1 word) (mod word 2))))
  :hints (("Goal"
           :use ((:instance acl2::floor-normalize-denominator (acl2::i word) (acl2::j 2)))
           :in-theory (e/d (ash loghead acl2::imod acl2::ifloor acl2::expt2)
                           (acl2::floor-normalize-denominator acl2::floor-of-*-of-/-and-1))))))

(local (defthmd s03-sampler-product-run-uses-the-reference-step
  (implies (and (unsigned-byte-p 40 work) (unsigned-byte-p 40 total)
                (<= work total) (unsigned-byte-p 64 draw) (unsigned-byte-p 6 index))
    (let* ((next (s03-sampler-product-next work draw total index))
           (reference (acl2::ts-product-step work total (mod draw 2))))
      (and (equal next (list reference (floor draw 2) (loghead 6 (1+ index))
                             (if (equal index 63) 8 7)))
           (unsigned-byte-p 40 reference)
           (<= reference total)
           (unsigned-byte-p 64 (floor draw 2))
           (unsigned-byte-p 6 (loghead 6 (1+ index))))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-product-clock s03-sampler-product-bit-arithmetic
                 (:instance s03-product-half-and-remainder (word draw))
                 (:instance s03-product-half-and-remainder
                            (word (+ work (if (logbitp 0 draw) total 0)))))
           :in-theory (e/d (s03-sampler-product-next acl2::ts-product-step)
                           (svexlist-eval s03-live-sampler-env ash loghead logbitp floor mod))))))

(local (defthmd s03-sampler-product-run-retires-the-reference-accumulator
  (implies (and (natp clocks) (<= clocks 64)
                (unsigned-byte-p 40 (car regs)) (unsigned-byte-p 40 total)
                (<= (car regs) total) (unsigned-byte-p 64 (cadr regs))
                (unsigned-byte-p 6 (caddr regs)))
    (equal (car (s03-sampler-product-run clocks regs total))
           (acl2::ts-product-clock-loop clocks (cadr regs) total (car regs))))
  :hints (("Goal"
           :induct (s03-sampler-product-run clocks regs total)
           :in-theory (e/d (s03-sampler-product-run-uses-the-reference-step)
                           (s03-sampler-product-next acl2::ts-product-step
                            acl2::ts-product-loop-sums-the-consumed-bits))))))

(defthm stories260k-fit03-sixty-four-source-product-clocks-compute-the-sampling-target
  (implies (and (unsigned-byte-p 64 draw) (unsigned-byte-p 40 total))
    (equal (car (s03-sampler-product-run 64 (list 0 draw 0 7) total))
           (acl2::ts-target draw total)))
  :hints (("Goal"
           :use ((:instance s03-sampler-product-run-retires-the-reference-accumulator
                            (clocks 64) (regs (list 0 draw 0 7)))
                 (:instance acl2::ts-64-product-clocks-compute-the-sampling-target
                            (acl2::word draw) (acl2::total total)))
           :in-theory (disable s03-sampler-product-run s03-sampler-product-next
                               acl2::ts-product-clock-loop acl2::ts-target)))
  :rule-classes nil)
