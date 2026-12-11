(in-package "SV")
(include-book "source-sampled-pre-head-projection-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-wide-product-argument-width (op arg)
  (case op
    (:mul (case arg (0 47) (1 33) (otherwise nil)))
    ((:mac :msub) (case arg (0 64) (1 47) (2 33) (otherwise nil)))
    (otherwise nil)))

(defund s03-wide-product-operand-source (pc arg operand)
  (let ((bank (car operand)))
    (cond ((integerp operand) :literal)
          ((s03-ordinary-reference-bank-row bank) :ordinary)
          ((and (s03-scalar-bank-row bank) (equal operand (list bank))) :scalar)
          ((and (eq bank :rom) (member-equal pc '(6 63 94)) (equal arg 1)) :trained)
          ((and (eq bank :rom) (s03-rotary-site-operand pc)
                (equal arg (car (s03-rotary-site-operand pc)))
                (equal (cadr operand) (cadr (s03-rotary-site-operand pc)))) :rotary)
          ((and (equal arg 2) (or (and (equal pc 43) (eq bank :kc))
                                 (and (equal pc 51) (eq bank :vc)))) :cache)
          (t nil))))

(defund s03-wide-product-operand-source-width (pc arg operand)
  (let ((exception (s03-product-exceptional-operand pc arg 0 0)))
    (if exception (car exception)
      (case (s03-wide-product-operand-source pc arg operand)
        (:ordinary (cadr (s03-ordinary-reference-bank-row (car operand))))
        (:scalar (nth 4 (s03-scalar-bank-row (car operand))))
        (:trained 10)
        ((:rotary :cache) 16)
        (otherwise nil)))))

(defund s03-wide-product-operand-template-covered-p (pc arg operand width)
  (let ((source (s03-wide-product-operand-source pc arg operand))
        (source-width (s03-wide-product-operand-source-width pc arg operand)))
    (if (eq source :literal) (signed-byte-p width operand)
      (and source (posp source-width) (<= source-width width)))))

(local (defund s03-wide-product-site-argument-checked-p (pc arg)
  (let* ((instruction (nth pc *s14-pc-insns*))
         (width (s03-wide-product-argument-width (car instruction) arg))
         (operands (cddr instruction)))
    (implies (and width (not (s03-pre-head-projection-site-p pc)))
      (and (< arg (len operands))
           (s03-wide-product-operand-template-covered-p pc arg (nth arg operands) width))))))

(local (defun s03-wide-product-operand-table-checked-p (count)
  (if (zp count) t
    (let ((pc (1- count)))
      (and (s03-wide-product-site-argument-checked-p pc 0)
           (s03-wide-product-site-argument-checked-p pc 1)
           (s03-wide-product-site-argument-checked-p pc 2)
           (s03-wide-product-operand-table-checked-p pc))))))

(local (defthmd s03-every-fitted-wide-product-operand-site-has-a-source-with-the-required-width
  (s03-wide-product-operand-table-checked-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-wide-product-operand-table-checked-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-wide-product-table-covers-every-numbered-operand-at-each-entry
  (implies (and (natp pc) (natp count) (< pc count) (s03-wide-product-operand-table-checked-p count))
    (and (s03-wide-product-site-argument-checked-p pc 0)
         (s03-wide-product-site-argument-checked-p pc 1)
         (s03-wide-product-site-argument-checked-p pc 2)))
  :hints (("Goal"
           :induct (s03-wide-product-operand-table-checked-p count)
           :in-theory (enable s03-wide-product-operand-table-checked-p)))))

(local (defthmd s03-any-required-wide-product-argument-is-one-of-the-three-issued-slots
  (implies (s03-wide-product-argument-width op arg)
    (member-equal arg '(0 1 2)))
  :hints (("Goal" :in-theory (enable s03-wide-product-argument-width)))))

(defthmd s03-a-fitted-wide-product-argument-is-covered-by-its-declared-source-and-width
  (let* ((instruction (nth pc *s14-pc-insns*))
         (width (s03-wide-product-argument-width (car instruction) arg))
         (operands (cddr instruction)))
    (implies (and (natp pc) (< pc 98) width (not (s03-pre-head-projection-site-p pc)))
      (and (< arg (len operands))
           (s03-wide-product-operand-template-covered-p pc arg (nth arg operands) width))))
  :hints (("Goal"
           :use (s03-every-fitted-wide-product-operand-site-has-a-source-with-the-required-width
                 (:instance s03-the-checked-wide-product-table-covers-every-numbered-operand-at-each-entry (count 98))
                 (:instance s03-any-required-wide-product-argument-is-one-of-the-three-issued-slots
                            (op (car (nth pc *s14-pc-insns*)))))
           :in-theory (union-theories '(s03-wide-product-site-argument-checked-p member-equal
                                        (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
