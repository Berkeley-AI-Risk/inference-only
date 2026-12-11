(in-package "SV")
(include-book "source-pre-head-fetch-local-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-direct-fetch-operand-class-checked-p (pc arg)
  (b* ((operands (cddr (nth pc *s14-pc-insns*)))
       (operand (nth arg operands))
       (bank (car operand))
       (rotary (s03-rotary-site-operand pc)))
    (and (not (and (eq bank :rom) (eq (cadr operand) :exp)))
         (or (not (consp operand))
             (s03-ordinary-reference-bank-row bank)
             (and (s03-scalar-bank-row bank) (equal operand (list bank)))
             (and (equal pc 0) (equal arg 0) (eq bank :tape))
             (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (equal arg 1)
                  (eq (s14-read-bank operand) :weights))
             (and rotary (equal arg (car rotary)) (eq (s14-read-bank operand) :rotary))
             (and (equal arg 2) (or (and (equal pc 43) (eq bank :kc))
                                    (and (equal pc 51) (eq bank :vc))))))))

(local (defun s03-all-arguments-for-a-direct-fetch-site-are-checked-p (pc count)
  (if (zp count) t
    (and (s03-direct-fetch-operand-class-checked-p pc (1- count))
         (s03-all-arguments-for-a-direct-fetch-site-are-checked-p pc (1- count))))))

(local (defun s03-all-direct-fetch-sites-are-checked-p (count)
  (if (zp count) t
    (let* ((pc (1- count)) (arity (len (cddr (nth pc *s14-pc-insns*)))))
      (and (s03-all-arguments-for-a-direct-fetch-site-are-checked-p pc arity)
           (s03-all-direct-fetch-sites-are-checked-p pc))))))

(local (defthmd s03-the-compiled-direct-fetch-classifications-are-checked-for-the-pre-head
  (s03-all-direct-fetch-sites-are-checked-p 98)
  :hints (("Goal" :in-theory (union-theories '((:e s03-all-direct-fetch-sites-are-checked-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-checking-the-fetch-source-sites-covers-each-site-before-the-count
  (implies (and (natp pc) (< pc (nfix count)) (s03-all-direct-fetch-sites-are-checked-p count))
    (s03-all-arguments-for-a-direct-fetch-site-are-checked-p pc (len (cddr (nth pc *s14-pc-insns*)))))
  :hints (("Goal" :induct (s03-all-direct-fetch-sites-are-checked-p count)
           :in-theory (e/d (s03-all-direct-fetch-sites-are-checked-p)
                           (s03-all-arguments-for-a-direct-fetch-site-are-checked-p nth))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-checked-site-arguments-cover-each-argument-before-the-count
  (implies (and (natp arg) (< arg (nfix count)) (s03-all-arguments-for-a-direct-fetch-site-are-checked-p pc count))
    (s03-direct-fetch-operand-class-checked-p pc arg))
  :hints (("Goal" :induct (s03-all-arguments-for-a-direct-fetch-site-are-checked-p pc count)
           :in-theory (e/d (s03-all-arguments-for-a-direct-fetch-site-are-checked-p)
                           (s03-direct-fetch-operand-class-checked-p))
           :do-not '(generalize eliminate-destructors)))))

(defthmd s03-each-numbered-direct-fetch-operand-has-a-checked-source-read-class
  (implies (and (natp pc) (< pc 98) (natp arg) (< arg (len (cddr (nth pc *s14-pc-insns*)))))
    (s03-direct-fetch-operand-class-checked-p pc arg))
  :hints (("Goal"
           :use (s03-the-compiled-direct-fetch-classifications-are-checked-for-the-pre-head
                 (:instance s03-checking-the-fetch-source-sites-covers-each-site-before-the-count (count 98))
                 (:instance s03-the-checked-site-arguments-cover-each-argument-before-the-count
                            (count (len (cddr (nth pc *s14-pc-insns*))))))
           :in-theory (union-theories '(nfix (:type-prescription len) (:e nfix)) (theory 'minimal-theory))
           :do-not-induct t)))
