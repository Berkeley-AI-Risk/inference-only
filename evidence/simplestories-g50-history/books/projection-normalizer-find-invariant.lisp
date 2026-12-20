(in-package "SV")

(include-book "projection-normalizer-find-evaluation" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "nrm-arith" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-find-prefix-agrees-with-fits (slot candidate all-fit values exps)
  (iff (and (equal all-fit 1)
            (acl2::ssv-fits (nthcdr slot values) (nthcdr slot exps) candidate))
       (acl2::ssv-fits values exps candidate)))

(local (defthm fq468-projection-find-suffix-uses-the-scalar-rounded-row
  (let* ((value (nth slot values)) (amount (- candidate (nth slot exps)))
         (rounded (acl2::ssv-rne-shift value amount)))
    (implies (and (natp slot) (< slot (len values)) (equal (len exps) (len values))
                  (integerp candidate) (integerp (nth slot exps)))
             (equal (acl2::ssv-fits (nthcdr slot values) (nthcdr slot exps) candidate)
                    (and (acl2::ssv-i16-p rounded)
                         (acl2::ssv-fits (nthcdr (+ 1 slot) values) (nthcdr (+ 1 slot) exps) candidate)))))
  :hints (("Goal"
           :use ((:instance acl2::nrm-fits-at-row
                    (acl2::i slot) (acl2::e candidate) (acl2::values values) (acl2::exps exps))
                 (:instance acl2::nrm-rne-shift-of-zero (acl2::shift (- candidate (nth slot exps)))))
           :in-theory (e/d (acl2::ssv-i16-p)
                            (acl2::ssv-fits acl2::ssv-rne-shift acl2::nrm-rne-shift-of-zero nth nthcdr))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-find-prefix-agrees-with-fits-after-a-nonterminal-row
  (let* ((rounded (acl2::ssv-rne-shift (nth slot values) (- candidate (nth slot exps))))
         (after (fq468-projection-find-evaluate-row rows slot candidate all-fit rounded)))
    (implies (and (natp slot) (< (+ 1 slot) rows) (equal (len values) rows) (equal (len exps) rows)
                  (integerp candidate) (integerp (nth slot exps))
                  (fq468-projection-find-prefix-agrees-with-fits slot candidate all-fit values exps))
             (and (equal (first after) 4) (equal (third after) (+ 1 slot)) (equal (fourth after) candidate)
                  (fq468-projection-find-prefix-agrees-with-fits
                   (third after) (fourth after) (fifth after) values exps))))
  :hints (("Goal"
           :use fq468-projection-find-suffix-uses-the-scalar-rounded-row
           :in-theory (e/d (fq468-projection-find-evaluate-row fq468-projection-find-prefix-agrees-with-fits)
                            (acl2::ssv-fits acl2::ssv-rne-shift acl2::ssv-i16-p nth nthcdr))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-final-find-row-decides-whether-the-scalar-candidate-fits
  (let* ((slot (1- rows))
         (rounded (acl2::ssv-rne-shift (nth slot values) (- candidate (nth slot exps))))
         (after (fq468-projection-find-evaluate-row rows slot candidate all-fit rounded)))
    (implies (and (posp rows) (equal (len values) rows) (equal (len exps) rows)
                  (integerp candidate) (integerp (nth slot exps)) (unsigned-byte-p 1 all-fit)
                  (fq468-projection-find-prefix-agrees-with-fits slot candidate all-fit values exps))
             (equal after (cond ((acl2::ssv-fits values exps candidate) (list 7 rows 0 candidate 1 0))
                                ((equal candidate 31) (list 15 rows 0 31 0 1))
                                (t (list 4 rows 0 (+ 1 candidate) 1 0))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-find-suffix-uses-the-scalar-rounded-row (slot (1- rows)))
                 (:instance acl2::nrm-fits-past-the-rows
                    (acl2::values values) (acl2::exps (nthcdr rows exps)) (acl2::e candidate)))
           :in-theory (e/d (fq468-projection-find-evaluate-row fq468-projection-find-prefix-agrees-with-fits
                            unsigned-byte-p)
                            (acl2::ssv-fits acl2::ssv-rne-shift acl2::ssv-i16-p nth nthcdr
                             acl2::nrm-fits-past-the-rows))
           :do-not-induct t))
  :rule-classes nil)

