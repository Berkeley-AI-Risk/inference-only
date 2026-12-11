(in-package "ACL2")
(include-book "cursor-arguments/cursor-arguments" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cold-scratch/cold-scratch" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-numbered-site-index-environment (i j k ell pos)
  (pairlis$ '(i j k ell pos) (list i j k ell pos)))

(defund s03-decoded-site-index-environment (extents i j k ell pos)
  (list* (cons 'ell ell) (cons 'pos pos) (m5d-loop-bindings extents i j k)))

(defun-sk s03-normalized-reference-index-environments-agree-p (left right)
  (forall name (equal (nfix (tp-get name left)) (nfix (tp-get name right)))))

(local (defthm s03-a-missing-loop-dimension-makes-its-bounded-index-zero
  (implies (and (natp n) (< n 1)) (equal (nfix n) 0))))

(local (defthmd s03-the-explicit-site-and-the-decoded-site-have-the-same-reference-index
  (implies (and (natp i) (< i (or (car extents) 1))
                (natp j) (< j (or (cadr extents) 1))
                (natp k) (< k (or (caddr extents) 1)))
    (equal (nfix (tp-get name (s03-decoded-site-index-environment extents i j k ell pos)))
           (nfix (tp-get name (s03-numbered-site-index-environment i j k ell pos)))))
  :hints (("Goal"
           :in-theory (enable tp-get assoc-equal s03-decoded-site-index-environment
                              s03-numbered-site-index-environment m5d-loop-bindings pairlis$ nfix)
           :do-not-induct t))))

(defthm stories260k-fit03-the-numbered-site-has-the-same-address-coordinates-as-the-decoded-reference-site
  (let* ((extents (car (m5d-source-block pc ell pos)))
         (left (s03-decoded-site-index-environment extents i j k ell pos))
         (right (s03-numbered-site-index-environment i j k ell pos)))
    (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
      (s03-normalized-reference-index-environments-agree-p left right)))
  :hints (("Goal"
           :use ((:instance s03-the-explicit-site-and-the-decoded-site-have-the-same-reference-index
                            (extents (car (m5d-source-block pc ell pos)))
                            (name (s03-normalized-reference-index-environments-agree-p-witness
                                    (s03-decoded-site-index-environment (car (m5d-source-block pc ell pos)) i j k ell pos)
                                    (s03-numbered-site-index-environment i j k ell pos)))))
           :in-theory (union-theories '(m5d-live-coordinate-p m5d-pc-dim s03-normalized-reference-index-environments-agree-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthmd s03-equal-reference-coordinates-evaluate-the-same-index-expression
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (tp-index term left) (tp-index term right)))
  :hints (("Goal"
           :use ((:instance s03-normalized-reference-index-environments-agree-p-necc (name term))
                 (:instance s03-normalized-reference-index-environments-agree-p-necc (name (cadr term)))
                 (:instance s03-normalized-reference-index-environments-agree-p-necc (name (caddr term))))
           :in-theory (union-theories '(tp-index) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-equal-reference-coordinates-evaluate-the-same-index-list
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (tp-indices terms left) (tp-indices terms right)))
  :hints (("Goal" :induct (tp-indices terms left)
           :in-theory (union-theories '(tp-indices (:induction tp-indices)) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s03-equal-reference-coordinates-evaluate-the-same-index-expression
                                          (term (car terms))))))))

(defthmd s03-equal-reference-coordinates-resolve-the-same-reference-address
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (tp-address address left) (tp-address address right)))
  :hints (("Goal"
           :use ((:instance s03-equal-reference-coordinates-evaluate-the-same-index-list (terms (cdr address)))
                 (:instance s03-equal-reference-coordinates-evaluate-the-same-index-list (terms (cddr address))))
           :in-theory (union-theories '(tp-address car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-equal-reference-coordinates-have-the-same-defined-operand-requirements
  (implies (s03-normalized-reference-index-environments-agree-p left right)
    (equal (s14-ready-scratch-args operands left marks)
           (s14-ready-scratch-args operands right marks)))
  :hints (("Goal" :induct (len operands)
           :in-theory (union-theories '(s14-ready-scratch-args len (:induction len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use ((:instance s03-equal-reference-coordinates-resolve-the-same-reference-address
                                          (address (car operands)))))))
