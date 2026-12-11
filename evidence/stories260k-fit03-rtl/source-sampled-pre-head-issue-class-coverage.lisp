(in-package "SV")
(include-book "source-sampled-pre-head-simple-operand-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-pre-head-issue-operation-covered-p (pc op)
  (cond ((equal pc 0) (equal op :copy))
        ((equal pc 1) (equal op :embed))
        ((member-equal pc '(48 76)) (equal op :lut))
        ((s03-pre-head-projection-site-p pc) (equal op :mac))
        (t (or (posp (s03-simple-issue-argument-count op))
               (member-equal op '(:mul :mac :msub :isqrt :div))))))

(local (defun s03-all-numbered-pre-head-operations-are-covered-p (count)
  (if (zp count) t
    (let* ((pc (1- count)) (op (car (nth pc *s14-pc-insns*))))
      (and (s03-pre-head-issue-operation-covered-p pc op)
           (s03-all-numbered-pre-head-operations-are-covered-p pc))))))

(local (defthmd s03-the-fitted-pre-head-operation-table-passes-the-complete-issue-class-check
  (s03-all-numbered-pre-head-operations-are-covered-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-numbered-pre-head-operations-are-covered-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-template-prefix-covers-every-numbered-operation
  (implies (and (natp pc) (< pc (nfix count)) (s03-all-numbered-pre-head-operations-are-covered-p count))
    (s03-pre-head-issue-operation-covered-p pc (car (nth pc *s14-pc-insns*))))
  :hints (("Goal" :induct (s03-all-numbered-pre-head-operations-are-covered-p count)
           :in-theory (e/d (s03-all-numbered-pre-head-operations-are-covered-p)
                           (s03-pre-head-issue-operation-covered-p))))))

(defthmd stories260k-fit03-every-reached-pre-head-sampled-transaction-has-a-checked-issue-class
  (b* ((rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc age i j k ell pos limit))
       (op (car (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98))
      (s03-pre-head-issue-operation-covered-p pc op)))
  :hints (("Goal"
           :use (s03-the-fitted-pre-head-operation-table-passes-the-complete-issue-class-check
                 (:instance s03-the-checked-template-prefix-covers-every-numbered-operation (count 98))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                        acl2::s03-sampled-decoded-transaction acl2::tp-transaction
                                        car-cons (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (fgl::def-fgl-thm s03-the-opening-pair-has-no-second-or-third-inner-loop
  (implies (and (unsigned-byte-p 1 pc) (unsigned-byte-p 7 pos))
    (and (implies (equal pc 0) (equal (nth 3 (s14-progress-decode pc pos)) 1))
         (equal (nth 4 (s14-progress-decode pc pos)) 1)
         (equal (nth 5 (s14-progress-decode pc pos)) 1)))
  :rule-classes nil))

(defthm s03-the-opening-pair-has-only-its-tape-position-and-optional-embedding-lane
  (let ((cursor (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain cursor))
      (and (implies (equal pc 0) (equal i 0))
           (equal j 0) (equal k 0) (equal ell 0) (natp pos))))
  :rule-classes nil
  :hints (("Goal"
           :use (s03-the-opening-pair-has-no-second-or-third-inner-loop)
           :expand ((s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
           :in-theory (e/d (nth unsigned-byte-p integer-range-p natp) (s14-progress-decode))
           :do-not-induct t)))
