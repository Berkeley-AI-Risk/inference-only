(in-package "SV")
(include-book "source-pre-head-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-nonretiring-noniterative-controller-row-updates-only-age
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (code (car (s14-progress-decode pc pos))))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 3 age) (< age 7)
                  (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (not (member-equal code '(9 11))))
      (equal (cadr (s14-progress-row cursor 91))
             (list 1 0 pc (1+ age) i j k ell pos limit))))
  :rule-classes nil))

(defthmd s03-the-noniterative-controller-row-before-retirement-increments-only-the-cursor-age
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (code (car (s14-progress-decode pc pos))))
    (implies (and (s14-progress-domain cursor) (< pc 98) (< age 7)
                  (not (member-equal code '(9 11))))
      (equal (cadr (s14-progress-row cursor 91))
             (list 1 0 pc (1+ age) i j k ell pos limit))))
  :hints (("Goal"
           :use (s03-the-nonretiring-noniterative-controller-row-updates-only-age
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p nth len true-listp
                                        car-cons cdr-cons (:e expt) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
