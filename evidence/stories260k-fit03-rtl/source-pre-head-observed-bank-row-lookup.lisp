(in-package "SV")
(include-book "source-observer" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-lookup-of-a-defined-observed-lane-does-not-select-another-bank
  (implies (not (equal bank :unobserved-enable))
    (equal (assoc-equal bank (append (s260-observed-lane gate source key value) rest))
           (if (and (equal source bank) (equal gate 1))
               (list bank key value)
             (assoc-equal bank rest))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append assoc-equal
                                        endp atom car-cons cdr-cons (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-find-observed-local-bank (bank banks)
  (if (or (endp banks) (equal bank (caar banks))) banks
    (s03-find-observed-local-bank bank (cdr banks)))))

; Once a clock enables the requested scalar's physical CE group, an
; earlier malformed or differently named lane cannot satisfy its lookup.
(defthmd s03-a-selected-scalar-read-lane-is-the-actual-observed-bank-row
  (b* ((row (assoc-equal bank banks))
       ((list & & & stored bits) row)
       ((list & operand width) (assoc-equal bank *s14-operand-ports*))
       (paths (s260-scalar-fetch-ports bits (concatenate 'string operand "_bit")))
       (gate (s260-common-enable (s260-port-values paths pre))))
    (implies (and stored (not (member-equal bank '(:kc :vc :unobserved-enable))) (equal gate 1))
      (equal (assoc-equal bank (append (s260-local-bank-rows banks nil pre post) rest))
             (list bank (list bank) (s260-pin-word (s260-core-pin operand post) width t)))))
  :hints (("Goal"
           :induct (s03-find-observed-local-bank bank banks)
           :expand ((assoc-equal bank banks) (s260-local-bank-rows banks nil pre post))
           :in-theory (union-theories '((:induction s03-find-observed-local-bank)
                                        endp atom member-equal acl2::associativity-of-append
                                        s03-lookup-of-a-defined-observed-lane-does-not-select-another-bank
                                        car-cons cdr-cons acl2::default-car acl2::default-cdr
                                        (:e equal) (:e endp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))

(defthmd s03-a-selected-array-read-lane-is-the-actual-observed-bank-row
  (b* ((row (assoc-equal bank banks))
       ((list & read & stored &) row)
       ((list & operand width) (assoc-equal bank *s14-operand-ports*))
       (address (cadr (assoc-eq bank *s14-bank-address-ports*))))
    (implies (and row (not stored) (not (member-equal bank '(:kc :vc :unobserved-enable)))
                  (equal (s260-core-pin read pre) 1))
      (equal (assoc-equal bank (append (s260-local-bank-rows banks nil pre post) rest))
             (list bank (s260-address-from-pins bank (s260-core-pin address pre))
                   (s260-pin-word (s260-core-pin operand post) width t)))))
  :hints (("Goal"
           :induct (s03-find-observed-local-bank bank banks)
           :expand ((assoc-equal bank banks) (s260-local-bank-rows banks nil pre post))
           :in-theory (union-theories '((:induction s03-find-observed-local-bank)
                                        endp atom member-equal acl2::associativity-of-append
                                        s03-lookup-of-a-defined-observed-lane-does-not-select-another-bank
                                        car-cons cdr-cons acl2::default-car acl2::default-cdr
                                        (:e equal) (:e endp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))
