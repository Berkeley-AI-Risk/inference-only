(in-package "SV")
(include-book "native-fast-issue-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defun s14-fast-enable-next-age-choice (pc age)
  (declare (xargs :measure (nfix (- 7 (nfix age)))))
  (if (and (natp age) (< age 7))
      (s14-arithmetic-select (s14-arithmetic-live-at pc age)
        (s14-public-bit-difference (s14-fast-formal-word "formal/simple-issue-enable")
                                   (if (equal age 2) (logmask 64) 0))
        (s14-fast-enable-next-age-choice pc (1+ age)))
    0))

(defun s14-fast-collect-enable-proofs (sites)
  (declare (xargs :mode :program))
  (if (endp sites) nil
    (acons (car sites)
           (s14-public-proof-for-difference (s14-fast-enable-next-age-choice (car sites) 2) nil)
           (s14-fast-collect-enable-proofs (cdr sites)))))

(make-event (value `(defconst *s14-fast-enable-proofs*
              ',(s14-fast-collect-enable-proofs *s14-fast-certified-sites*))))

(defun s14-fast-enable-proofs-valid (proofs)
  (if (endp proofs) t
    (and (s14-snapshot-verified-proof
          (s14-fast-enable-next-age-choice (caar proofs) 2) nil (cdar proofs))
         (s14-fast-enable-proofs-valid (cdr proofs)))))

(local (defthmd s14-fast-enable-proof-for-one-site
  (implies (and (member-equal pc (strip-cars proofs)) (s14-fast-enable-proofs-valid proofs))
    (s14-snapshot-verified-proof
      (s14-fast-enable-next-age-choice pc 2) nil (cdr (assoc-equal pc proofs))))
  :hints (("Goal" :induct (len proofs)
    :in-theory (union-theories '((:induction len) s14-fast-enable-proofs-valid
                 member-equal strip-cars assoc-equal endp car-cons cdr-cons)
                 (theory 'minimal-theory))))))

(local (defthmd s14-fast-all-enable-proofs-pass
  (and (equal (strip-cars *s14-fast-enable-proofs*) *s14-fast-certified-sites*)
       (s14-fast-enable-proofs-valid *s14-fast-enable-proofs*))
  :hints (("Goal" :in-theory (union-theories
       '((:e equal) (:e strip-cars) (:e s14-fast-enable-proofs-valid)) (theory 'minimal-theory))))))

(local (defthmd s14-fast-enable-boolmask-empty
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
                  :in-theory (enable svex-env-check-boolmasks)))))

(defthmd s14-fast-fitted-enable-miter-is-zero-on-every-state
  (implies (member-equal pc *s14-fast-certified-sites*)
    (equal (svex-eval (s14-fast-enable-next-age-choice pc 2) env) 0))
  :hints (("Goal"
    :use (s14-fast-all-enable-proofs-pass
          (:instance s14-fast-enable-proof-for-one-site (proofs *s14-fast-enable-proofs*))
          (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                     (term (s14-fast-enable-next-age-choice pc 2)) (bools nil)
                     (proof (cdr (assoc-equal pc *s14-fast-enable-proofs*)))))
    :in-theory (union-theories '(s14-fast-enable-boolmask-empty (:e svar-boolmasks-p))
                  (theory 'minimal-theory)) :do-not-induct t)))
