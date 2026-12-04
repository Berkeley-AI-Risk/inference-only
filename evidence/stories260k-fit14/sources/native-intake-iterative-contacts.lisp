(in-package "SV")

(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))

(defun s14-intake-iterative-port (numeratorp)
  (s14-fast-formal-word (if numeratorp "formal/native-arg0" "formal/native-arg1")))

(defconst *s14-intake-iterative-sites-using-retained-b* '(27 35))

(defund s14-intake-iterative-live-data-guard (pc)
  (s14-arithmetic-and
   (list (s14-fast-live-data-guard pc)
         (if (member-equal pc *s14-intake-iterative-sites-using-retained-b*)
             (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))
           1))))

(defund s14-intake-iterative-miter (pc numeratorp)
  (s14-arithmetic-select
   (s14-intake-iterative-live-data-guard pc)
   (s14-public-bit-difference
    (s14-intake-iterative-port numeratorp)
    (s14-fitted-selected-source-expression pc (if numeratorp 9 10)))
   0))

(defun s14-intake-iterative-port-proof (pc numeratorp)
  (declare (xargs :mode :program))
  (prog2$ (cw "Checking fitted iterative input at PC ~x0, numerator ~x1~%" pc numeratorp)
    (let* ((miter (s14-intake-iterative-miter pc numeratorp))
           (proof (s14-public-proof-for-difference miter nil)))
      (list pc numeratorp proof))))

(defun s14-intake-iterative-port-proofs (sites dividerp)
  (declare (xargs :mode :program))
  (if (endp sites) nil
    (let ((pc (car sites)))
      (cons (s14-intake-iterative-port-proof pc t)
            (if dividerp
                (cons (s14-intake-iterative-port-proof pc nil)
                      (s14-intake-iterative-port-proofs (cdr sites) dividerp))
              (s14-intake-iterative-port-proofs (cdr sites) dividerp))))))

(make-event
 (value `(defconst *s14-intake-iterative-port-proofs*
           ',(append (s14-intake-iterative-port-proofs *s14-root-sites* nil)
                     (s14-intake-iterative-port-proofs *s14-div-sites* t)))))

(defun s14-intake-iterative-proof-keys (proofs)
  (if (endp proofs) nil
    (cons (list (caar proofs) (cadar proofs))
          (s14-intake-iterative-proof-keys (cdr proofs)))))

(defun s14-intake-iterative-verified-proofs-p (proofs)
  (if (endp proofs) t
    (and (s14-snapshot-verified-proof
          (s14-intake-iterative-miter (caar proofs) (cadar proofs)) nil (caddar proofs))
         (s14-intake-iterative-verified-proofs-p (cdr proofs)))))

(local (defthmd s14-intake-iterative-port-proofs-pass
  (s14-intake-iterative-verified-proofs-p *s14-intake-iterative-port-proofs*)
  :hints (("Goal" :in-theory (union-theories '((:e s14-intake-iterative-verified-proofs-p))
                                             (theory 'minimal-theory))))))

(local (defthmd s14-intake-iterative-port-proof-present
  (implies (or (and (equal numeratorp t)
                    (member-equal pc (append *s14-root-sites* *s14-div-sites*)))
               (and (equal numeratorp nil) (member-equal pc *s14-div-sites*)))
           (member-equal (list pc numeratorp)
                         (s14-intake-iterative-proof-keys *s14-intake-iterative-port-proofs*)))
  :hints (("Goal" :in-theory
           (union-theories '(member-equal (:e s14-intake-iterative-proof-keys)
                             (:e binary-append) (:e equal) (:e endp) car-cons cdr-cons)
                           (theory 'minimal-theory))
           :do-not-induct t))))

(defun s14-intake-iterative-port-proof-for (pc numeratorp proofs)
  (if (endp proofs) nil
    (if (and (equal pc (caar proofs)) (equal numeratorp (cadar proofs)))
        (caddar proofs)
      (s14-intake-iterative-port-proof-for pc numeratorp (cdr proofs)))))

(local (defthmd s14-intake-iterative-proof-checks-the-requested-port
  (implies (and (s14-intake-iterative-verified-proofs-p proofs)
                (member-equal (list pc numeratorp) (s14-intake-iterative-proof-keys proofs)))
           (s14-snapshot-verified-proof
            (s14-intake-iterative-miter pc numeratorp) nil
            (s14-intake-iterative-port-proof-for pc numeratorp proofs)))
  :hints (("Goal" :induct (s14-intake-iterative-port-proof-for pc numeratorp proofs)
           :in-theory (union-theories '(s14-intake-iterative-port-proof-for
                                       s14-intake-iterative-verified-proofs-p
                                       s14-intake-iterative-proof-keys
                                       member-equal endp (:e endp) car-cons cdr-cons)
                                     (theory 'minimal-theory))))))

(local (defthmd s14-intake-iterative-no-masks
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (enable svex-env-check-boolmasks)))))

(defthmd s14-intake-fitted-iterative-request-selects-its-age-two-source
  (implies (and (or (and (equal numeratorp t)
                         (member-equal pc (append *s14-root-sites* *s14-div-sites*)))
                    (and (equal numeratorp nil) (member-equal pc *s14-div-sites*)))
                (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1))
           (equal (svex-eval (s14-intake-iterative-port numeratorp) env)
                  (svex-eval (s14-fitted-selected-source-expression pc (if numeratorp 9 10)) env)))
  :hints (("Goal"
           :use (s14-intake-iterative-port-proofs-pass
                 s14-intake-iterative-port-proof-present
                 (:instance s14-intake-iterative-proof-checks-the-requested-port
                            (proofs *s14-intake-iterative-port-proofs*))
                 (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                            (term (s14-intake-iterative-miter pc numeratorp)) (bools nil)
                            (proof (s14-intake-iterative-port-proof-for
                                    pc numeratorp *s14-intake-iterative-port-proofs*)))
                 (:instance s14-arithmetic-eval-case-select
                            (guard (s14-intake-iterative-live-data-guard pc)) (unset 0)
                            (set (s14-public-bit-difference
                                  (s14-intake-iterative-port numeratorp)
                                  (s14-fitted-selected-source-expression pc (if numeratorp 9 10))))))
           :in-theory (union-theories '(s14-intake-iterative-miter
                                       s14-public-bit-difference-means-unequal
                                       s14-intake-iterative-no-masks (:e svar-boolmasks-p)
                                       (:e bitp) svex-eval-of-quoted (:e equal))
                                     (theory 'minimal-theory))
           :do-not-induct t)))
