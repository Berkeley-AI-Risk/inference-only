(in-package "SV")
(include-book "native-arithmetic-issue-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-fast-selected-D-expression (pc)
  (s14-fitted-selected-source-expression pc 0))

; The odd rotary saturations and following cache copies share a fitted LUT
; with the even saturation. Its retained B operand settles the physical mux.
(defund s14-fast-writeback-data-guard (pc)
  (s14-arithmetic-and
    (list (s14-fast-live-data-guard pc)
          (if (member-equal pc '(29 37 38 39))
              (s14-arithmetic-known-word (s14-arithmetic-source-word "b"))
            1))))

(defund s14-fast-live-D-miter (pc)
  (s14-arithmetic-select (s14-fast-writeback-data-guard pc)
    (s14-public-bit-difference (s14-fast-formal-word "formal/simple-D")
                               (s14-fast-selected-D-expression pc)) 0))

(defun s14-fast-certified-site-range (n)
  (if (zp n) nil
    (let ((pc (1- n)) (rest (s14-fast-certified-site-range (1- n))))
      (if (member-eq (car (nth pc *s14-pc-insns*)) '(:mul :mac :msub :isqrt :div))
          rest
        (cons pc rest)))))

(defconst *s14-fast-certified-sites* (reverse (s14-fast-certified-site-range 104)))
(assert-event (equal (len *s14-fast-certified-sites*) 50))

(defun s14-fast-live-D-proofs (sites)
  (declare (xargs :mode :program))
  (if (endp sites) nil
    (let ((pc (car sites)))
      (prog2$ (cw "Checking fitted fast operand contact and D word at PC ~x0~%" pc)
        (acons pc (s14-public-proof-for-difference (s14-fast-live-D-miter pc) nil)
               (s14-fast-live-D-proofs (cdr sites)))))))

(make-event (value `(defconst *s14-fast-live-D-proofs*
                       ',(s14-fast-live-D-proofs *s14-fast-certified-sites*))))

(defun s14-fast-verified-D-proofs (proofs)
  (if (endp proofs) t
    (and (s14-snapshot-verified-proof (s14-fast-live-D-miter (caar proofs)) nil (cdar proofs))
         (s14-fast-verified-D-proofs (cdr proofs)))))

(local (defthmd s14-fast-all-D-proofs-pass
  (and (equal (strip-cars *s14-fast-live-D-proofs*) *s14-fast-certified-sites*)
       (s14-fast-verified-D-proofs *s14-fast-live-D-proofs*))
  :hints (("Goal" :in-theory (union-theories
              '((:e equal) (:e strip-cars) (:e s14-fast-verified-D-proofs))
              (theory 'minimal-theory))))))

(local (defthmd s14-fast-read-verified-D-proof
  (implies (and (member-equal pc (strip-cars proofs)) (s14-fast-verified-D-proofs proofs))
    (s14-snapshot-verified-proof (s14-fast-live-D-miter pc) nil (cdr (assoc-equal pc proofs))))
  :hints (("Goal" :induct (len proofs) :in-theory (union-theories
              '((:induction len) s14-fast-verified-D-proofs member-equal
                strip-cars assoc-equal endp car-cons cdr-cons)
              (theory 'minimal-theory))))))

(local (defthmd s14-fast-D-boolmask-empty
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
                  :in-theory (enable svex-env-check-boolmasks)))))

(defthmd s14-fitted-fast-D-receives-the-selected-add-sub-and-lookup-expressions
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (equal (svex-eval (s14-fast-writeback-data-guard pc) env) 1))
    (equal (svex-eval (s14-fast-formal-word "formal/simple-D") env)
           (svex-eval (s14-fast-selected-D-expression pc) env)))
  :hints (("Goal"
    :use (s14-fast-all-D-proofs-pass
          (:instance s14-fast-read-verified-D-proof (proofs *s14-fast-live-D-proofs*))
          (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
            (term (s14-fast-live-D-miter pc)) (bools nil)
            (proof (cdr (assoc-equal pc *s14-fast-live-D-proofs*)))))
    :in-theory (union-theories '(s14-fast-live-D-miter s14-fast-D-boolmask-empty
                s14-arithmetic-eval-case-select s14-public-bit-difference-means-unequal
                (:e bitp) (:e svar-boolmasks-p) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
