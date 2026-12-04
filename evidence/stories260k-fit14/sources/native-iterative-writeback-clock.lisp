(in-package "SV")
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-slow-direct" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "engine-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "observer-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-iterative-writeback-fields (rootp)
  (if rootp *s14-direct-root-physical-fields* *s14-direct-div-physical-fields*))

(defun s14-iterative-writeback-result-field (rootp)
  (nth (if rootp 6 9) (s14-iterative-writeback-fields rootp)))

(defund s14-iterative-request-numerator ()
  (s14-fast-formal-word "formal/native-arg0"))

(defund s14-iterative-request-denominator ()
  (s14-fast-formal-word "formal/native-arg1"))

(defun s14-iterative-lookup-result-known (rootp)
  (s14-arithmetic-known-word
    (s14-public-previous-term (s14-iterative-writeback-result-field rootp))))

(defun s14-iterative-field-is (rootp index value)
  (s14-arithmetic-case-equal
    (s14-public-previous-term (nth index (s14-iterative-writeback-fields rootp))) value))

(defun s14-iterative-request-is-within-width (rootp)
  (let ((x (s14-iterative-request-numerator))
        (d (s14-iterative-request-denominator)))
    (if rootp (s14-arithmetic-case-equal (svex-call '< (list x (ash 1 45))) -1)
      (s14-arithmetic-and
        (list (s14-arithmetic-known-word x)
              (s14-arithmetic-case-equal (svex-call '< (list 0 d)) -1))))))

(defun s14-iterative-expected-launch-state (rootp)
  (if rootp (list 1 0 (s14-public-limit-term 46 (s14-iterative-request-numerator)) 0 0 0 0)
    (let* ((x (s14-iterative-request-numerator))
           (d (s14-iterative-request-denominator))
           (neg (s14-arithmetic-case-equal (svex-call '< (list (svex-call 'signx (list 64 x)) 0)) -1))
           (magnitude (s14-arithmetic-select neg (svex-call 'b- (list 0 x)) x)))
      (list 1 0 neg 0 d (s14-public-limit-term 64 magnitude) 0 0 0 0 0))))

(defun s14-iterative-live-pc-guard (pc)
  (s14-arithmetic-and
    (list (s14-arithmetic-case-equal (s14-arithmetic-source-word "busy") 1)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "fault") 0)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "rst") 1)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "permit") 1)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "pc") pc))))

(defund s14-iterative-writeback-guard (pc rootp phase)
  (let ((age (s14-arithmetic-source-word "age"))
        (valid-index (if rootp 5 8)))
    (s14-arithmetic-and
     (cons (s14-iterative-live-pc-guard pc)
       (case phase
         (:launch (list (s14-arithmetic-case-equal age 2)
                        (s14-iterative-field-is rootp 0 0)
                        (s14-iterative-field-is rootp valid-index 0)
                        (s14-iterative-request-is-within-width rootp)))
         (:tick (list* (s14-arithmetic-case-equal (svex-call '< (list 2 age)) -1)
                       (s14-arithmetic-case-equal (svex-call '< (list age (if rootp 26 67))) -1)
                       (s14-iterative-field-is rootp 0 1)
                       (s14-iterative-field-is rootp valid-index 0)
                       (s14-arithmetic-prior-known-terms (s14-iterative-writeback-fields rootp))))
         (:hold (list (s14-arithmetic-case-equal (svex-call '< (list (if rootp 25 66) age)) -1)
                      (s14-arithmetic-case-equal (svex-call '< (list age 127)) -1)
                      (s14-iterative-field-is rootp 0 0)
                      (s14-iterative-field-is rootp valid-index 1)
                      (s14-iterative-lookup-result-known rootp))))))))

(defund s14-iterative-writeback-terms (rootp phase)
  (let* ((fields (s14-iterative-writeback-fields rootp))
         (value (s14-iterative-writeback-result-field rootp))
         (valid (nth (if rootp 5 8) fields)))
    (case phase
      (:launch (pairlis$ fields (s14-iterative-expected-launch-state rootp)))
      (:tick (pairlis$ fields (s14-slow-direct-expected fields
                                (cdr (if rootp *s14-root-exprs* *s14-div-exprs*)))))
      (:hold (list (cons (car fields) 0)
                   (cons valid 1)
                   (cons value (s14-public-previous-term value)))))))

(defund s14-iterative-writeback-miter (pc rootp phase)
  (s14-arithmetic-select (s14-iterative-writeback-guard pc rootp phase)
    (s14-arithmetic-register-difference (s14-iterative-writeback-terms rootp phase)) 0))

(assert-event (and (equal (len *s14-root-sites*) 3) (equal (len *s14-div-sites*) 17)
                   (equal (len (s14-fast-formal-names "formal/native-arg0")) 64)
                   (equal (len (s14-fast-formal-names "formal/native-arg1")) 64)))

(defun s14-iterative-writeback-pairs (pcs)
  (if (endp pcs) nil
    (append (list (cons (car pcs) :launch) (cons (car pcs) :tick) (cons (car pcs) :hold))
            (s14-iterative-writeback-pairs (cdr pcs)))))

(defun s14-iterative-root-site-p (pc)
  (if (member-equal pc *s14-root-sites*) t nil))

(defun s14-iterative-miter-for-pair (pair)
  (s14-iterative-writeback-miter (car pair) (s14-iterative-root-site-p (car pair)) (cdr pair)))

(defun s14-collect-iterative-clock-proofs (pairs)
  (declare (xargs :mode :program))
  (if (endp pairs) nil
    (let ((pair (car pairs)))
      (prog2$ (cw "Checking fit14 iterative PC ~x0 phase ~x1~%" (car pair) (cdr pair))
        (acons pair (s14-public-proof-for-difference (s14-iterative-miter-for-pair pair) nil)
               (s14-collect-iterative-clock-proofs (cdr pairs)))))))

(defconst *s14-iterative-writeback-pairs*
  (s14-iterative-writeback-pairs (append *s14-root-sites* *s14-div-sites*)))

(make-event (value `(defconst *s14-iterative-clock-proofs*
             ',(s14-collect-iterative-clock-proofs *s14-iterative-writeback-pairs*))))

(defun s14-iterative-clock-proofs-valid (proofs)
  (if (endp proofs) t
    (and (s14-snapshot-verified-proof (s14-iterative-miter-for-pair (caar proofs)) nil (cdar proofs))
         (s14-iterative-clock-proofs-valid (cdr proofs)))))

(local (defthmd s14-iterative-clock-proofs-pass
  (and (equal (strip-cars *s14-iterative-clock-proofs*) *s14-iterative-writeback-pairs*)
       (s14-iterative-clock-proofs-valid *s14-iterative-clock-proofs*))
  :hints (("Goal" :in-theory (union-theories
       '((:e equal) (:e strip-cars) (:e s14-iterative-clock-proofs-valid)) (theory 'minimal-theory))))))

(local (defthmd s14-iterative-clock-proofs-include-each-checked-pair
  (implies (and (member-equal pair (strip-cars proofs)) (s14-iterative-clock-proofs-valid proofs))
    (s14-snapshot-verified-proof (s14-iterative-miter-for-pair pair) nil (cdr (assoc-equal pair proofs))))
  :hints (("Goal" :induct (len proofs)
    :in-theory (union-theories '((:induction len) s14-iterative-clock-proofs-valid
                                 strip-cars member-equal assoc-equal endp car-cons cdr-cons)
                              (theory 'minimal-theory))))))

(local (defthmd s14-iterative-clock-mask-empty
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
                  :in-theory (enable svex-env-check-boolmasks)))))

(defthmd s14-iterative-checked-clock-miter-is-zero
  (implies (member-equal pair *s14-iterative-writeback-pairs*)
    (equal (svex-eval (s14-iterative-miter-for-pair pair) env) 0))
  :hints (("Goal"
    :use (s14-iterative-clock-proofs-pass
          (:instance s14-iterative-clock-proofs-include-each-checked-pair (proofs *s14-iterative-clock-proofs*))
          (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                    (term (s14-iterative-miter-for-pair pair)) (bools nil)
                    (proof (cdr (assoc-equal pair *s14-iterative-clock-proofs*)))))
    :in-theory (union-theories '(s14-iterative-clock-mask-empty (:e svar-boolmasks-p)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-iterative-actual-launch-tick-and-hold-use-the-certified-edges
  (let* ((rootp (s14-iterative-root-site-p pc))
         (env (s14-public-native-base 1 rx prior))
         (terms (s14-iterative-writeback-terms rootp phase))
         (word (svex-env-lookup (s14-public-register-key (cadr field))
                               (s14-public-native-high prior 1 rx))))
    (implies (and (bitp rx) (natp (caddr field)) (assoc-equal field terms)
                  (member-equal (cons pc phase) *s14-iterative-writeback-pairs*)
                  (equal (svex-eval (s14-iterative-writeback-guard pc rootp phase) env) 1))
      (equal (4vec-concat (caddr field) word 0)
             (svex-eval (cdr (assoc-equal field terms)) env))))
  :hints (("Goal"
    :use ((:instance s14-iterative-checked-clock-miter-is-zero
                    (pair (cons pc phase)) (env (s14-public-native-base 1 rx prior)))
          (:instance s14-arithmetic-no-difference-names-every-physical-field
                     (fields (s14-iterative-writeback-terms (s14-iterative-root-site-p pc) phase))
                     (env (s14-public-native-base 1 rx prior)))
          s14-arithmetic-evaluated-risen-word-is-the-real-delayed-field)
    :in-theory (union-theories '(s14-iterative-miter-for-pair s14-iterative-writeback-miter
           s14-arithmetic-eval-case-select car-cons cdr-cons (:e bitp)) (theory 'minimal-theory))
    :do-not-induct t)))
