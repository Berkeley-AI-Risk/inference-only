(in-package "SV")
(include-book "native-arithmetic-issue-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-product-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defconst *s14-native-product-accumulator* '(nil ("core" . "accumulator") 64))
(defconst *s14-native-product-registered* '(nil ("core" . "product") 64))
(defconst *s14-native-product-mac* '(nil ("core" . "mac_value") 64))
(defconst *s14-native-product-lower-inputs*
  '((nil ("core" "mult_89052_0_s" . "ina_reg_sync") 27)
    (nil ("core" "mult_89052_0_s" . "inb_reg_sync") 36)))
(defconst *s14-native-product-upper-inputs*
  '((nil ("core" "mult_89053_0_s" . "ina_reg_sync") 27)
    (nil ("core" "mult_89053_0_s" . "inb_reg_sync") 36)))
(defconst *s14-native-product-trained-inputs*
  '((nil ("core" "w10" "u_direct_signed" "w10_product_0_s" . "ina_reg_sync") 27)
    (nil ("core" "w10" "u_direct_signed" "w10_product_0_s" . "inb_reg_sync") 18)))

(defun s14-native-product-physical-fields-exist (fields)
  (if (endp fields) t
    (and (svex-lookup (s14-public-register-key (cadar fields)) (car (s14-machine-tables)))
         (s14-native-product-physical-fields-exist (cdr fields)))))

(assert-event
 (s14-native-product-physical-fields-exist
  (append (list *s14-native-product-accumulator* *s14-native-product-registered*
                *s14-native-product-mac*)
          *s14-native-product-lower-inputs* *s14-native-product-upper-inputs*
          *s14-native-product-trained-inputs*)))

(defun s14-native-product-dsp-output (trained fields)
  (let ((binding (list (cons "captured-a" (s14-public-previous-term (car fields)))
                       (cons "captured-b" (s14-public-previous-term (cadr fields))))))
    (svex-rewrite-top (svex-subst (if trained *s14-fitted-w10-dout*
                                   *s14-fitted-general-dout*) binding))))

(defun s14-native-product-dsp-inputs (kind)
  (if (eq kind :weight) *s14-native-product-trained-inputs*
    (append *s14-native-product-lower-inputs* *s14-native-product-upper-inputs*)))

(defconst *s14-product-sites-using-retained-b* '(24 25 30 31 32 33))

(defun s14-native-product-phase-guard (pc age)
  (s14-arithmetic-and
   (cons (s14-arithmetic-live-at pc age)
     (case age
       (2 (append (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))
                  (if (member-equal pc *s14-product-sites-using-retained-b*)
                      (list (s14-arithmetic-known-word (s14-arithmetic-source-word "b")))
                    nil)))
       (3 (s14-arithmetic-prior-known-terms
           (cons *s14-native-product-accumulator*
                 (s14-native-product-dsp-inputs (s14-routed-product-kind pc)))))
       (4 (s14-arithmetic-prior-known-terms
           (list *s14-native-product-accumulator* *s14-native-product-registered*)))
       (otherwise (s14-arithmetic-prior-known-terms (list *s14-native-product-mac*)))))))

(defun s14-native-product-issue-dsp-terms (pc fields group)
  (if (endp fields) nil
    (acons (car fields)
           (s14-public-limit-term (caddar fields) (s14-fitted-selected-source-expression pc group))
           (s14-native-product-issue-dsp-terms pc (cdr fields) (1+ group)))))

(defun s14-native-product-result-term (kind)
  (if (eq kind :weight)
      (svex-call 'signx (list 26 (s14-native-product-dsp-output t *s14-native-product-trained-inputs*)))
    (let ((low (s14-native-product-dsp-output nil *s14-native-product-lower-inputs*))
          (high (s14-native-product-dsp-output nil *s14-native-product-upper-inputs*)))
      (svex-call '+ (list (svex-call 'signx (list 63 low))
                          (svex-call 'concat (list 26 0 high)))))))

(defund s14-native-product-phase-terms (pc age)
  (let ((kind (s14-routed-product-kind pc))
        (acc (s14-public-previous-term *s14-native-product-accumulator*))
        (product (s14-public-previous-term *s14-native-product-registered*)))
    (case age
      (2 (acons *s14-native-product-accumulator*
                (if (eq kind :mul) 0 (s14-fitted-selected-source-expression pc 1))
                (s14-native-product-issue-dsp-terms pc (s14-native-product-dsp-inputs kind)
                                                    (if (eq kind :weight) 7 3))))
      (3 (list (cons *s14-native-product-accumulator* acc)
               (cons *s14-native-product-registered*
                     (s14-public-limit-term 64 (s14-native-product-result-term kind)))))
      (4 (list (cons *s14-native-product-mac*
                     (s14-public-limit-term 64
                       (svex-call (if (eq kind :msub) 'b- '+) (list acc product))))))
      (otherwise (list (cons *s14-native-product-mac*
                             (s14-public-previous-term *s14-native-product-mac*)))))))

(defund s14-native-product-phase-miter (pc age)
  (s14-arithmetic-select (s14-native-product-phase-guard pc age)
    (s14-arithmetic-register-difference (s14-native-product-phase-terms pc age)) 0))

(defun s14-native-product-clock-sites (n)
  (if (zp n) nil
    (let ((pc (1- n)) (remaining (s14-native-product-clock-sites (1- n))))
      (if (s14-routed-product-kind pc) (cons pc remaining) remaining))))

(defconst *s14-native-product-clock-sites* (reverse (s14-native-product-clock-sites 104)))
(assert-event (equal (len *s14-native-product-clock-sites*) 34))

(defun s14-native-product-clock-pairs (pcs)
  (if (endp pcs) nil
    (append (pairlis$ (repeat 5 (car pcs)) '(2 3 4 5 6))
            (s14-native-product-clock-pairs (cdr pcs)))))

(defun s14-native-product-clock-proofs (pairs)
  (declare (xargs :mode :program))
  (if (endp pairs) nil
    (let* ((pc (caar pairs)) (age (cdar pairs))
           (miter (s14-native-product-phase-miter pc age)))
      (prog2$ (cw "Checking the fitted product clock at PC ~x0 age ~x1~%" pc age)
        (acons (car pairs) (s14-public-proof-for-difference miter nil)
               (s14-native-product-clock-proofs (cdr pairs)))))))

(make-event (value `(defconst *s14-native-product-clock-proofs*
                       ',(s14-native-product-clock-proofs
                             (s14-native-product-clock-pairs *s14-native-product-clock-sites*)))))

(defun s14-native-product-clock-proofs-valid (proofs)
  (if (endp proofs) t
    (let ((pc (caaar proofs)) (age (cdaar proofs)))
      (and (s14-snapshot-verified-proof (s14-native-product-phase-miter pc age) nil (cdar proofs))
           (s14-native-product-clock-proofs-valid (cdr proofs))))))

(local (defthmd s14-native-product-checked-clock-proofs
  (and (equal (strip-cars *s14-native-product-clock-proofs*)
              (s14-native-product-clock-pairs *s14-native-product-clock-sites*))
       (s14-native-product-clock-proofs-valid *s14-native-product-clock-proofs*))
  :hints (("Goal" :in-theory (union-theories
      '((:e equal) (:e strip-cars) (:e s14-native-product-clock-pairs)
        (:e s14-native-product-clock-proofs-valid))
      (theory 'minimal-theory))))))

(local (defthmd s14-native-product-proof-for-one-clock
  (implies (and (member-equal (cons pc age) (strip-cars proofs))
                (s14-native-product-clock-proofs-valid proofs))
    (s14-snapshot-verified-proof (s14-native-product-phase-miter pc age) nil
                                (cdr (assoc-equal (cons pc age) proofs))))
  :hints (("Goal" :induct (len proofs)
    :in-theory (union-theories
       '((:induction len) s14-native-product-clock-proofs-valid
         strip-cars member-equal assoc-equal endp car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local (defthmd s14-native-product-clock-mask-empty
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
                  :in-theory (enable svex-env-check-boolmasks)))))

(defthmd s14-native-product-fitted-clock-miter-is-zero
  (implies (member-equal (cons pc age) (s14-native-product-clock-pairs *s14-native-product-clock-sites*))
    (equal (svex-eval (s14-native-product-phase-miter pc age) env) 0))
  :hints (("Goal"
    :use (s14-native-product-checked-clock-proofs
          (:instance s14-native-product-proof-for-one-clock
                     (proofs *s14-native-product-clock-proofs*))
          (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                     (term (s14-native-product-phase-miter pc age)) (bools nil)
                     (proof (cdr (assoc-equal (cons pc age) *s14-native-product-clock-proofs*)))))
    :in-theory (union-theories '(s14-native-product-clock-mask-empty (:e svar-boolmasks-p))
                  (theory 'minimal-theory)) :do-not-induct t)))
