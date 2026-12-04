(in-package "SV")
(include-book "native-arithmetic-sources" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fast-payload" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defun s14-fast-source-ready (role)
  (let* ((tag (s14-role-name role))
         (field (cadr (assoc-eq tag *s14-fast-source-map*))))
    (cond (field (s14-arithmetic-known-word (s14-arithmetic-source-word field)))
          ((eq tag :tape) (s14-arithmetic-known-word (s14-arithmetic-source-word "tape")))
          ((eq tag :kc) (s14-arithmetic-bank-ready "kc-selected" "kc0" "kc1"))
          ((eq tag :vc) (s14-arithmetic-bank-ready "vc-selected" "vc0" "vc1"))
          ((eq tag :exp) (s14-arithmetic-bank-ready "endpoint" "low" "endpoint"))
          ((eq tag :immediate)
           (if (member-equal "ii" (svex-vars (cadr role)))
               (s14-arithmetic-known-word (s14-arithmetic-source-word "i"))
             1))
          (t 0))))

(defun s14-fast-ready-terms (roles)
  (if (endp roles) nil
    (cons (s14-fast-source-ready (car roles)) (s14-fast-ready-terms (cdr roles)))))

(defund s14-arithmetic-live-at (pc age)
  (s14-arithmetic-and
   (list (s14-arithmetic-case-equal (s14-arithmetic-source-word "pc") pc)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "age") age)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "busy") 1)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "fault") 0)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "rst") 1)
          (s14-arithmetic-case-equal (s14-arithmetic-source-word "permit") 1))))

(defund s14-fast-live-data-guard (pc)
  (s14-arithmetic-and (cons (s14-arithmetic-live-at pc 2)
                           (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))))))

(defun s14-fast-binary-operand-subst (fields)
  (if (endp fields) nil
    (acons (caar fields) (s14-arithmetic-binary-word (cadar fields) (caar fields))
           (s14-fast-binary-operand-subst (cdr fields)))))

(defund s14-fast-fitted-operands ()
  (s14-fast-binary-operand-subst acl2::*s14-fast-native-source-fields*))

(defund s14-fitted-selected-source-expression (pc group)
  (let ((operands (s14-fast-fitted-operands)))
    (with-fast-alist operands
      (svex-rewrite-top (svex-subst (nth group (nth pc *s14-fast-native-all-rows*)) operands)))))
