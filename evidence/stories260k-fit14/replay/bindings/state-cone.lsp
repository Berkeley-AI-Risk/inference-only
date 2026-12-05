(in-package "SV")

(defun fit14-audit-state-path (name)
  (if (consp name)
      (cons (car name) (fit14-audit-state-path (cdr name)))
    (list name)))

(defun fit14-audit-print-keys (keys)
  (if (endp keys)
      nil
    (prog2$ (cw "FIT14-EXCLUDED ~x0~%" (fit14-audit-state-path (svar->name (car keys))))
            (fit14-audit-print-keys (cdr keys)))))

(make-event
 (b* ((machine (s14-machine-tables))
      (seq (car machine))
      (seeds (set::union (svex-alist-vars (cadr machine))
                         (svex-alist-vars (caddr machine))))
      ((mv seen &) (with-fast-alist seq
                     (s14-circuit-dependencies seeds nil seq nil)))
      (state-keys (remove-duplicates-equal (strip-cars seq)))
      (dependency-keys (remove-duplicates-equal (strip-cars seen)))
      (in-cone (intersection-equal state-keys dependency-keys))
      (excluded (set-difference-equal state-keys dependency-keys))
      (external (set-difference-equal dependency-keys state-keys))
      (- (cw "FIT14-CONE ~x0 ~x1 ~x2 ~x3 ~x4~%"
             (len state-keys) (len dependency-keys)
             (len in-cone) (len excluded) (len external)))
      (- (fit14-audit-print-keys excluded))
      (- (fast-alist-free seen)))
  (value '(value-triple :fit14-cone-audit-passed))))

(in-package "ACL2")
