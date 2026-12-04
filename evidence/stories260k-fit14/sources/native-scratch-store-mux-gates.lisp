; On operating cycles, specialize reset and immutable board parameters
; and compare the complete named output bus with the prior selected register.
(in-package "SV")

(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(defun s14-scratch-output-operation (pc)
 (let ((op (car (nth pc *s14-pc-insns*))))
   (cond ((member-eq op '(:mul :mac :msub)) :product) ((eq op :div) :division) ((eq op :isqrt) :root) (t :fast))))

(defun s14-scratch-output-class-bits (kind n)
 (if (zp n) 0
  (logior (if (eq kind (s14-scratch-output-operation (1- n))) (ash 1 (1- n)) 0)
          (s14-scratch-output-class-bits kind (1- n)))))

(defun s14-scratch-normal-result-term (n)
 (if (zp n) 0
  (let ((off (1- n)))
    (svex-call 'concat (list off (s14-scratch-normal-result-term off)
     (s14-public-limit-term 1 (m5d-kv-pre-pin (m5d-kv-contact-bit "result" off))))))))

(defund s14-scratch-selected-register-field (kind)
 (case kind (:product '(unused ("core" . "mac_value") 64)) (:division '(unused ("core" . "quotient") 64))
  (:root '(unused ("core" . "root_value") 23)) (otherwise '(unused ("core" . "simple_value") 64))))

(defund s14-scratch-selected-pc-field () '(unused ("core" . "pc") 8))

(defun s14-scratch-selected-guard (kind)
 (s14-public-limit-term 1 (svex-call 'rsh (list (s14-public-previous-term (s14-scratch-selected-pc-field))
                                             (s14-scratch-output-class-bits kind 104)))))

(defun s14-scratch-selected-source-masks (kind)
 (let ((f (s14-scratch-selected-register-field kind)))
   (list (cons (s14-public-register-key (cadr (s14-scratch-selected-pc-field))) 255)
         (cons (s14-public-register-key (cadr f)) (logmask (caddr f))))))

(defun s14-scratch-selected-range (off width x)
 (s14-public-limit-term width (svex-call 'rsh (list off x))))

(defun s14-scratch-normal-check-pair (kind off width)
 (let* ((guard (s14-scratch-selected-guard kind)) (actual (s14-scratch-normal-result-term (+ (nfix off) (nfix width))))
     (source (s14-public-previous-term (s14-scratch-selected-register-field kind))))
  (list (svex-rewrite-top (svex-call '?* (list guard (s14-scratch-selected-range off width actual) 0)))
        (svex-rewrite-top (svex-call '?* (list guard (s14-scratch-selected-range off width source) 0))))))

(defun s14-scratch-selected-check-certificate (kind off width nm)
 (declare (xargs :mode :program))
 (let* ((pair (s14-scratch-normal-check-pair kind off width))
   (a (car pair)) (b (cadr pair)) (masks (s14-scratch-selected-source-masks kind))
   (cert (s14-public-proof-for-difference (s14-public-bit-difference a b) masks)))
  `(defthmd ,nm
   (implies (svex-env-boolmasks-ok env (s14-scratch-selected-source-masks ,kind))
    (equal (svex-eval (car (s14-scratch-normal-check-pair ,kind ,off ,width)) env)
           (svex-eval (cadr (s14-scratch-normal-check-pair ,kind ,off ,width)) env)))
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
       (lhs (car (s14-scratch-normal-check-pair ,kind ,off ,width)))
       (rhs (cadr (s14-scratch-normal-check-pair ,kind ,off ,width)))
       (proof ',cert) (masks (s14-scratch-selected-source-masks ,kind))))
       :in-theory (union-theories '((:e s14-scratch-normal-check-pair) (:e s14-scratch-selected-source-masks)
      (:e car) (:e cdr) (:e s14-public-bit-difference) (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
          (theory 'minimal-theory)) :do-not-induct t)))))

(make-event (value (s14-scratch-selected-check-certificate :fast 0 64 's14-native-fast-selected-result-gate-law)))

(make-event (value (s14-scratch-selected-check-certificate :product 0 64 's14-native-product-selected-result-gate-law)))

(make-event (value (s14-scratch-selected-check-certificate :division 0 64 's14-native-division-selected-result-gate-law)))

(make-event (value (s14-scratch-selected-check-certificate :root 0 64 's14-native-root-selected-result-gate-law)))
