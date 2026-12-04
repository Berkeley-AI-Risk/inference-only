(in-package "SV")

(include-book "native-iterative-writeback-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-forms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-slow-issue-pin-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-slow-issue-name (base suffix)
  (concatenate 'string base suffix))

(defun s14-slow-issue-pins-listed-p (name postp width)
  (let ((pins (s14-fast-formal-names name)))
    (and (assoc-equal name acl2::*s14-physical-issue-pins*)
         (equal (len pins) width)
         (s14-slow-issue-pins-listed pins postp))))

(defun s14-slow-issue-field-list (base)
  (list (cons (s14-slow-issue-name base "/D") nil)
        (cons (s14-slow-issue-name base "/Q") t)
        (cons (s14-slow-issue-name base "/CE") nil)
        (cons (s14-slow-issue-name base "/CLEAR") nil)))

(defun s14-slow-issue-field-catalog-p (fields width)
  (if (endp fields) t
    (let* ((name (caar fields)) (postp (cdar fields))
           (formal (s14-slow-issue-name "formal/" name)))
      (and (s14-slow-issue-pins-listed-p name postp width)
           (s14-slow-issue-pins-listed-p formal postp width)
           (s14-slow-issue-field-catalog-p (cdr fields) width)))))

(defconst *s14-slow-issue-ports*
  '(("root/radicand_shift_q" 46 2)
    ("divider/dividend_shift_q" 64 5)
    ("divider/divisor_q" 64 4)
    ("divider/negative_q" 1 2)
    ("divider/divide_by_zero_q" 1 3)))

(defun s14-slow-issue-port-catalog-p (rows)
  (if (endp rows) t
    (and (s14-slow-issue-field-catalog-p (s14-slow-issue-field-list (caar rows)) (cadar rows))
         (s14-slow-issue-port-catalog-p (cdr rows)))))

(defun s14-slow-issue-source-catalog-p (names)
  (if (endp names) t
    (and (s14-slow-issue-pins-listed-p (car names) nil 64)
         (s14-slow-issue-source-catalog-p (cdr names)))))

(assert-event
 (and (equal (len *s14-root-sites*) 3)
      (equal (len *s14-div-sites*) 17)
      (s14-slow-issue-port-catalog-p *s14-slow-issue-ports*)
      (s14-slow-issue-source-catalog-p
        '("native-arg0" "formal/native-arg0" "formal/sub-native-arg0"
          "native-arg1" "formal/native-arg1" "formal/sub-native-arg1"))))

(defun s14-slow-issue-or (terms)
  (if (endp terms) 0
    (s14-arithmetic-select (s14-arithmetic-case-equal (car terms) 1)
                           1 (s14-slow-issue-or (cdr terms)))))

(defun s14-slow-issue-site-launches (sites rootp)
  (if (endp sites) nil
    (cons (s14-iterative-writeback-guard (car sites) rootp :launch)
          (s14-slow-issue-site-launches (cdr sites) rootp))))

(defund s14-slow-issue-launch-guard (rootp)
  (s14-slow-issue-or
    (s14-slow-issue-site-launches (if rootp *s14-root-sites* *s14-div-sites*) rootp)))

(defun s14-slow-issue-source-aliases (name)
  (let* ((actual (s14-slow-issue-contact-term name nil))
         (formal (s14-slow-issue-contact-term (s14-slow-issue-name "formal/" name) nil))
         (other (s14-slow-issue-contact-term (s14-slow-issue-name "formal/sub-" name) nil)))
    (list (cons actual formal) (cons other formal))))

(defun s14-slow-issue-port-comparisons (fields expected)
  (if (endp fields) nil
    (let* ((name (caar fields)) (postp (cdar fields))
           (wire (s14-slow-issue-contact-term name postp))
           (formal (s14-slow-issue-contact-term (s14-slow-issue-name "formal/" name) postp)))
      (list* (cons wire formal) (cons formal (car expected))
             (s14-slow-issue-port-comparisons (cdr fields) (cdr expected))))))

(defun s14-slow-issue-group-comparisons (rows launch)
  (if (endp rows) nil
    (let* ((row (car rows))
           (word (nth (caddr row) launch))
           (expected (list word word (logmask (cadr row)) 0)))
      (append (s14-slow-issue-port-comparisons (s14-slow-issue-field-list (car row)) expected)
              (s14-slow-issue-group-comparisons (cdr rows) launch)))))

(defund s14-slow-issue-ready-comparisons (rootp)
  (let ((wire (if rootp "chip/service/core/busy_q_0" "chip/service/core/busy_q")))
    (list (cons (s14-public-pre-contact wire) 0)
          (cons (m5d-vg-status-bit (if rootp "root_valid" "div_valid")) 0))))

(defund s14-slow-issue-comparisons (rootp)
  (let ((a (s14-slow-issue-contact-term "formal/native-arg0" nil))
        (b (s14-slow-issue-contact-term "formal/native-arg1" nil))
        (launch (s14-iterative-expected-launch-state rootp)))
    (append (s14-slow-issue-ready-comparisons rootp)
            (s14-slow-issue-source-aliases "native-arg0")
            (s14-slow-issue-source-aliases "native-arg1")
            (list (cons a (s14-iterative-request-numerator)))
            (and (not rootp) (list (cons b (s14-iterative-request-denominator))))
            (s14-slow-issue-group-comparisons
              (if rootp (list (car *s14-slow-issue-ports*)) (cdr *s14-slow-issue-ports*))
              launch))))

(defun s14-slow-issue-differences (pairs)
  (if (endp pairs) nil
    (cons (s14-public-bit-difference (caar pairs) (cdar pairs))
          (s14-slow-issue-differences (cdr pairs)))))

(defund s14-slow-issue-checked-cone (rootp)
  (s14-arithmetic-select (s14-slow-issue-launch-guard rootp)
    (s14-slow-issue-or (s14-slow-issue-differences (s14-slow-issue-comparisons rootp)))
    0))

(local
 (defthmd s14-slow-issue-empty-mask
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
                    :in-theory (enable svex-env-check-boolmasks)))))

(defun s14-slow-issue-certify-cone (rootp name)
  (declare (xargs :mode :program))
  (b* ((miter (s14-slow-issue-checked-cone rootp))
       (proof (s14-public-proof-for-difference miter nil)))
    `(defthmd ,name
       (equal (svex-eval (s14-slow-issue-checked-cone ,rootp) env) 0)
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                          (term (s14-slow-issue-checked-cone ,rootp)) (bools nil) (proof ',proof)))
         :in-theory (union-theories '(s14-slow-issue-empty-mask (:e s14-slow-issue-checked-cone)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t)))))

(make-event
 (value (s14-slow-issue-certify-cone t 's14-fit14-root-issue-observer-matches-the-launched-request)))
(make-event
 (value (s14-slow-issue-certify-cone nil 's14-fit14-divider-issue-observer-matches-the-launched-request)))
