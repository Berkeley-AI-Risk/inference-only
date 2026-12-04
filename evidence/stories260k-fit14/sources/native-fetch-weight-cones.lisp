(in-package "SV")

(include-book "native-fetch-rotary-cone" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-fetch-weight-lane (bank)
  (nth (+ 27 (nfix bank)) acl2::*s14-native-event-lanes*))

(defun s14-fetch-weight-lanes-have-the-original-layout (n)
  (if (zp n) t
    (let* ((bank (1- n))
           (lane (s14-fetch-weight-lane bank)))
      (and (eq (car lane) :weights)
           (equal (nth 1 lane) (ash bank 14))
           (equal (nth 8 lane) 1)
           (equal (len (nth 4 lane)) 14)
           (equal (len (nth 6 lane)) 10)
           (s14-fetch-weight-lanes-have-the-original-layout bank)))))

(assert-event (s14-fetch-weight-lanes-have-the-original-layout 16))

(defund s14-fetch-weight-request-term (bank)
  (s14-public-pre-contact (nth 2 (s14-fetch-weight-lane bank))))

(defund s14-fetch-weight-address-term (bank)
  (s14-effect-word-expression (nth 4 (s14-fetch-weight-lane bank))))

(defund s14-fetch-weight-post-term (bank)
  (s14-fetch-compiled-post-vector (nth 6 (s14-fetch-weight-lane bank))))

(defun s14-fetch-weight-prom-planes (addr images)
  (if (endp images) 0
    (svex-call 'concat
               (list 1 (svex-call 'partsel (list addr 1 (svex-quote (car images))))
                     (s14-fetch-weight-prom-planes addr (cdr images))))))

(defund s14-fetch-weight-prom-term (bank)
  (s14-fetch-weight-prom-planes (s14-fetch-weight-address-term bank)
                                (nth bank *s14-native-w10*)))

(defund s14-fetch-weight-observation-miter (bank)
  (m5d-kv-specialize
    (s14-effect-when-equal (s14-fetch-weight-request-term bank) 1
      (s14-public-bit-difference (s14-fetch-weight-post-term bank)
                                 (s14-fetch-weight-prom-term bank))
      0)))

(defund s14-fetch-weight-observation-masks (bank)
  (m5d-vg-masks
   (svexlist-variable-mask-alist
    (list (s14-fetch-weight-request-term bank) (s14-fetch-weight-address-term bank)))))

(defun s14-fetch-verify-one-weight-cone (bank)
  (declare (xargs :mode :program))
  (let* ((term (s14-fetch-weight-observation-miter bank))
         (masks (s14-fetch-weight-observation-masks bank))
         (name (acl2::packn-pos (list 's14-enabled-weight-observer-selects-the-authentic-prom-bank- bank)
                                's14-fetch-weight-lane))
         (proof (s14-public-proof-for-difference term masks)))
    `(defthmd ,name
       (implies (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks ,bank))
         (equal (svex-eval (s14-fetch-weight-observation-miter ,bank) env) 0))
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-fetch-weight-observation-miter ,bank))
                 (bools (s14-fetch-weight-observation-masks ,bank)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-fetch-weight-observation-miter)
                     (:e s14-fetch-weight-observation-masks)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t)))))

(defun s14-fetch-weight-cone-prefix-name (n)
  (acl2::packn-pos (list 's14-fetch-weight-cones-below- n) 's14-fetch-weight-lane))

(defun s14-fetch-verify-weight-cones (n)
  (declare (xargs :mode :program))
  (if (zp n) nil
    (let* ((bank (1- n))
           (specific (s14-fetch-verify-one-weight-cone bank))
           (previous (s14-fetch-weight-cone-prefix-name bank))
           (name (s14-fetch-weight-cone-prefix-name n)))
      (append (s14-fetch-verify-weight-cones bank)
              (list
               (list 'local specific)
               `(local
                 (defthmd ,name
                   (implies (and (natp bank) (< bank ,n)
                                 (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank)))
                     (equal (svex-eval (s14-fetch-weight-observation-miter bank) env) 0))
                   :hints (("Goal" :cases ((equal bank ,bank))
                            :use ,(if (zp bank) (list (cadr specific))
                                    (list (cadr specific) previous))
                             :in-theory (e/d (natp (:e <))
                                             (s14-fetch-weight-observation-miter
                                              (:e s14-fetch-weight-observation-miter)
                                              s14-fetch-weight-observation-masks
                                              (:e s14-fetch-weight-observation-masks)))
                            :do-not-induct t)))))))))

(make-event (value (cons 'progn (s14-fetch-verify-weight-cones 16))))

(defthmd s14-every-enabled-weight-observer-equation-selects-its-authentic-prom
  (implies (and (natp bank) (< bank 16)
                (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank)))
    (equal (svex-eval (s14-fetch-weight-observation-miter bank) env) 0))
  :hints (("Goal" :use s14-fetch-weight-cones-below-16
                   :in-theory (theory 'minimal-theory))))
