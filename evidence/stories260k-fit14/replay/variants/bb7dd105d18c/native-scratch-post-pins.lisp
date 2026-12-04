(in-package "SV")
(include-book "native-scratch-read-port" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-idle-issue-gates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local
 (defun s14-scratch-post-pin (bank bit)
   (nth bit (nth 6 (s14-native-scratch-row bank)))))

(local
 (defund s14-scratch-post-bit-alias-p (bank w bit)
   (let ((wire (s14-scratch-post-pin bank bit)))
     (and (svex-lookup wire (caddr (s14-machine-tables)))
          (equal (m5d-kv-specialize (s14-effect-post-contact wire))
                 (s14-scratch-read-native-next bank w bit))))))

(local
 (defun s14-scratch-post-bank-aliases-p (bank w count)
   (or (zp count)
       (and (s14-scratch-post-bit-alias-p bank w (1- count))
            (s14-scratch-post-bank-aliases-p bank w (1- count))))))

(local
 (defun s14-scratch-post-layout-aliases-p (rows)
   (if (endp rows) t
     (and (s14-scratch-post-bank-aliases-p (caar rows) (caddar rows) (cadddr (car rows)))
          (s14-scratch-post-layout-aliases-p (cdr rows))))))

(local (assert-event (s14-scratch-post-layout-aliases-p acl2::*s14-scratch-layout*)))

(local
 (defthmd s14-scratch-post-layout-covers-every-bank
   (let ((row (assoc-eq bank rows)))
     (implies (and row (s14-scratch-post-layout-aliases-p rows))
       (s14-scratch-post-bank-aliases-p bank (caddr row) (cadddr row))))
   :hints (("Goal" :induct (len rows)
     :in-theory (e/d (s14-scratch-post-layout-aliases-p assoc-equal)
                     (s14-scratch-post-bank-aliases-p))))))

(local
 (defthmd s14-scratch-post-bank-covers-every-bit
   (implies (and (natp bit) (natp count) (< bit count)
                 (s14-scratch-post-bank-aliases-p bank w count))
     (s14-scratch-post-bit-alias-p bank w bit))
   :hints (("Goal" :induct (s14-scratch-post-bank-aliases-p bank w count)
     :in-theory (enable s14-scratch-post-bank-aliases-p)))))

(local
 (defthmd s14-scratch-post-binding-has-a-positive-cell-width
   (implies (s14-scratch-visible-bitp bank bit)
     (and (posp (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
          (natp (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
   :hints (("Goal" :in-theory (union-theories '(s14-scratch-visible-bitp assoc-equal
          (:e car) (:e cdr) (:e consp) (:e natp) (:e posp) (:e equal))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-scratch-physical-post-bit-alias-is-certified-for-every-visible-bit
   (implies (s14-scratch-visible-bitp bank bit)
     (s14-scratch-post-bit-alias-p bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))
   :hints (("Goal"
     :use (s14-scratch-post-binding-has-a-positive-cell-width
           (:instance s14-scratch-post-layout-covers-every-bank (rows acl2::*s14-scratch-layout*))
           (:instance s14-scratch-post-bank-covers-every-bit
              (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
              (count (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
     :in-theory (union-theories '(s14-scratch-visible-bitp
          (:e s14-scratch-post-layout-aliases-p)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scratch-post-offset-is-nonnegative
   (implies (and (natp bit) (posp w))
     (natp (if (equal w 4) bit (mod bit w))))
   :hints (("Goal"
     :use ((:instance acl2::mod-type (x bit) (y w))
           (:instance acl2::integerp-mod (m bit) (n w)))
     :in-theory (enable natp posp)))))

(local
 (defthmd s14-scratch-post-bit-term-selects-the-register-slice
   (implies (natp offset)
     (equal (svex-eval (s14-scratch-physical-bit-term offset term) env)
            (4vec-concat 1 (4vec-rsh offset (svex-eval term env)) 0)))
   :hints (("Goal"
     :in-theory (e/d (s14-scratch-physical-bit-term s14-public-limit-term svex-rewrite-top-correct
           svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)
        (4vec-concat 4vec-rsh))))))

(defthmd s14-every-physical-post-scratch-pin-is-its-actual-successor-response-bit
  (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
         (w (caddr row))
         (wire (nth bit (nth 6 (s14-native-scratch-row bank)))))
    (implies (and (bitp rx) (s14-scratch-visible-bitp bank bit))
      (equal (svex-env-lookup wire (s14-public-native-post prior 1 rx))
             (s14-scratch-registered-output-bit bank w bit (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use (s14-scratch-physical-post-bit-alias-is-certified-for-every-visible-bit
          s14-scratch-post-binding-has-a-positive-cell-width
          (:instance s14-effect-real-post-contact-from-the-true-rising-clock
             (rst 1) (wire (nth bit (nth 6 (s14-native-scratch-row bank)))))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-effect-post-contact (nth bit (nth 6 (s14-native-scratch-row bank))))))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-public-register-form
               (s14-scratch-read-target-path bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
             (rst 1) (name (s14-scratch-read-target-path bank
                             (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit)))
          (:instance s14-scratch-post-offset-is-nonnegative
             (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
    :in-theory (union-theories '(s14-scratch-post-bit-alias-p s14-scratch-post-pin
         s14-scratch-visible-bitp s14-scratch-read-native-next s14-scratch-registered-output-bit
         s14-scratch-post-bit-term-selects-the-register-slice (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
