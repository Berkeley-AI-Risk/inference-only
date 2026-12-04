(in-package "SV")
(include-book "native-divider-zero-frame" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-sources" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; This is the sampled #381 writeback operand. The binding book proves the
; equality with the writeback term using the same authenticated contact.
(defund s14-fitted-divider-request-denominator ()
  (s14-fast-formal-word "formal/native-arg1"))

; The sampled denominator needs to be binary on a real divider request.
; Zero is in this domain and can produce a qualified divider fault.
(defund s14-divider-request-denominator-known (env)
  (implies (equal (svex-eval (s14-divider-live-request-edge) env) 1)
    (integerp (svex-eval (s14-fitted-divider-request-denominator) env))))

(local
 (defund s14-divider-checked-denominator-ready ()
   (s14-arithmetic-select (s14-divider-live-request-edge)
     (s14-arithmetic-known-word (s14-fitted-divider-request-denominator)) 1)))

(defund s14-divider-zero-next-term ()
  (s14-arithmetic-select (s14-divider-live-request-edge)
    (m5d-vg-test '=== (s14-fitted-divider-request-denominator) 0)
    (s14-divider-zero-when-not-loading)))

(local
 (defthmd s14-divider-checked-denominator-ready-evaluates
   (implies (bitp (svex-eval (s14-divider-live-request-edge) env))
     (equal (svex-eval (s14-divider-checked-denominator-ready) env)
            (if (s14-divider-request-denominator-known env) 1 0)))
   :hints (("Goal" :use ((:instance s14-arithmetic-eval-known-word
                                  (term (s14-fitted-divider-request-denominator))))
     :in-theory (union-theories '(s14-divider-checked-denominator-ready
       s14-divider-request-denominator-known s14-arithmetic-eval-case-select
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) bitp (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(make-event
 (b* ((test (s14-public-unsigned-check 1 (s14-divider-live-request-edge)))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-public-proof-for-difference (s14-public-bit-difference test -1) masks)))
  (value
   `(defthmd s14-fitted-divider-request-decode-is-binary
      (implies (s14-cursor-slow-control-inputs-known env)
        (bitp (svex-eval (s14-divider-live-request-edge) env)))
      :hints (("Goal"
        :use ((:instance s14-public-verified-outputs-agree
                 (lhs ',test) (rhs -1) (masks *s14-cursor-slow-control-input-masks*)
                 (proof ',proof))
              (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
                 (term (s14-divider-live-request-edge)) (w 1)))
        :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
           (:e s14-divider-live-request-edge) (:e s14-public-unsigned-check)
           (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
           (:e svar-boolmasks-p) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
           unsigned-byte-p integer-range-p bitp (:e member-equal) (:e expt) (:e <))
           (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))

(local
 (defthmd s14-one-bit-limit-follows-the-sliced-word
   (equal (svex-eval (s14-public-limit-term 1 term) env)
          (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval
     svexlist-eval svex-apply)))))

(make-event
 (b* ((guard (s14-divider-checked-denominator-ready))
      (actual (s14-public-risen-term *s14-divider-zero-row*))
      (expected (s14-divider-zero-next-term))
      (miter (s14-slow-direct-error guard actual expected))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate miter masks)))
  (value
   `(local
     (defthmd s14-checked-divider-zero-equation
       (implies (and (s14-cursor-slow-control-inputs-known env)
                     (equal (svex-eval (s14-divider-checked-denominator-ready) env) 1))
         (equal (svex-eval (s14-public-risen-term *s14-divider-zero-row*) env)
                (svex-eval (s14-divider-zero-next-term) env)))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                   (guard ',guard) (actual ',actual) (expected ',expected)
                   (bools *s14-cursor-slow-control-input-masks*) (proof ',proof)))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
            (:e s14-divider-checked-denominator-ready) (:e s14-divider-zero-next-term)
            (:e s14-public-risen-term) (:e s14-slow-direct-error)
            (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
           (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))))

(local
 (defthmd s14-iterative-evaluate-register-lookup
   (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
   :hints (("Goal" :in-theory (enable svex-eval)))))

(defthmd s14-divider-zero-flag-follows-the-real-request-or-frame-clock
  (let ((env (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-divider-request-denominator-known env))
      (equal (svex-eval (s14-public-previous-term *s14-divider-zero-row*)
                        (s14-public-native-high prior rst rx))
             (svex-eval (s14-divider-zero-next-term) env))))
  :hints (("Goal"
    :use ((:instance s14-fitted-divider-request-decode-is-binary (env (s14-public-native-base rst rx prior)))
          (:instance s14-checked-divider-zero-equation (env (s14-public-native-base rst rx prior)))
          (:instance s14-divider-checked-denominator-ready-evaluates (env (s14-public-native-base rst rx prior)))
          (:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr *s14-divider-zero-row*))))
    :in-theory (union-theories '(s14-public-risen-term s14-public-previous-term
      s14-one-bit-limit-follows-the-sliced-word s14-iterative-evaluate-register-lookup (:e svex-var)
      (:e car) (:e cdr) (:e nth))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(make-event
 (b* ((guard (s14-divider-checked-denominator-ready))
      (word (s14-public-risen-term *s14-divider-zero-row*))
      (test (s14-public-unsigned-check 1 word))
      (miter (s14-slow-direct-error guard test -1))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate miter masks)))
  (value
   `(local
     (defthmd s14-checked-next-zero-word-is-defined
       (implies (and (s14-cursor-slow-control-inputs-known env)
                     (equal (svex-eval (s14-divider-checked-denominator-ready) env) 1))
         (integerp (svex-eval (s14-public-risen-term *s14-divider-zero-row*) env)))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                   (guard ',guard) (actual ',test) (expected -1)
                   (bools *s14-cursor-slow-control-input-masks*) (proof ',proof))
               (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
                  (term (s14-public-risen-term *s14-divider-zero-row*)) (w 1)))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
            (:e s14-divider-checked-denominator-ready) (:e s14-public-unsigned-check)
            (:e s14-public-risen-term) (:e s14-slow-direct-error)
            (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
            unsigned-byte-p integer-range-p (:e member-equal)
            svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
           (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))))

(defthmd s14-divider-zero-is-defined-at-the-real-edge
  (let ((env (s14-public-native-base rst rx prior)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-cursor-slow-control-inputs-known env)
                  (s14-divider-request-denominator-known env))
      (integerp (svex-eval (s14-public-previous-term *s14-divider-zero-row*)
                          (s14-public-native-high prior rst rx)))))
  :hints (("Goal"
    :use ((:instance s14-fitted-divider-request-decode-is-binary
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-divider-checked-denominator-ready-evaluates
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-checked-next-zero-word-is-defined
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
                     (name (cadr *s14-divider-zero-row*))))
    :in-theory (union-theories '(s14-public-risen-term s14-public-previous-term
      s14-one-bit-limit-follows-the-sliced-word s14-iterative-evaluate-register-lookup
      (:e svex-var) (:e car) (:e cdr))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
