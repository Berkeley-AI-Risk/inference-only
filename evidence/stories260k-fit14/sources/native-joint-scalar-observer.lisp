; Bind the scalar FETCH rows to the actual operand latches at the fitted
; observer's post-edge sample.
(in-package "SV")

(include-book "native-fetch-observer-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-m1-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-state-forms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-scalar-fitted-operand-path (bank)
  (cons "core" (caddr (assoc-eq bank *s14-physical-scalar-registers*))))

(defund s14-scalar-fitted-operand-pin (bank bit)
  (nth bit (nth 6 (s14-scalar-native-lane bank))))

(local
 (defund s14-scalar-post-pin-equation-agrees (bank bit)
   (let* ((wire (s14-scalar-fitted-operand-pin bank bit))
          (actual (m5d-kv-specialize (s14-fetch-actual-post-form wire)))
          (register (m5d-kv-specialize (s14-public-register-form (s14-scalar-fitted-operand-path bank))))
          (expected (svex-rewrite-top (s14-fetch-pin-slice bit register))))
     (and (stringp wire)
          (svex-lookup wire (caddr (s14-machine-tables)))
          (equal actual expected)))))

(local
 (defun s14-scalar-operand-post-pins-agree (bank n)
   (or (zp n)
       (and (s14-scalar-post-pin-equation-agrees bank (1- n))
            (s14-scalar-operand-post-pins-agree bank (1- n))))))

(local
 (defun s14-all-scalar-observer-post-pin-equations-agree (rows)
   (if (endp rows)
       t
     (and (s14-scalar-operand-post-pins-agree (caar rows) (s14-scalar-m1-width (caar rows)))
          (s14-all-scalar-observer-post-pin-equations-agree (cdr rows))))))

(local (assert-event (s14-all-scalar-observer-post-pin-equations-agree *s14-physical-scalar-registers*)))

(local
 (defthmd s14-checked-scalar-bank-has-all-post-equations
   (implies (and (assoc-eq bank rows)
                 (s14-all-scalar-observer-post-pin-equations-agree rows))
     (s14-scalar-operand-post-pins-agree bank (s14-scalar-m1-width bank)))
   :hints (("Goal" :induct (len rows)
     :in-theory (e/d (s14-all-scalar-observer-post-pin-equations-agree assoc-equal)
                    (s14-scalar-operand-post-pins-agree s14-scalar-m1-width))))))

(local
 (defthmd s14-checked-scalar-pin-is-one-of-the-checked-post-equations
   (implies (and (natp bit) (natp n) (< bit n) (s14-scalar-operand-post-pins-agree bank n))
     (s14-scalar-post-pin-equation-agrees bank bit))
   :hints (("Goal" :induct (s14-scalar-operand-post-pins-agree bank n)
     :in-theory (e/d (s14-scalar-operand-post-pins-agree) (s14-scalar-post-pin-equation-agrees))))))

(local
 (defthmd s14-scalar-fitted-width-is-natural
   (natp (s14-scalar-m1-width bank))
   :hints (("Goal" :in-theory (e/d (s14-scalar-m1-width) (s14-scalar-native-lane))))))

(local
 (defthmd s14-each-observed-scalar-bit-has-the-pinned-register-equation
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (natp bit)
                 (< bit (s14-scalar-m1-width bank)))
     (s14-scalar-post-pin-equation-agrees bank bit))
   :hints (("Goal"
     :use (s14-scalar-fitted-width-is-natural
           (:instance s14-checked-scalar-bank-has-all-post-equations
              (rows *s14-physical-scalar-registers*))
           (:instance s14-checked-scalar-pin-is-one-of-the-checked-post-equations
              (n (s14-scalar-m1-width bank))))
     :in-theory (union-theories '((:type-prescription s14-scalar-m1-width)
           (:e s14-all-scalar-observer-post-pin-equations-agree))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-each-fitted-scalar-observer-pin-reads-the-real-successor-operand-bit
  (let* ((name (s14-scalar-fitted-operand-path bank))
         (wire (s14-scalar-fitted-operand-pin bank bit))
         (post (s14-public-native-post prior 1 rx))
         (next (s14-public-native-high prior 1 rx))
         (raw (svex-env-lookup (s14-public-register-key name) next)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (bitp rx) (natp bit)
                  (< bit (s14-scalar-m1-width bank)))
      (and (stringp wire)
           (equal (svex-env-lookup wire post) (4vec-concat 1 (4vec-rsh bit raw) 0)))))
  :hints (("Goal"
    :use (s14-each-observed-scalar-bit-has-the-pinned-register-equation
          (:instance s14-fetch-post-snapshot-uses-the-compiled-edge
             (wire (s14-scalar-fitted-operand-pin bank bit)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-fetch-actual-post-form (s14-scalar-fitted-operand-pin bank bit))))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-public-register-form (s14-scalar-fitted-operand-path bank))))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
             (rst 1) (name (s14-scalar-fitted-operand-path bank)))
          (:instance s14-fetch-pin-slice-evaluates
             (term (m5d-kv-specialize (s14-public-register-form (s14-scalar-fitted-operand-path bank))))
             (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-scalar-post-pin-equation-agrees svex-rewrite-top-correct (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
