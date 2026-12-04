(in-package "SV")
(include-book "routed-kv-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-kv-depth-selector (v)
  (cons "core" (if v "vc_selected" "kc_selected")))

(defund s14-kv-depth-bit-known (v physical)
  (4vec-boolmaskp
   (svex-env-lookup (s14-public-register-key (s14-kv-depth-selector v)) physical) 1))

(defund s14-kv-depth-bits-known (physical)
  (and (s14-kv-depth-bit-known nil physical)
       (s14-kv-depth-bit-known t physical)))

(defthmd s14-kv-selector-known-in-the-sampled-base
  (equal (s14-kv-depth-bit-known v (s14-public-native-base 1 rx prior))
         (s14-kv-depth-bit-known v prior))
  :hints (("Goal" :in-theory
    (union-theories '(s14-kv-depth-bit-known m5d-kv-raw-previous-state-is-the-actual-delayed-register)
                    (theory 'minimal-theory)))))

(defund s14-kv-public-plus-selector-mask (v)
  (acons (s14-public-register-key (s14-kv-depth-selector v)) 1 *s14-fitted-completion-inputs*))

(local
 (defthmd s14-kv-boolmask-lookup-with-added-selector
   (equal (svar-boolmasks-lookup var (acons key 1 rest))
          (if (equal (svar-fix var) key) 1 (svar-boolmasks-lookup var rest)))
   :hints (("Goal" :in-theory (enable svar-boolmasks-lookup acons hons-get)
     :do-not-induct t))))

(local
 (defthmd s14-kv-one-known-bit-extends-an-environment-mask
   (implies (and (svar-p key) (svex-env-boolmasks-ok env rest)
                 (4vec-boolmaskp (svex-env-lookup key env) 1))
     (svex-env-boolmasks-ok env (acons key 1 rest)))
   :hints (("Goal"
     :use ((:instance svex-env-boolmasks-ok-necc
           (boolmasks rest) (v (svex-env-boolmasks-ok-witness env (acons key 1 rest)))))
     :expand ((svex-env-boolmasks-ok env (acons key 1 rest)))
     :in-theory (union-theories '(s14-kv-boolmask-lookup-with-added-selector
                                svex-env-lookup-of-svar-fix-var)
                   (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-kv-public-bits-and-old-selector-type-the-augmented-mask
  (implies (and (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
                (s14-kv-depth-bit-known v env))
    (svex-env-boolmasks-ok env (s14-kv-public-plus-selector-mask v)))
  :hints (("Goal" :cases (v)
    :in-theory (union-theories '(s14-kv-depth-bit-known s14-kv-depth-selector
          s14-kv-public-plus-selector-mask s14-kv-one-known-bit-extends-an-environment-mask
          (:e s14-public-register-key) (:e svar-p))
        (theory 'minimal-theory)))))

(local
 (defthmd s14-kv-integer-is-a-known-bit-word
   (implies (integerp word) (4vec-boolmaskp word 1))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->lower 4vec->upper 4vec-p)))))

(local
 (defthmd s14-kv-depth-bit-follows-from-difference-check
   (implies (and (bitp rst) (bitp rx)
                 (svar-boolmasks-p mask)
                 (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) mask)
                 (s14-snapshot-verified-proof
                    (s14-public-bit-difference
                      (s14-public-unsigned-check 1 (s14-public-register-form (s14-kv-depth-selector v))) -1)
                    mask proof))
     (s14-kv-depth-bit-known v (s14-public-native-high prior rst rx)))
   :hints (("Goal"
     :use ((:instance s14-public-verified-outputs-agree
              (lhs (s14-public-unsigned-check 1 (s14-public-register-form (s14-kv-depth-selector v))))
              (rhs -1) (masks mask) (env (s14-public-native-base rst rx prior)))
           (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
              (w 1) (term (s14-public-register-form (s14-kv-depth-selector v)))
              (env (s14-public-native-base rst rx prior)))
           (:instance s14-public-fitted-register-on-the-real-rising-edge (name (s14-kv-depth-selector v))))
     :in-theory (union-theories '(s14-kv-depth-bit-known s14-kv-integer-is-a-known-bit-word
                unsigned-byte-p integer-range-p svex-eval-of-quoted
                (:e svex-kind) (:e svex-quote->val) (:e member-equal))
               (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-kv-selector-binary-certificate (v name)
   (declare (xargs :mode :program))
   (b* ((form (s14-public-register-form (s14-kv-depth-selector v)))
        (test (s14-public-unsigned-check 1 form))
        (mask (s14-kv-public-plus-selector-mask v))
        (proof (s14-public-proof-for-difference (s14-public-bit-difference test -1) mask)))
     `(defthmd ,name
        (implies (and (bitp rst) (bitp rx)
                      (svex-env-boolmasks-ok (s14-public-native-base rst rx prior)
                                            (s14-kv-public-plus-selector-mask ,v)))
          (s14-kv-depth-bit-known ,v (s14-public-native-high prior rst rx)))
        :hints (("Goal"
          :use ((:instance s14-kv-depth-bit-follows-from-difference-check
                   (v ,v) (mask (s14-kv-public-plus-selector-mask ,v)) (proof ',proof)))
          :in-theory (union-theories '((:e s14-kv-depth-selector) (:e s14-public-register-form)
                (:e s14-kv-public-plus-selector-mask) (:e s14-public-unsigned-check)
                (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
              (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(local (make-event (value (s14-kv-selector-binary-certificate nil 's14-k-selector-fitted-equation-is-binary))))
(local (make-event (value (s14-kv-selector-binary-certificate t 's14-v-selector-fitted-equation-is-binary))))

(defthmd s14-kv-depth-bits-remain-known-on-released-edges
  (implies (and (bitp rx) (s14-kv-depth-bits-known prior)
                (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) *s14-fitted-completion-inputs*))
    (s14-kv-depth-bits-known (s14-public-native-high prior 1 rx)))
  :hints (("Goal"
    :use ((:instance s14-k-selector-fitted-equation-is-binary (rst 1))
          (:instance s14-v-selector-fitted-equation-is-binary (rst 1)))
    :in-theory (union-theories '(s14-kv-depth-bits-known
         s14-kv-public-bits-and-old-selector-type-the-augmented-mask
         s14-kv-selector-known-in-the-sampled-base (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
