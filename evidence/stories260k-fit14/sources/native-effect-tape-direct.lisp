(in-package "SV")
(include-book "native-effect-quiet-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-engine-neutral" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-string-probe-encodes-its-raw-lookup
 (implies (and (svex-env-p env) (stringp wire))
    (equal (s14-snapshot-observation-bit (s14-probe-bit wire env))
           (s14-snapshot-observation-bit (svex-env-lookup wire env))))
 :hints (("Goal" :cases ((hons-assoc-equal wire env)) :in-theory (enable s14-probe-bit s14-snapshot-observation-bit
                             hons-get svex-env-lookup svar-fix bitp)))))
(local (defthmd s14-effect-single-fitted-digit-is-the-observed-bit
 (implies (and (stringp wire) (svex-lookup wire (cadr (s14-machine-tables))))
  (equal (svex-eval (s14-snapshot-code-bit (s14-public-pre-contact wire)) (s14-public-native-base rst rx prior))
         (s14-snapshot-observation-bit (s14-probe-bit wire (s14-public-native-pre prior rst rx)))))
 :hints (("Goal" :use (s14-effect-actual-before-after-environments
     s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
     (:instance s14-effect-string-probe-encodes-its-raw-lookup (env (s14-public-native-pre prior rst rx))))
   :in-theory (union-theories '(s14-snapshot-code-bit-reflects-knownness) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-effect-word-expression (wires)
 (if (endp wires) 0 (svex-call 'concat (list 1 (s14-snapshot-code-bit (s14-public-pre-contact (car wires))) (s14-effect-word-expression (cdr wires))))))
(defun s14-effect-word-contacts-listed (wires)
 (if (endp wires) t (and (stringp (car wires)) (svex-lookup (car wires) (cadr (s14-machine-tables)))
           (s14-effect-word-contacts-listed (cdr wires)))))
(local (defthmd s14-effect-three-arguments-concatenate
 (equal (svex-eval (svex-call 'concat (list 1 a b)) env) (4vec-concat 1 (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd s14-effect-classify-one-bit-and-known-higher-digits
 (implies (4vec-p high)
  (equal (s14-snapshot-classify-strobes (4vec-concat 1 (s14-snapshot-observation-bit low) high))
     (if (and (bitp low) (natp (s14-snapshot-classify-strobes high))) (+ low (* 2 (s14-snapshot-classify-strobes high)))
       :unobserved)))
 :hints (("Goal" :cases ((equal low 0) (equal low 1))
   :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-observation-bit bitp
                      bitops::ash-is-expt-*-x logapp acl2::expt2 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))
(defthmd s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
 (implies (s14-effect-word-contacts-listed wires)
    (equal (s14-snapshot-classify-strobes (svex-eval (s14-effect-word-expression wires) (s14-public-native-base rst rx prior)))
           (s14-probe-word wires (s14-public-native-pre prior rst rx))))
 :hints (("Goal" :induct (s14-effect-word-expression wires)
    :in-theory (union-theories '(s14-effect-word-expression s14-effect-word-contacts-listed s14-effect-three-arguments-concatenate
      s14-effect-classify-one-bit-and-known-higher-digits s14-effect-single-fitted-digit-is-the-observed-bit
      return-type-of-svex-eval.val s14-probe-word svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
      (:e s14-snapshot-classify-strobes) (:e natp) car-cons cdr-cons) (theory 'minimal-theory)))))
