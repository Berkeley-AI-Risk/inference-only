(in-package "SV")

(include-book "native-fetch-rotary-cone" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-post-probe-encodes-raw-lookup
   (implies (and (svex-env-p post) (stringp wire))
     (equal (s14-snapshot-observation-bit (s14-probe-bit wire post))
            (s14-snapshot-observation-bit (svex-env-lookup wire post))))
   :hints (("Goal" :cases ((hons-assoc-equal wire post))
                   :in-theory (enable s14-probe-bit s14-snapshot-observation-bit
                                      hons-get svex-env-lookup svar-fix bitp)))))

(local
 (defthmd s14-fetch-post-bit-expression-observes-the-fitted-contact
   (implies (and (bitp rx) (stringp wire) (svex-lookup wire (caddr (s14-machine-tables))))
     (equal (svex-eval (s14-snapshot-code-bit (s14-fetch-actual-post-form wire))
                        (s14-public-native-base 1 rx prior))
            (s14-snapshot-observation-bit
              (s14-probe-bit wire (s14-public-native-post prior 1 rx)))))
   :hints (("Goal"
     :use (s14-fetch-before-and-after-are-native-contact-environments
           s14-fetch-post-snapshot-uses-the-compiled-edge
           (:instance s14-fetch-post-probe-encodes-raw-lookup
             (post (s14-public-native-post prior 1 rx))))
     :in-theory (union-theories '(s14-snapshot-code-bit-reflects-knownness)
                 (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-fetch-post-contacts-listed (wires)
  (if (endp wires) t
    (and (stringp (car wires))
         (svex-lookup (car wires) (caddr (s14-machine-tables)))
         (s14-fetch-post-contacts-listed (cdr wires)))))

(local
 (defthmd s14-fetch-eval-concat-physical-bit
   (equal (svex-eval (svex-call 'concat (list 1 a b)) env)
          (4vec-concat 1 (svex-eval a env) (svex-eval b env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local
 (defthmd s14-fetch-classified-bit-and-higher-digits
   (implies (4vec-p high)
     (equal (s14-snapshot-classify-strobes
              (4vec-concat 1 (s14-snapshot-observation-bit low) high))
            (if (and (bitp low) (natp (s14-snapshot-classify-strobes high)))
                (+ low (* 2 (s14-snapshot-classify-strobes high)))
              :unobserved)))
   :hints (("Goal" :cases ((equal low 0) (equal low 1))
       :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-observation-bit
                          bitp bitops::ash-is-expt-*-x logapp acl2::expt2
                          4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))

(defthmd s14-fetch-compiled-post-vector-preserves-the-observer-word
  (implies (and (bitp rx) (s14-fetch-post-contacts-listed wires))
    (equal (s14-snapshot-classify-strobes
             (svex-eval (s14-fetch-compiled-post-vector wires)
                        (s14-public-native-base 1 rx prior)))
           (s14-probe-word wires (s14-public-native-post prior 1 rx))))
  :hints (("Goal" :induct (s14-fetch-compiled-post-vector wires)
    :in-theory (union-theories '(s14-fetch-compiled-post-vector s14-fetch-post-contacts-listed
        s14-fetch-eval-concat-physical-bit s14-fetch-classified-bit-and-higher-digits
        s14-fetch-post-bit-expression-observes-the-fitted-contact
        return-type-of-svex-eval.val s14-probe-word svex-eval-of-quoted
        (:e svex-kind) (:e svex-quote->val) (:e s14-snapshot-classify-strobes)
        (:e natp) car-cons cdr-cons)
      (theory 'minimal-theory)))))
