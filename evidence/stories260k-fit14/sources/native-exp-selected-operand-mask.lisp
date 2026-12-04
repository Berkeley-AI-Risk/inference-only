(in-package "SV")
(include-book "native-exp-operand-only-route" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defconst *s14-exp-real-a-operand-key* (s14-public-register-key '("core" . "a_operand")))

(local
 (defthmd s14-known-a-register-is-the-fitted-concatenation
   (equal (s14-scalar-actual-word :a t prior)
          (4vec-concat 64 (svex-env-lookup *s14-exp-real-a-operand-key* prior) 0))
  :hints (("Goal"
    :in-theory (union-theories '(s14-scalar-actual-word s14-scalar-native-part
                     (:e s14-scalar-native-lane) (:e assoc-equal) (:e len) (:e nth)
                     (:e equal) (:e car) (:e cdr) (:e s14-public-register-key))
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-selected-operand-pin-binding-lookup
   (equal (svex-env-lookup key (cons (cons pin val) rest))
          (if (equal (svar-fix key) pin) (4vec-fix val) (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-exp-a-operand-contents-ignore-the-current-public-pin-bindings
  (equal (svex-env-lookup *s14-exp-real-a-operand-key* (s14-public-native-base rst rx prior))
         (svex-env-lookup *s14-exp-real-a-operand-key* prior))
  :hints (("Goal"
   :in-theory (union-theories '(s14-public-native-base s14-public-base-env
                   s14-exp-selected-operand-pin-binding-lookup svex-env-lookup-of-append
                   (:e svar-fix) (:e equal) (:e s14-machine-tables) (:e car) (:e cdr)
                   (:e svex-env-boundp) (:e svar-p))
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-integer-concatenation-types-every-bit-of-the-64-bit-field
   (implies (integerp (4vec-concat 64 value 0))
      (4vec-boolmaskp value 18446744073709551615))
   :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
               (logmask))))))

(local
 (defthmd s14-single-fitted-64-bit-operand-mask-from-a-known-latch
   (implies (integerp (s14-scalar-actual-word :a t prior))
     (svex-env-boolmasks-ok (s14-public-native-base rst rx prior)
                           (list (cons *s14-exp-real-a-operand-key* 18446744073709551615))))
  :hints (("Goal"
   :use (s14-known-a-register-is-the-fitted-concatenation
         s14-exp-a-operand-contents-ignore-the-current-public-pin-bindings
         (:instance s14-exp-integer-concatenation-types-every-bit-of-the-64-bit-field
              (value (svex-env-lookup *s14-exp-real-a-operand-key* prior)))
         (:instance svex-env-check-boolmasks-correct
              (env (s14-public-native-base rst rx prior))
              (boolmasks (list (cons *s14-exp-real-a-operand-key* 18446744073709551615)))))
   :in-theory (union-theories '(svex-env-check-boolmasks (:e endp) (:e svar-p)
                   (:e svar-boolmasks-p) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(assert-event
 (equal *s14-exp-operand-prior-masks*
        (cons (cons *s14-exp-real-a-operand-key* 18446744073709551615)
              *s14-native-cursor-non-exp-mask*)))

(defthmd s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls
 (let ((env (s14-public-native-base rst rx prior)))
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-native-non-exp-cursor-status-state-known prior)
                (integerp (s14-scalar-actual-word :a t prior)))
   (svex-env-boolmasks-ok env *s14-exp-operand-prior-masks*)))
 :hints (("Goal"
  :use (s14-single-fitted-64-bit-operand-mask-from-a-known-latch
        s14-non-exp-cursor-mask-follows-from-fitted-prior-state
        (:instance s14-known-bits-cover-the-combined-mask-list
                   (env (s14-public-native-base rst rx prior))
                   (front (list (cons *s14-exp-real-a-operand-key* 18446744073709551615)))
                   (back *s14-native-cursor-non-exp-mask*)))
  :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known (:e binary-append))
                  (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
