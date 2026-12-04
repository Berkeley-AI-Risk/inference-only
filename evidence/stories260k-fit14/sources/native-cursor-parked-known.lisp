(in-package "SV")
(include-book "native-cursor-parked" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-known-controls-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-parked-cursor-edge-p (prior rst rx)
  (equal (svex-eval (s14-parked-cursor-guard)
                    (s14-public-native-base rst rx prior)) 1))

(defund s14-parked-cursor-words-known (registers)
  (svex-env-check-boolmasks (s14-public-width-masks *s14-parked-cursor-fields*) registers))

(local
 (defthmd s14-parked-truncated-known-word-has-the-full-physical-mask
   (implies (and (natp width) (integerp (4vec-concat width value 0)))
     (4vec-boolmaskp value (logmask width)))
   :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
               (logmask))))))

(local
 (defthmd s14-parked-eval-of-a-low-slice
   (implies (member-equal width '(1 3 7 8 9))
     (equal (svex-eval (s14-public-limit-term width term) env)
            (4vec-concat width (svex-eval term env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))

(local
 (defthmd s14-parked-next-word-is-a-slice-of-the-physical-register
   (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 3 7 8 9)))
     (equal (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))
            (4vec-concat (caddr row)
                         (svex-env-lookup (s14-public-register-key (cadr row))
                                           (s14-public-native-high prior rst rx))
                         0)))
   :hints (("Goal"
      :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
      :in-theory (union-theories '(s14-public-risen-term s14-parked-eval-of-a-low-slice)
                  (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defun s14-parked-cursor-known-word-event (index transition name)
  (declare (xargs :mode :program))
  (b* ((row (nth index *s14-parked-cursor-fields*))
       ((list & path width) row)
       (expected (s14-parked-cursor-expected row))
       (check-width (if (member-equal width '(8 9)) 10 width))
       (check (s14-public-unsigned-check check-width expected))
       (receipt (s14-public-proof-for-difference (s14-public-bit-difference check -1)
                         *s14-native-public-known-input-masks*)))
    `(defthmd ,name
       (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                     (s14-parked-cursor-edge-p prior rst rx))
         (4vec-boolmaskp
           (svex-env-lookup (s14-public-register-key ',path)
                             (s14-public-native-high prior rst rx)) ,(logmask width)))
       :hints (("Goal"
         :use (s14-native-legal-control-state-supplies-every-fitted-public-mask
               (:instance ,transition (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-verified-outputs-agree
                 (lhs ',check) (rhs -1) (masks *s14-native-public-known-input-masks*)
                 (proof ',receipt) (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
                 (w ,check-width) (term ',expected)
                 (env (s14-public-native-base rst rx prior)))
               (:instance s14-parked-next-word-is-a-slice-of-the-physical-register (row ',row))
               (:instance s14-parked-truncated-known-word-has-the-full-physical-mask
                 (width ,width)
                 (value (svex-env-lookup (s14-public-register-key ',path)
                                          (s14-public-native-high prior rst rx)))))
         :in-theory (union-theories '(s14-parked-cursor-edge-p
               (:e s14-parked-cursor-expected) (:e s14-public-unsigned-check)
               (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
               (:e svar-boolmasks-p) (:e member-equal) (:e logmask) (:e natp)
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
               unsigned-byte-p integer-range-p car-cons cdr-cons)
             (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-parked-cursor-known-word-event 0 's14-parked-cursor-fault-transition 's14-parked-next-fault-is-known)))
(make-event (value (s14-parked-cursor-known-word-event 1 's14-parked-cursor-pc-transition 's14-parked-next-pc-is-known)))
(make-event (value (s14-parked-cursor-known-word-event 2 's14-parked-cursor-age-transition 's14-parked-next-age-is-known)))
(make-event (value (s14-parked-cursor-known-word-event 3 's14-parked-cursor-i-transition 's14-parked-next-i-is-known)))
(make-event (value (s14-parked-cursor-known-word-event 4 's14-parked-cursor-j-transition 's14-parked-next-j-is-known)))
(make-event (value (s14-parked-cursor-known-word-event 5 's14-parked-cursor-k-transition 's14-parked-next-k-is-known)))

(defthmd s14-parked-cursor-preserves-all-six-physical-control-masks
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-parked-cursor-edge-p prior rst rx))
    (s14-parked-cursor-words-known (s14-public-native-high prior rst rx)))
  :hints (("Goal"
    :use (s14-parked-next-fault-is-known s14-parked-next-pc-is-known s14-parked-next-age-is-known
          s14-parked-next-i-is-known s14-parked-next-j-is-known s14-parked-next-k-is-known)
    :in-theory (union-theories '(s14-parked-cursor-words-known (:e s14-public-width-masks)
                      svex-env-check-boolmasks (:e car) (:e cdr) (:e endp)
                      car-cons cdr-cons (:e s14-public-register-key))
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
