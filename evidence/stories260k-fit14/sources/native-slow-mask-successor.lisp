(in-package "SV")
(include-book "native-slow-observed-mask" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defconst *s14-slow-next-mask-rows* (s14-public-width-masks *s14-cursor-slow-status-fields*))
(defconst *s14-slow-counter-mask-rows* (cdr *s14-slow-observed-extra-masks*))

(local
 (defthmd s14-slow-check-constrains-a-member-of-the-mask-list
  (implies (and (member-equal pair masks) (svar-p (car pair)) (consp pair)
                (svex-env-check-boolmasks masks env))
      (4vec-boolmaskp (svex-env-lookup (car pair) env) (cdr pair)))
  :hints (("Goal" :induct (svex-env-check-boolmasks masks env)
    :in-theory (e/d (svex-env-check-boolmasks member-equal)
                     (svex-env-lookup 4vec-boolmaskp))))))

(local
 (defthmd s14-slow-mask-membership-suffices-to-preserve-the-check
  (implies (and (subsetp-equal asked masks) (svex-env-check-boolmasks masks env))
      (svex-env-check-boolmasks asked env))
  :hints (("Goal" :induct (svex-env-check-boolmasks asked env)
     :in-theory (e/d (svex-env-check-boolmasks subsetp-equal car-cons cdr-cons)
                      (svex-env-lookup 4vec-boolmaskp)))
    ("Subgoal *1/2" :use ((:instance s14-slow-check-constrains-a-member-of-the-mask-list (pair (car asked))))))))

(defthmd s14-real-next-nonexp-status-and-iteration-counts-stay-known
 (let ((next (s14-public-native-high prior rst rx)))
  (implies (and (bitp rst) (bitp rx)
                (s14-cursor-slow-control-inputs-known (s14-public-native-base rst rx prior)))
    (and (s14-native-non-exp-cursor-status-state-known next)
         (svex-env-check-boolmasks *s14-slow-counter-mask-rows* next))))
 :hints (("Goal"
    :use (s14-native-iterative-status-and-counters-stay-known
          (:instance s14-slow-mask-membership-suffices-to-preserve-the-check
             (asked *s14-non-exp-cursor-additional-status-masks*) (masks *s14-slow-next-mask-rows*)
             (env (s14-public-native-high prior rst rx)))
          (:instance s14-slow-mask-membership-suffices-to-preserve-the-check
             (asked *s14-slow-counter-mask-rows*) (masks *s14-slow-next-mask-rows*)
             (env (s14-public-native-high prior rst rx))))
    :in-theory (union-theories '(s14-native-non-exp-cursor-status-state-known (:e s14-public-width-masks) (:e subsetp-equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-known-one-bit-divide-by-zero-word-justifies-its-native-mask
  (implies (integerp (svex-eval (s14-public-previous-term *s14-divider-zero-row*) env))
    (4vec-boolmaskp (svex-env-lookup (s14-public-register-key (cadr *s14-divider-zero-row*)) env) 1))
  :hints (("Goal"
   :in-theory (e/d (s14-public-previous-term s14-public-limit-term svex-eval svexlist-eval svex-apply
           4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
           bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
           bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
         (svex-env-lookup logmask))
   :do-not-induct t))))

(defthmd s14-real-next-iteration-mask-follows-once-the-divider-zero-flag-is-defined
 (let ((next (s14-public-native-high prior rst rx)))
  (implies (and (bitp rst) (bitp rx)
                (s14-cursor-slow-control-inputs-known (s14-public-native-base rst rx prior))
                (integerp (svex-eval (s14-public-previous-term *s14-divider-zero-row*) next)))
     (s14-slow-extra-registers-known next)))
 :hints (("Goal"
  :use (s14-real-next-nonexp-status-and-iteration-counts-stay-known
        (:instance s14-known-one-bit-divide-by-zero-word-justifies-its-native-mask
                   (env (s14-public-native-high prior rst rx))))
  :in-theory (union-theories '(s14-slow-extra-registers-known svex-env-check-boolmasks
               (:e s14-public-register-key) (:e svar-p) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
