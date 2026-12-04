; Normalize the physical token latch and cover exact fitted address-mask demands.
(in-package "SV")

(include-book "native-reached-rom-clock-prefix" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (make-event
   (b* ((lhs (s14-fetch-original-physical-token-term))
        (rhs (s14-embedding-token-low-term))
        (proof (s14-public-proof-for-difference
                 (s14-public-bit-difference lhs rhs) *s14-embedding-token-delay-mask*)))
     `(defthmd s14-rom-clock-token-cone-is-the-ten-bit-physical-latch
        (implies (svex-env-boolmasks-ok env *s14-embedding-token-delay-mask*)
          (equal (svex-eval (s14-fetch-original-physical-token-term) env)
                 (svex-eval (s14-embedding-token-low-term) env)))
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-fetch-original-physical-token-term))
                  (rhs (s14-embedding-token-low-term))
                  (masks *s14-embedding-token-delay-mask*) (proof ',proof)))
          :in-theory (union-theories '((:e s14-fetch-original-physical-token-term)
                 (:e s14-embedding-token-low-term) (:e s14-public-bit-difference)
                 (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
               (theory 'minimal-theory))
          :do-not-induct t))))))

(local
 (defthmd s14-rom-clock-token-pin-binding-lookup
   (equal (svex-env-lookup key (cons (cons pin value) rest))
          (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-rom-clock-sampled-pins-preserve-the-raw-token-latch
   (equal (svex-env-lookup *s14-embedding-token-delay-key* (s14-public-native-base 1 rx prior))
          (svex-env-lookup *s14-embedding-token-delay-key* prior))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-base s14-public-base-env
            s14-rom-clock-token-pin-binding-lookup svex-env-lookup-of-append
            (:e svar-fix) (:e equal) (:e s14-machine-tables) (:e car) (:e cdr)
            (:e svex-env-boundp) (:e svar-p))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-rom-clock-integer-low-bits-satisfy-the-raw-mask
   (implies (and (natp width) (integerp (4vec-concat width token 0)))
     (4vec-boolmaskp token (logmask width)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                  bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                  bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
                 (logmask))
     :do-not-induct t))))

(local
 (defthmd s14-rom-clock-token-limit-term-is-the-physical-latch
   (equal (svex-eval (s14-embedding-token-low-term) env)
          (4vec-concat 10 (svex-env-lookup *s14-embedding-token-delay-key* env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-embedding-token-low-term s14-public-limit-term
                      svex-eval svexlist-eval svex-apply)
                     (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(defthmd s14-reached-rom-clock-token-latch-supplies-the-address-cone-and-ten-bits
  (let ((base (s14-public-native-base 1 rx prior))
        (word (s14-scalar-actual-word :token t prior)))
    (implies (integerp word)
      (and (svex-env-boolmasks-ok base *s14-embedding-token-delay-mask*)
           (equal (svex-eval (s14-fetch-original-physical-token-term) base) word))))
  :hints (("Goal"
    :use ((:instance s14-rom-clock-token-cone-is-the-ten-bit-physical-latch
            (env (s14-public-native-base 1 rx prior)))
          (:instance svex-env-check-boolmasks-correct
            (env (s14-public-native-base 1 rx prior)) (boolmasks *s14-embedding-token-delay-mask*))
          (:instance s14-rom-clock-integer-low-bits-satisfy-the-raw-mask
            (width 10) (token (svex-env-lookup *s14-embedding-token-delay-key* prior))))
    :in-theory (union-theories '(s14-rom-clock-token-limit-term-is-the-physical-latch
          s14-rom-clock-sampled-pins-preserve-the-raw-token-latch
          s14-scalar-actual-word s14-scalar-native-part svex-env-check-boolmasks
          (:e s14-scalar-native-lane) (:e s14-public-register-key) (:e assoc-equal)
          (:e svar-p) (:e svar-boolmasks-p) (:e svex-var) (:e logmask) (:e natp)
          (:e len) (:e nth) (:e car) (:e cdr) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defconst *s14-rom-clock-available-masks*
   (append *s14-embedding-token-delay-mask* *s14-native-cursor-non-exp-mask*)))

(local
 (defthmd s14-rom-clock-checks-append-the-known-masks
   (equal (svex-env-check-boolmasks (append left right) env)
          (and (svex-env-check-boolmasks left env) (svex-env-check-boolmasks right env)))
   :hints (("Goal"
     :induct (len left)
     :in-theory (enable svex-env-check-boolmasks append)))))

(local
 (defthmd s14-rom-clock-known-cursor-and-token-supply-the-mask-union
   (b* ((base (s14-public-native-base 1 rx prior)))
     (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (integerp (s14-scalar-actual-word :token t prior)))
       (svex-env-boolmasks-ok base *s14-rom-clock-available-masks*)))
   :hints (("Goal"
     :use ((:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
           s14-reached-rom-clock-token-latch-supplies-the-address-cone-and-ten-bits
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
             (env (s14-public-native-base 1 rx prior))
             (needed *s14-embedding-token-delay-mask*) (supplied *s14-embedding-token-delay-mask*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
             (env (s14-public-native-base 1 rx prior))
             (needed *s14-native-cursor-non-exp-mask*) (supplied *s14-native-cursor-non-exp-mask*))
           (:instance svex-env-check-boolmasks-correct
             (env (s14-public-native-base 1 rx prior)) (boolmasks *s14-rom-clock-available-masks*))
           (:instance s14-rom-clock-checks-append-the-known-masks
             (left *s14-embedding-token-delay-mask*) (right *s14-native-cursor-non-exp-mask*)
             (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
           (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p) (:e bitp) (:e binary-append))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-rom-clock-mask-covered-p (mask)
   (and (svar-boolmasks-p mask)
        (s14-exp-mask-rows-covered-p mask *s14-rom-clock-available-masks*))))

(local
 (defun s14-rom-clock-weight-mask-range-covered-p (count)
   (or (zp count)
       (and (s14-rom-clock-mask-covered-p (s14-fetch-weight-observation-masks (1- count)))
            (s14-rom-clock-weight-mask-range-covered-p (1- count))))))

(local
 (defthmd s14-rom-clock-selected-weight-mask-is-covered-in-range
   (implies (and (natp count) (natp number) (< number count)
                 (s14-rom-clock-weight-mask-range-covered-p count))
     (s14-rom-clock-mask-covered-p (s14-fetch-weight-observation-masks number)))
   :hints (("Goal" :induct (s14-rom-clock-weight-mask-range-covered-p count)
     :in-theory (e/d (s14-rom-clock-weight-mask-range-covered-p natp)
                     (s14-rom-clock-mask-covered-p s14-fetch-weight-observation-masks)))
    ("Subgoal *1/2" :cases ((equal number (1- count)))))))

(local
 (defthmd s14-rom-clock-each-checked-rom-demand-is-covered
   (implies (or (eq bank :rotary) (and (eq bank :weights) (natp number) (< number 16)))
     (and (s14-rom-clock-mask-covered-p (s14-fetch-original-rom-address-masks bank))
          (if (eq bank :weights)
              (and (s14-rom-clock-mask-covered-p (s14-fetch-weight-low-address-masks))
                   (s14-rom-clock-mask-covered-p (s14-fetch-weight-observation-masks number)))
            (s14-rom-clock-mask-covered-p (s14-fetch-rotary-observation-masks)))))
   :hints (("Goal"
     :use ((:instance s14-rom-clock-selected-weight-mask-is-covered-in-range (count 16)))
     :in-theory (union-theories '((:e s14-rom-clock-weight-mask-range-covered-p)
           (:e s14-rom-clock-mask-covered-p)
           (:e s14-fetch-original-rom-address-masks) (:e s14-fetch-weight-low-address-masks)
           (:e s14-fetch-rotary-observation-masks) (:e natp) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-rom-clock-supplies-the-physical-address-masks
  (b* ((base (s14-public-native-base 1 rx prior)))
    (implies (and (or (eq bank :rotary) (and (eq bank :weights) (natp number) (< number 16)))
                  (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (integerp (s14-scalar-actual-word :token t prior)))
      (and (svex-env-boolmasks-ok base (s14-fetch-original-rom-address-masks bank))
           (if (eq bank :weights)
               (and (svex-env-boolmasks-ok base (s14-fetch-weight-low-address-masks))
                    (svex-env-boolmasks-ok base (s14-fetch-weight-observation-masks number)))
             (svex-env-boolmasks-ok base (s14-fetch-rotary-observation-masks))))))
  :hints (("Goal"
    :use (s14-rom-clock-known-cursor-and-token-supply-the-mask-union
          s14-rom-clock-each-checked-rom-demand-is-covered
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
            (needed (s14-fetch-original-rom-address-masks bank)) (supplied *s14-rom-clock-available-masks*)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
            (needed (s14-fetch-weight-low-address-masks)) (supplied *s14-rom-clock-available-masks*)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
            (needed (s14-fetch-weight-observation-masks number)) (supplied *s14-rom-clock-available-masks*)
            (env (s14-public-native-base 1 rx prior)))
          (:instance s14-exp-covered-mask-rows-supply-a-known-environment
            (needed (s14-fetch-rotary-observation-masks)) (supplied *s14-rom-clock-available-masks*)
            (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-rom-clock-mask-covered-p (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
