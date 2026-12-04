(in-package "SV")
(include-book "native-public-receiver" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (defthm s14-rx-lookup-of-native-binding
 (equal (svex-env-lookup key (cons (cons name word) env))
        (if (and (svar-p name) (equal (svar-fix key) name))
            (4vec-fix word)
          (svex-env-lookup key env)))
 :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local (defthm s14-rx-limited-register-bit-mask
 (implies (and (natp width) (integerp (4vec-concat width value 0)))
    (4vec-boolmaskp value (logmask width)))
 :hints (("Goal" :in-theory
  (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
        bitops::logand-with-bitmask bitops::bitmaskp-of-logmask bitops::integer-length-of-logmask
        bitops::loghead-of-logxor bitops::logxor-of-self)
       (logmask))))))

(defthmd s14-rx-eval-register-view-word
 (implies (member-equal (caddr row) '(1 2 3 8))
    (equal (svex-eval (s14-public-previous-term row) env)
           (4vec-concat (caddr row)
                (svex-env-lookup (s14-public-register-key (cadr row)) env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-previous-term s14-public-limit-term
                           member-equal svex-eval svexlist-eval svex-apply))))

(local (defthm s14-rx-known-field-implies-mask-on-the-full-native-word
 (implies (and (member-equal (caddr row) '(1 2 3 8))
               (integerp (svex-eval (s14-public-previous-term row) env)))
   (4vec-boolmaskp (svex-env-lookup (s14-public-register-key (cadr row)) env)
                   (+ -1 (ash 1 (caddr row)))))
 :hints (("Goal" :use (s14-rx-eval-register-view-word
           (:instance s14-rx-limited-register-bit-mask
                (width (caddr row))
                (value (svex-env-lookup (s14-public-register-key (cadr row)) env))))
    :in-theory (e/d (member-equal)
                    (s14-public-previous-term s14-public-register-key 4vec-boolmaskp
                     4vec-concat s14-rx-eval-register-view-word))
    :do-not-induct t))))

(defun s14-rx-view-widths-p (rows)
 (if (endp rows) t
   (and (member-equal (caddar rows) '(1 2 3 8)) (s14-rx-view-widths-p (cdr rows)))))

(defthmd s14-public-rx-view-implies-register-masks-check
 (implies (and (s14-rx-view-widths-p rows)
               (integer-listp (s14-public-read-fields rows env)))
   (svex-env-check-boolmasks (s14-public-width-masks rows) env))
 :hints (("Goal" :induct (s14-public-read-fields rows env)
          :in-theory (e/d (s14-rx-view-widths-p s14-public-read-fields s14-public-width-masks
                           svex-env-check-boolmasks integer-listp member-equal)
                          (s14-public-previous-term s14-public-register-key svex-eval
                           s14-rx-eval-register-view-word)))
      ("Subgoal *1/2" :use
       ((:instance s14-rx-known-field-implies-mask-on-the-full-native-word (row (car rows)))))))

(defthmd s14-fitted-receiver-view-ignores-public-pins-and-static-params
 (equal (s14-fitted-receiver-view (s14-public-native-base rst rx prior))
        (s14-fitted-receiver-view prior))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-receiver-view s14-public-read-fields
                   s14-rx-eval-register-view-word s14-public-native-base s14-public-base-env
                   s14-rx-lookup-of-native-binding svex-env-lookup-of-append
                   (:e s14-public-register-key) (:e svar-fix) (:e svar-p) (:e equal)
                   (:e s14-machine-tables) (:e svex-env-boundp) (:e car) (:e cdr)
                   member-equal (:e member-equal) car-cons cdr-cons endp)
                   (theory 'minimal-theory)))))

(local (defthmd s14-rx-view-has-eight-width-limited-words
 (implies (s14-rxp (s14-fitted-receiver-view env))
   (integer-listp (s14-fitted-receiver-view env)))
 :hints (("Goal" :in-theory (enable s14-rxp s14-rx-widths s14-canonical-rx)))))

(local (defthmd s14-rx-typed-view-makes-base-register-projections-integers
 (implies (s14-rxp (s14-fitted-receiver-view prior))
    (integer-listp (s14-public-read-fields *s14-public-rx-fields*
                        (s14-public-native-base rst rx prior))))
 :hints (("Goal"
   :use ((:instance s14-rx-view-has-eight-width-limited-words (env prior))
         s14-fitted-receiver-view-ignores-public-pins-and-static-params)
   :in-theory (union-theories '(s14-fitted-receiver-view) (theory 'minimal-theory))))))

(defthmd s14-fitted-receiver-view-justifies-field-masks
 (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior)))
   (s14-fitted-receiver-known prior rst rx))
 :hints (("Goal"
      :use ((:instance svex-env-check-boolmasks-correct
               (boolmasks *s14-receiver-state-masks*) (env (s14-public-native-base rst rx prior)))
            (:instance s14-public-rx-view-implies-register-masks-check (rows *s14-public-rx-fields*)
               (env (s14-public-native-base rst rx prior)))
            s14-rx-typed-view-makes-base-register-projections-integers)
      :in-theory (union-theories '(s14-fitted-receiver-known
                   svex-env-check-boolmasks 4vec-boolmaskp s14-public-native-base s14-public-base-env
                   s14-rx-lookup-of-native-binding s14-public-width-masks (:e s14-rx-view-widths-p)
                   (:e svar-fix) (:e svar-p) (:e equal) bitp 4vec-fix 4vec-p
                   (:e svar-boolmasks-p) (:e s14-public-register-key) (:e ash) (:e binary-+)
                   (:e 4vec->upper) (:e 4vec->lower) (:e logand) (:e logxor)
                   acons car-cons cdr-cons endp)
                   (theory 'minimal-theory)))))

(defund s14-native-rx-history (samples prior)
 (if (endp samples) nil
  (b* (((mv next & &) (s14-native-observed-rise prior (car samples)))
        (current (s14-rx-decode (s14-fitted-receiver-view next))))
   (cons current (s14-native-rx-history (cdr samples) next)))))

(defthmd s14-native-rx-clock-preserves-typing-and-emits-reference-state
 (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior)))
   (let* ((before (s14-fitted-receiver-view prior))
          (after (s14-fitted-receiver-view (s14-public-native-high prior rst rx))))
    (and (s14-rxp after)
         (equal (s14-rx-decode after)
                (if (equal rst 0) (acl2::tp-rx-reset)
                  (acl2::tp-rx rx (s14-rx-decode before)))))))
 :hints (("Goal"
    :use (s14-fitted-receiver-view-justifies-field-masks
          s14-fitted-receiver-matches-every-source-field-on-one-clock
          (:instance s14-rx-step-correspondence (s (s14-fitted-receiver-view prior)) (pin rx) (reset rst)))
    :in-theory (union-theories '(s14-fitted-receiver-view-ignores-public-pins-and-static-params)
                               (theory 'minimal-theory)))))

(local (defthmd s14-public-native-high-is-the-next-sampled-state
 (equal (s14-public-native-high prior (car pins) (cadr pins))
        (mv-nth 0 (s14-native-observed-rise prior pins)))
 :hints (("Goal"
    :in-theory (union-theories '(s14-public-native-high s14-native-observed-rise
                                  mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
                               (theory 'minimal-theory))))))

(defthmd s14-native-rx-history-refines-arbitrary-sampled-bits
 (implies (and (acl2::tp-pins-p samples) (s14-rxp (s14-fitted-receiver-view prior)))
  (equal (s14-native-rx-history samples prior)
         (s14-m1-rx-history samples (s14-rx-decode (s14-fitted-receiver-view prior)))))
 :hints (("Goal"
   :induct (s14-native-rx-history samples prior)
   :in-theory (union-theories '(s14-native-rx-history s14-m1-rx-history
                 acl2::tp-pins-p s14-native-phase-has-output-triple mv-nth (:e mv-nth) (:e zp)
                 true-listp len endp car-cons cdr-cons not)
                 (theory 'minimal-theory)))
  ("Subgoal *1/2"
   :use ((:instance s14-native-rx-clock-preserves-typing-and-emits-reference-state
            (rst (caar samples)) (rx (cadar samples)))
         (:instance s14-public-native-high-is-the-next-sampled-state (pins (car samples))))
   :in-theory (union-theories '(s14-native-rx-history s14-m1-rx-history
                  acl2::tp-pins-p s14-native-phase-has-output-triple
                  mv-nth (:e mv-nth) (:e zp) true-listp len endp car-cons cdr-cons not)
                  (theory 'minimal-theory)))))

(local (defthm s14-rx-zero-offset-slice-agrees-with-field-view
 (implies (and (natp width) (4vec-p word))
   (equal (4vec-part-select 0 width word) (4vec-concat width word 0)))
 :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                                  4vec-concat 2vec-p 4vec 4vec-p 4vec->upper 4vec->lower)
                  :do-not-induct t))))

(local (defthm s14-rx-state-lookup-is-a-native-vector
  (4vec-p (svex-env-lookup key env))))

(local (defthmd s14-receiver-view-is-the-first-reset-projection
 (equal (s14-fitted-receiver-view env)
        (take 8 (s14-select-native-state *s14-reset-public-physical-words* env)))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-receiver-view s14-public-read-fields
                    s14-rx-eval-register-view-word s14-select-native-state s14-native-state-slice
                    s14-rx-state-lookup-is-a-native-vector
                    s14-public-register-key s14-rx-zero-offset-slice-agrees-with-field-view
                    take (:e nth) (:e nfix) (:e natp) (:e binary-+) (:e zp)
                    member-equal (:e member-equal)
                    (:e car) (:e cdr) car-cons cdr-cons endp)
                    (theory 'minimal-theory))))))

(defthmd s14-native-rx-from-reset-is-the-reference-for-arbitrary-sampled-bits
 (implies (acl2::tp-pins-p samples)
   (equal (s14-native-rx-history samples (s14-reset-state-actual (s14-native-cold powerup) 1))
          (s14-m1-rx-history samples (acl2::tp-rx-reset))))
 :hints (("Goal"
   :use ((:instance s14-native-rx-history-refines-arbitrary-sampled-bits
                    (prior (s14-reset-state-actual (s14-native-cold powerup) 1)))
         (:instance s14-fitted-receiver-parser-and-transmitter-start-in-reset-state
                    (old (s14-native-cold powerup)) (rx 1))
         (:instance s14-receiver-view-is-the-first-reset-projection
                    (env (s14-reset-state-actual (s14-native-cold powerup) 1))))
   :in-theory (union-theories '((:e bitp) (:e take) (:e s14-rxp)
                    (:e s14-rx-decode) (:e acl2::tp-rx-reset))
                    (theory 'minimal-theory)))))
