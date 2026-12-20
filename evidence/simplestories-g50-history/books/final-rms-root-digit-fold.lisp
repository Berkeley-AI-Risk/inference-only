(in-package "SV")

(include-book "final-rms-root-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The two recurrences agree whenever the three bounded registers fit.
(local (fgl::def-fgl-thm fqre-bounded-step-is-the-unbounded-digit-step
  (implies (and (unsigned-byte-p 46 shift) (unsigned-byte-p 44 remn)
                (unsigned-byte-p 22 partial))
           (let ((ideal (acl2::croot-push
                         (cons partial remn) (loghead 2 (logtail 44 shift)))))
             (equal (fqre-push (list shift remn partial))
                    (list (loghead 46 (ash shift 2)) (cdr ideal) (car ideal)))))
  :rule-classes nil))

(local (defun fqre-prefix-state (i x)
  (let* ((prefix (logtail (* 2 (- 23 i)) x))
         (exact (acl2::croot-fold i prefix)))
    (list (loghead 46 (ash x (* 2 i))) (cdr exact) (car exact)))))

(local (fgl::def-fgl-thm fqre-next-pair-comes-from-shift-register
  (implies (and (unsigned-byte-p 45 x) (unsigned-byte-p 5 i) (< i 23))
    (let* ((shift (loghead 46 (ash x (* 2 i))))
           (extended (logtail (* 2 (- 22 i)) x)))
      (and (equal (loghead 46 (ash shift 2)) (loghead 46 (ash x (* 2 (+ 1 i)))))
           (equal (loghead 2 (logtail 44 shift)) (loghead 2 extended))
           (equal (logtail 2 extended) (logtail (* 2 (- 23 i)) x)))))
  :rule-classes nil))

(local (defthm fqre-exact-digit-fits-the-next-prefix
  (implies (and (natp n) (unsigned-byte-p 2 digit)
                (unsigned-byte-p n (car pair))
                (unsigned-byte-p (* 2 n) (cdr pair)))
           (and (unsigned-byte-p (+ 1 n) (car (acl2::croot-push pair digit)))
                (unsigned-byte-p (+ 2 (* 2 n)) (cdr (acl2::croot-push pair digit)))))
  :hints (("Goal" :in-theory (enable acl2::croot-push unsigned-byte-p integer-range-p)
           :nonlinearp t))
  :rule-classes nil))

(local (defthm fqre-exact-prefix-widths
  (implies (natp n)
           (and (unsigned-byte-p n (car (acl2::croot-fold n x)))
                (unsigned-byte-p (* 2 n) (cdr (acl2::croot-fold n x)))))
  :hints (("Goal" :induct (acl2::croot-fold n x)
           :in-theory (e/d (acl2::croot-fold) (acl2::croot-push loghead logtail unsigned-byte-p)))
          ("Subgoal *1/2" :use ((:instance fqre-exact-digit-fits-the-next-prefix
                                  (n (- n 1)) (digit (loghead 2 x))
                                  (pair (acl2::croot-fold (- n 1) (logtail 2 x)))))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fqre-prefix-list-fits-the-bounded-step
  (implies (and (natp i) (< i 23))
           (and (unsigned-byte-p 5 i)
                (unsigned-byte-p 46 (nth 0 (fqre-prefix-state i x)))
                (unsigned-byte-p 44 (nth 1 (fqre-prefix-state i x)))
                (unsigned-byte-p 22 (nth 2 (fqre-prefix-state i x)))))
  :hints (("Goal" :use ((:instance fqre-exact-prefix-widths
                          (n i) (x (logtail (* 2 (- 23 i)) x)))
                        (:instance bitops::unsigned-byte-p-incr
                          (bitops::a (* 2 i)) (bitops::b 44)
                          (bitops::x (cdr (acl2::croot-fold i (logtail (* 2 (- 23 i)) x)))))
                        (:instance bitops::unsigned-byte-p-incr
                          (bitops::a i) (bitops::b 22)
                          (bitops::x (car (acl2::croot-fold i (logtail (* 2 (- 23 i)) x))))))
           :in-theory (e/d (fqre-prefix-state nth)
                           (acl2::croot-fold loghead logtail unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fqre-unbounded-fold-appends-one-digit
  (implies (natp i)
           (equal (acl2::croot-fold (+ 1 i) x)
                  (acl2::croot-push (acl2::croot-fold i (logtail 2 x))
                                    (loghead 2 x))))
  :hints (("Goal" :expand ((acl2::croot-fold (+ 1 i) x))
           :in-theory (disable acl2::croot-fold acl2::croot-push)))))

(local (defthm fqre-physical-step-extends-the-exact-prefix
  (implies (and (unsigned-byte-p 45 x) (natp i) (< i 23))
           (equal (fqre-push (fqre-prefix-state i x))
                  (fqre-prefix-state (+ 1 i) x)))
  :hints (("Goal" :use (fqre-prefix-list-fits-the-bounded-step
                        fqre-next-pair-comes-from-shift-register
                        (:instance fqre-bounded-step-is-the-unbounded-digit-step
                          (shift (nth 0 (fqre-prefix-state i x)))
                          (remn (nth 1 (fqre-prefix-state i x)))
                          (partial (nth 2 (fqre-prefix-state i x)))))
           :in-theory (e/d (fqre-prefix-state nth)
                           (fqre-push acl2::croot-push acl2::croot-fold
                            loghead logtail ash unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defun fqre-prefix-loop-induction (n i)
  (if (zp n) i (fqre-prefix-loop-induction (1- n) (+ 1 i)))))

(local (defthm fqre-remaining-steps-produce-the-final-exact-prefix
  (implies (and (natp n) (natp i) (equal (+ n i) 23) (unsigned-byte-p 45 x))
           (equal (fqre-run n (fqre-prefix-state i x)) (fqre-prefix-state 23 x)))
  :hints (("Goal" :induct (fqre-prefix-loop-induction n i)
           :in-theory (e/d (fqre-prefix-loop-induction fqre-run)
                           (fqre-prefix-state fqre-push unsigned-byte-p)))
          ("Subgoal *1/2" :use fqre-physical-step-extends-the-exact-prefix :do-not-induct t))
  :rule-classes nil))

(defthm fqre-23-digits-give-the-model-isqrt
  (implies (unsigned-byte-p 45 x)
           (equal (nth 2 (fqre-run 23 (list x 0 0))) (acl2::ssv-isqrt x)))
  :hints (("Goal" :use (acl2::croot-23-digits-is-model-root
                        (:instance fqre-remaining-steps-produce-the-final-exact-prefix
                          (n 23) (i 0))
                        (:instance bitops::unsigned-byte-p-incr
                          (bitops::a 45) (bitops::b 46)))
           :expand ((acl2::croot-fold 0 (logtail 46 x)))
           :in-theory (e/d (fqre-prefix-state nth)
                           (fqre-run fqre-push acl2::ssv-isqrt acl2::croot-fold
                            fqre-unbounded-fold-appends-one-digit loghead logtail
                            unsigned-byte-p bitops::unsigned-byte-p-incr))
           :do-not-induct t))
  :rule-classes nil)
