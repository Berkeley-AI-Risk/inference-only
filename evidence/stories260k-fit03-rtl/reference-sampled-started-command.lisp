(in-package "ACL2")
(include-book "reference-sampled-step-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-greedy-program-always-contains-more-than-its-two-final-selection-blocks
  (< 2 (len (tp-plan pos remaining)))
  :hints (("Goal" :induct (tp-plan pos remaining)
           :in-theory (e/d (tp-plan tp-head len-of-append) (tp-rms tp-position))))))

(local (defthmd s03-the-sampled-plan-still-has-a-first-instruction-after-removing-greedy-selection
  (consp (ts-core-plan start tape))
  :hints (("Goal"
           :use ((:instance s03-the-greedy-program-always-contains-more-than-its-two-final-selection-blocks
                            (pos (nfix start)) (remaining (- (len tape) (nfix start)))))
           :in-theory (enable ts-core-plan butlast)
           :do-not-induct t))))

(local (defthmd s03-a-started-command-field-update-changes-only-the-designated-value
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-an-accepted-reference-step-sets-the-working-owner-and-opens-the-first-instruction
  (let ((next (mv-nth 0 (ts-cycle pin edge rom s)))
        (tape (tp-get :tape s)) (cached (tp-get :cached s)))
    (implies (and (equal (car pin) 1) (not (tp-get :tx s)) (not (tp-get :plan s)) (not (tp-get :phase s))
                  (consp tape) (<= (len tape) *tp-context*) (s03-sampled-reference-receives-step-p s))
      (and (consp (tp-get :plan next))
           (equal (tp-get :plan next) (ts-core-plan cached tape))
           (equal (tp-get :age next) 0) (equal (tp-get :index next) 0)
           (equal (tp-get :owner next) edge)
           (not (tp-get :partial next)) (equal (tp-get :wait next) 0)
           (equal (tp-get :seed next) (tp-get :seed s))
           (equal (tp-get :rng next) (tp-get :rng s))
           (equal (tp-get :tape next) tape) (equal (tp-get :cached next) cached)
           (not (tp-get :phase next)) (not (tp-get :tx next)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-idle-step-starts-the-cached-suffix-without-a-reply-or-commit
                            (pins pin) (sampled s))
                 (:instance s03-the-sampled-plan-still-has-a-first-instruction-after-removing-greedy-selection
                            (start (tp-get :cached s)) (tape (tp-get :tape s))))
           :in-theory (union-theories '(ts-update s03-a-started-command-field-update-changes-only-the-designated-value
                                        mv-nth car-cons cdr-cons (:e equal) (:e endp) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
