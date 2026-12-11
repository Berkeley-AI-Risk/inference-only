(in-package "ACL2")
(include-book "reference-core-correspondence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-cost/cursor-cost" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defund s03-reference-sample-schedule-clocks (plan)
  (+ (tp-plan-clocks plan) (* 4 512) 2 64 (* 2 512)))

; This is the configured fit03 reference's launch budget in terms of the
; number of positions left to process and the first uncached position.
(defund s03-public-fit03-request-clocks (cached count)
  (+ 265282 14480 (* 2656040 count) (* 12160 cached count) (* 6080 count (1- count))))

(local (defthm s03-a-greedy-plan-includes-at-least-two-terminal-blocks
  (<= 2 (len (tp-plan pos count)))
  :hints (("Goal" :induct (tp-plan pos count)
           :in-theory (e/d (tp-plan tp-head) (tp-position tp-rms))))
  :rule-classes :linear))

(local (defthmd s03-final-blocks-after-appending-a-position-are-unchanged
  (implies (<= 2 (len remaining))
    (equal (nthcdr (- (len (append body remaining)) 2) (append body remaining))
           (nthcdr (- (len remaining) 2) remaining)))
  :hints (("Goal" :induct (len body)
           :in-theory (enable nthcdr)))))

(local (defthmd s03-final-two-greedy-blocks-take-8208-clocks
  (equal (tp-plan-clocks (nthcdr (- (len (tp-plan pos count)) 2) (tp-plan pos count))) 8208)
  :hints (("Goal"
           :induct (tp-plan pos count)
           :in-theory (e/d (tp-plan) (tp-position tp-head tp-plan-clocks)))
          ("Subgoal *1/2"
           :use ((:instance s03-final-blocks-after-appending-a-position-are-unchanged
                            (body (tp-position pos)) (remaining (tp-plan (1+ pos) (1- count))))))
          ("Subgoal *1/1" :in-theory (enable tp-plan tp-head tp-rms tp-block tp-count tp-product
                                             tp-plan-clocks tp-body-clocks tp-slot)))))

(defthm stories260k-fit03-sampled-instruction-and-sampler-clocks-match-the-fitted-reference-countdown
  (let ((count (- (len tape) cached)))
    (implies (and (natp cached) (< cached (len tape)) (<= (len tape) *tp-context*))
      (equal (s03-reference-sample-schedule-clocks (ts-core-plan cached tape))
             (s03-public-fit03-request-clocks cached count))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-reference-step-uses-the-greedy-plan-up-to-its-selection-blocks
                            (start cached))
                 (:instance m5d-plan-clocks-append (a (ts-core-plan cached tape))
                            (b (s03-reference-greedy-tail cached tape)))
                 (:instance m5d-exact-clock-count-for-any-cached-start (pos cached) (count (- (len tape) cached)))
                 (:instance s03-final-two-greedy-blocks-take-8208-clocks
                            (pos cached) (count (- (len tape) cached))))
           :in-theory (e/d (s03-reference-sample-schedule-clocks s03-public-fit03-request-clocks
                            s03-reference-greedy-tail)
                           (tp-plan ts-core-plan tp-plan-clocks nthcdr m5d-exact-clock-count-for-any-cached-start
                            m5d-plan-clocks-append))))
  :rule-classes nil)
