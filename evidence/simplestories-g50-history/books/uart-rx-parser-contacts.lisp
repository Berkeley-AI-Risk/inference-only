(in-package "SV")

(include-book "uart-rx-pad-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-request-prefix-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
  (and (equal (fq468-uart-request-prefix-pin 'valid-seen k outs) (nth 5 (fq468-uart-rx-state-at k outs)))
       (equal (fq468-uart-request-prefix-pin 'byte-seen k outs) (nth 4 (fq468-uart-rx-state-at k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-uart-request-prefix-pin fq468-uart-rx-pin fq468-uart-rx-state-at fq468-projection-tile-pin nth
                            (:e fq468-uart-request-prefix-ports-fsm-output-map)
                            (:e fq468-uart-rx-pad-ports-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons))))
  :rule-classes nil)

(local
 (defthm fq468-uart-observed-events-contain-no-time-at-or-before-the-start
   (implies (and (integerp tick) (integerp at) (<= at tick))
            (not (assoc-equal at (fq468-uart-rx-observed-byte-events n k tick outs))))
   :hints (("Goal" :induct (fq468-uart-rx-observed-byte-events n k tick outs)
            :in-theory (e/d (assoc-equal) ((tau-system) fq468-uart-rx-state-at nth))
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defun fq468-uart-event-offset-induction (n k tick offset)
   (if (or (zp n) (zp (1- offset)))
       (+ k tick)
     (fq468-uart-event-offset-induction (1- n) (+ 2 k) (+ 1 tick) (1- offset)))))

(defthm fq468-g50-an-observed-uart-byte-event-identifies-the-parser-clock
  (let ((clock (+ k (* 2 offset))))
    (implies (and (natp n) (natp k) (integerp tick) (posp offset) (<= offset n))
             (equal (assoc-equal (+ tick offset) (fq468-uart-rx-observed-byte-events n k tick outs))
                    (if (equal (nth 5 (fq468-uart-rx-state-at clock outs)) 1)
                        (cons (+ tick offset) (nth 4 (fq468-uart-rx-state-at clock outs)))
                      nil))))
  :hints (("Goal"
           :induct (fq468-uart-event-offset-induction n k tick offset)
           :in-theory (e/d (assoc-equal) ((tau-system) fq468-uart-rx-state-at nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-uart-observed-events-contain-no-time-at-or-before-the-start
                   (at (+ 1 tick)) (tick (+ 1 tick)) (n (1- n)) (k (+ 2 k))))))
  :rule-classes nil)

(defthm fq468-g50-the-observed-uart-byte-at-an-offset-is-the-one-the-parser-sees
  (let ((clock (+ k (* 2 offset))))
    (implies (and (natp n) (natp k) (integerp tick) (posp offset) (<= offset n)
                  (equal (assoc-equal (+ tick offset) (fq468-uart-rx-observed-byte-events n k tick outs))
                         (cons (+ tick offset) byte)))
             (and (equal (fq468-uart-request-prefix-pin 'valid-seen clock outs) 1)
                  (equal (fq468-uart-request-prefix-pin 'byte-seen clock outs) byte))))
  :hints (("Goal"
           :use (fq468-g50-an-observed-uart-byte-event-identifies-the-parser-clock
                 (:instance fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
                   (k (+ k (* 2 offset)))))
           :in-theory (union-theories (theory 'minimal-theory) '(acl2::car-cons acl2::cdr-cons))
           :do-not-induct t))
  :rule-classes nil)
