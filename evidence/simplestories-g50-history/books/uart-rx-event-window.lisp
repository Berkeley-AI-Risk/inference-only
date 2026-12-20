(in-package "SV")

(include-book "uart-rx-parser-gap" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-uart-rx-events-through (cut events)
  (if (endp events)
      nil
    (if (<= (caar events) cut)
        (cons (car events) (fq468-uart-rx-events-through cut (cdr events)))
      nil)))

(defun fq468-uart-rx-events-after (cut events)
  (if (endp events)
      nil
    (if (<= (caar events) cut)
        (fq468-uart-rx-events-after cut (cdr events))
      events)))

(local
 (defthm fq468-uart-rx-events-start-after-their-clock-origin
   (let ((events (fq468-uart-rx-observed-byte-events n k tick outs)))
     (implies (and (integerp cut) (integerp tick) (<= cut tick))
              (and (not (fq468-uart-rx-events-through cut events))
                   (equal (fq468-uart-rx-events-after cut events) events))))
   :hints (("Goal" :induct (fq468-uart-rx-observed-byte-events n k tick outs)
            :in-theory (disable (tau-system) fq468-uart-rx-state-at nth)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defun fq468-uart-rx-event-cut-induction (n left k tick)
   (if (or (zp n) (zp left))
       (+ k tick)
     (fq468-uart-rx-event-cut-induction (1- n) (1- left) (+ 2 k) (+ 1 tick)))))

(defthm fq468-g50-observed-uart-events-through-a-cut-match-the-shorter-sampled-window
  (implies (and (natp n) (natp left) (<= left n) (integerp tick))
           (equal (fq468-uart-rx-events-through (+ tick left)
                    (fq468-uart-rx-observed-byte-events n k tick outs))
                  (fq468-uart-rx-observed-byte-events left k tick outs)))
  :hints (("Goal" :induct (fq468-uart-rx-event-cut-induction n left k tick)
           :in-theory (disable (tau-system) fq468-uart-rx-state-at nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-uart-rx-events-start-after-their-clock-origin (cut tick)))))
  :rule-classes nil)

(defthm fq468-g50-observed-uart-events-after-a-cut-match-the-remaining-sampled-window
  (implies (and (natp n) (natp left) (<= left n) (acl2-numberp k) (integerp tick))
           (equal (fq468-uart-rx-events-after (+ tick left)
                    (fq468-uart-rx-observed-byte-events n k tick outs))
                  (fq468-uart-rx-observed-byte-events (- n left) (+ k (* 2 left)) (+ tick left) outs)))
  :hints (("Goal" :induct (fq468-uart-rx-event-cut-induction n left k tick)
           :in-theory (disable (tau-system) fq468-uart-rx-state-at nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-uart-rx-events-start-after-their-clock-origin (cut tick)))))
  :rule-classes nil)
