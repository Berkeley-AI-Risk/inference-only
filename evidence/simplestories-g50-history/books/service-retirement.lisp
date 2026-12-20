(in-package "SV")

(include-book "service-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Count layer-five retirements without observing a replay position,
; committed counter, address, read enable or proposed replay schedule.
(defund fq684-retire (prior phase busy matched reset-low reset-rise reset-after clear-low)
  (cond ((fq684-ram-erase reset-low reset-rise reset-after clear-low) 0)
        ((and (equal phase 10) (equal busy 0) (equal matched 1)) (+ 1 prior))
        (t prior)))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq676-shell-invariant fq684-live fq684-cursor
                               fq684-retire fq684-ram-erase))
 (make-event
  '(def-svtv-generalized-thm fq684-retire-algebra
     :svtv fq676-step-ports :svtv-spec fq676-step-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fail owner tape committed position layer-busy next-match
                     reset-low reset-rise reset-after clear-low)
     :unsigned-byte-hyps t :output-vars (next-committed)
     :hyp (and (fq676-shell-invariant phase fail owner tape committed position)
               (fq684-cursor phase fail tape committed position))
     :concl (equal next-committed
                   (fq684-retire committed phase layer-busy next-match
                                 reset-low reset-rise reset-after clear-low))
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-g50-retire-counter-equation
     :svtv-spec-thmname fq684-retire-algebra :eliminate-override-vars :all :rule-classes nil)))

(defund fq684-credit (prior k outs)
  (fq684-retire prior (fq676-pin 'phase-seen k outs)
                (fq676-pin 'layer-busy-seen k outs) (fq676-pin 'next-match-seen k outs)
                (fq676-pin 'reset-low-seen k outs) (fq676-pin 'reset-rise-seen (+ 1 k) outs)
                (fq676-pin 'reset-after-seen (+ 2 k) outs) (fq676-pin 'clear-low-seen k outs)))

(defun fq684-retired (reset n outs)
  (if (zp n) 0
    (fq684-credit (fq684-retired reset (1- n) outs)
                  (fq684-time reset (1- n)) outs)))


(local
 (defthm fq684-register-widths
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'fail-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'committed-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'position-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

(defthm fq684-g50-one-clock-counts-retirement
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq676-reached-p k outs) (fq684-cursor-at k outs)
                  (fq676-clock-p k envs outs))
             (equal (fq676-pin 'committed-seen (+ 2 k) outs)
                    (fq684-credit (fq676-pin 'committed-seen k outs) k outs))))
  :hints (("Goal"
           :use ((:instance fq684-register-widths (outs (fq468-outputs envs initst)))
                 (:instance fq684-g50-retire-counter-equation
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq684-credit fq684-cursor-at fq676-reached-p fq676-clock-p
                            fq676-contacts-defined-p fq676-pin fq468-clock fq468-outputs
                            (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq684-retirement-step
   (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
     (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs)
                   (fq684-ram-clock-p k envs outs))
              (equal (fq676-pin 'committed-seen (+ 2 k) outs)
                     (fq684-credit (fq676-pin 'committed-seen k outs) k outs))))
   :hints (("Goal"
            :use (fq684-g50-transcript-through-every-prefix
                  (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                             (end (fq684-time reset n)) (slot 0))
                  (:instance fq684-g50-one-clock-counts-retirement (k (fq684-time reset n))))
            :in-theory (union-theories (theory 'minimal-theory)
                         '((:e natp) fq684-ram-clock-p fq684-tracked))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq684-previous-retirement-clock
   (implies (posp n)
            (equal (+ 2 (fq684-time reset (1- n))) (fq684-time reset n)))
   :hints (("Goal" :in-theory (enable fq684-time)))))

(defthm fq684-g50-committed-count-is-the-retirement-history
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (and (natp n) (fq684-ram-from-reset-p reset n k envs outs))
             (equal (fq676-pin 'committed-seen k outs) (fq684-retired reset n outs))))
  :hints (("Goal" :induct (fq684-clock-induct n)
           :in-theory (disable (tau-system) fq468-outputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq684-qualified-shorter-prefix (outs (fq468-outputs envs initst)))
                 (:instance fq684-retirement-step (n (1- n))))
           :expand (fq684-retired reset n (fq468-outputs envs initst))
           :do-not-induct t)
          ("Subgoal *1/1"
           :use ((:instance fq684-g50-reset-starts-idle (k reset)))
           :in-theory (e/d (fq684-ram-from-reset-p) ((tau-system) fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)
