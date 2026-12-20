(in-package "SV")

(include-book "service-uart-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "service-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The last board reset edge has inputs 0,0,1. The child may stay in reset
; until the model lock and machine release logic allow it to run.
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq684-uart-boot-algebra
     :svtv fq676-step-ports :svtv-spec fq676-step-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((board-low 0) (board-rise 0) (board-after 1))
     :output-vars (next-phase next-tape next-committed)
     :concl (equal (list next-phase next-tape next-committed) '(0 0 0))
     :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-uart-g50-boot
     :svtv-spec-thmname fq684-uart-boot-algebra :eliminate-override-vars :all :rule-classes nil)))

(local
 (defthm fq684-uart-board-release
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq684-uart-reset-p k envs outs)
                   (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1))
              (and (equal (fq676-pin 'phase-seen (+ 2 k) outs) 0)
                   (equal (fq676-pin 'committed-seen (+ 2 k) outs) 0)
                   (equal (fq676-pin 'tape-seen (+ 2 k) outs) 0))))
   :hints (("Goal"
            :use ((:instance fq684-uart-g50-boot
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq684-uart-reset-p fq468-clock fq468-outputs fq676-pin
                             (:e fq684-uart-ports-fsm-constraints)
                             (:e fq676-step-ports-fsm-constraints)
                             (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-uart-starts-with-empty-shell
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq684-uart-history-p reset 0 k envs outs)
             (and (equal (fq676-pin 'phase-seen k outs) 0)
                  (equal (fq676-pin 'committed-seen k outs) 0)
                  (equal (fq676-pin 'tape-seen k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq684-uart-board-release (k reset)))
           :in-theory (e/d (fq684-uart-history-p fq684-uart-clock-p)
                           ((tau-system) fq468-outputs fq684-uart-window
                            fq468-clock unsigned-byte-p lhs-eval-zx nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-uart-empty-list
   (implies (and (true-listp tape) (equal (len tape) 0)) (equal tape nil))
   :hints (("Goal" :cases ((consp tape))
            :in-theory (enable len true-listp)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-g50-boot-tape-is-empty
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset 1)))
    (implies (and (fq684-ram-from-reset-p reset 1 k envs outs)
                  (fq684-uart-history-p (+ 2 reset) 0 k envs outs))
             (equal (fq684-tape reset 1 outs) nil)))
  :hints (("Goal"
           :use ((:instance fq684-uart-starts-with-empty-shell
                  (reset (+ 2 reset)) (k (fq684-time reset 1)))
                 (:instance fq684-ram-g50-every-visible-slot-matches-its-reset-history
                  (n 1) (end (fq684-time reset 1)) (slot 0))
                 (:instance fq684-tape-is-list (n 1) (outs (fq468-outputs envs initst)))
                 (:instance fq684-uart-empty-list (tape (fq684-tape reset 1 (fq468-outputs envs initst)))))
           :in-theory (e/d (fq684-tape) ((tau-system) fq468-outputs fq684-ram-run nth))
           :do-not-induct t))
  :rule-classes nil)
