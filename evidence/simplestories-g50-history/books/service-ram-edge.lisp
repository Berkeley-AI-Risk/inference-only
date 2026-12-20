(in-package "SV")

(include-book "step-reachability-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-last-write-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-count-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The RAM block is outside the asynchronous reset logic. A write may
; physically install a word while the visible tape is being erased.
(defund fq684-ram-erase (reset-low reset-rise reset-after clear-low)
  (or (equal reset-low 0) (equal reset-rise 0) (equal reset-after 0)
      (equal clear-low 1)))

(defund fq684-ram-extend (fail owner extra-row append generated)
  (and (equal fail 0)
       (or (and (equal append 1) (equal owner 0))
           (and (equal generated 1) (equal extra-row 0)))))

(defund fq684-ram-commands (phase fail locked upstream child matching append-valid step-valid
                           clear-low complete winner count append generated)
  (and (equal append
              (if (and (equal phase 0) (equal fail 0) (equal locked 1)
                       (equal upstream 0) (equal child 0) (equal matching 1)
                       (equal append-valid 1) (equal step-valid 0) (equal clear-low 0)
                       (< count 2048))
                  1 0))
       (equal generated
              (if (and (equal phase 21) (equal complete 1) (< winner 4019) (< count 2049))
                  1 0))))

(defund fq684-ram-ports (phase owner fail locked upstream child matching append-valid step-valid
                        reset-low reset-rise reset-after clear-low extra-row complete winner
                        count append generated next-count)
  (and (fq684-ram-commands phase fail locked upstream child matching append-valid step-valid
                          clear-low complete winner count append generated)
       (or (equal append 0) (and (equal append 1) (< count 2048) (equal generated 0)))
       (or (equal generated 0)
           (and (equal generated 1) (equal phase 21) (equal complete 1)
                (< count 2049) (< winner 4019)))
       (equal next-count
              (cond ((fq684-ram-erase reset-low reset-rise reset-after clear-low) 0)
                    ((fq684-ram-extend fail owner extra-row append generated) (+ 1 count))
                    (t count)))))

; The write enable uses the winner on completion, including the extra-row
; fault case. Outside that branch the bus need not be defined.
(defmacro fq684-ram-prove-case (active algebra event)
  `(progn
    (make-event
     '(def-svtv-generalized-thm ,algebra
        :svtv fq468-shell-tape-count-ports :svtv-spec fq468-shell-tape-count-spec
        :input-vars () :spec-override-vars ()
        :override-vars (phase owner fail locked upstream child matching append-valid step-valid
                        reset-low reset-rise reset-after clear-low extra-row complete count
                        ,@(and active '(winner)))
        :unsigned-byte-hyps t :output-vars (append generated next-count)
        :hyp ,(if active '(and (equal phase 21) (equal complete 1))
                        '(not (and (equal phase 21) (equal complete 1))))
        :concl (fq684-ram-ports phase owner fail locked upstream child matching append-valid step-valid
                                 reset-low reset-rise reset-after clear-low extra-row complete
                                 ,(if active 'winner 0) count append generated next-count)
        :lemma-args (:rule-classes nil) :rule-classes nil))
    (make-event
     '(def-svtv-to-fsm-thm ,event
        :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq684-ram-ports fq684-ram-erase fq684-ram-extend fq684-ram-commands))
 (fq684-ram-prove-case t fq684-ram-completion-algebra fq684-ram-g50-completion-equations)
 (fq684-ram-prove-case nil fq684-ram-ordinary-algebra fq684-ram-g50-ordinary-equations))

(defund fq684-ram-clock-p (k envs outs)
  (and (fq676-clock-p k envs outs)
       (implies (equal (fq468-tape-pin 'append-seen k outs) 1)
                (unsigned-byte-p 12 (fq468-tape-pin 'token-seen k outs)))
       (implies (and (equal (fq676-pin 'phase-seen k outs) 21)
                     (equal (fq676-pin 'complete-seen k outs) 1))
                (unsigned-byte-p 12 (fq676-pin 'winner-seen k outs)))))

(defund fq684-ram-port-equations-p (k outs)
  (let ((phase (fq676-pin 'phase-seen k outs))
        (complete (fq676-pin 'complete-seen k outs)))
    (fq684-ram-ports
     phase (fq676-pin 'owner-seen k outs) (fq676-pin 'fail-seen k outs)
     (fq676-pin 'locked-seen k outs) (fq676-pin 'upstream-seen k outs)
     (fq676-pin 'child-seen k outs) (fq676-pin 'matching-seen k outs)
     (fq676-pin 'append-valid-seen k outs) (fq676-pin 'step-valid-seen k outs)
     (fq676-pin 'reset-low-seen k outs) (fq676-pin 'reset-rise-seen (+ 1 k) outs)
     (fq676-pin 'reset-after-seen (+ 2 k) outs) (fq676-pin 'clear-low-seen k outs)
     (fq676-pin 'extra-row-seen k outs) complete
     (if (and (equal phase 21) (equal complete 1)) (fq676-pin 'winner-seen k outs) 0)
     (fq676-pin 'tape-seen k outs) (fq468-tape-pin 'append-seen k outs)
     (fq468-head-tape-pin 'commit-seen k outs) (fq676-pin 'tape-seen (+ 2 k) outs))))

(local
 (defthm fq684-ram-reached-registers
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'fail-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

(defthm fq684-ram-g50-actual-write-enables-and-count
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq684-ram-clock-p k envs outs) (fq676-reached-p k outs))
             (fq684-ram-port-equations-p k outs)))
  :hints (("Goal"
           :use ((:instance fq684-ram-reached-registers (outs (fq468-outputs envs initst)))
                 (:instance fq684-ram-g50-completion-equations
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq684-ram-g50-ordinary-equations
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq684-ram-port-equations-p fq684-ram-clock-p fq676-clock-p
                            fq676-contacts-defined-p fq676-pin fq468-clock fq468-outputs
                            fq468-tape-pin fq468-head-tape-pin
                            (:e fq676-step-ports-fsm-output-map) (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-head-tape-edge-fsm-output-map) (:e fq468-shell-tape-count-spec)
                            (:e fq676-step-ports-fsm-constraints))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
