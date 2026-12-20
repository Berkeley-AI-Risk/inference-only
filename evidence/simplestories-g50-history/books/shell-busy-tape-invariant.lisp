(in-package "SV")

(include-book "shell-tape-visible-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))

; The replay, final RMS, and head pipeline phases occupy states 1 through 20.
; The public append transfer is restricted to IDLE (0), and the generated
; commit can only fire in HEAD_TERMINALS (21).
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq565-shell-pipeline-phase-closes-the-two-tape-write-ports
     :svtv fq468-shell-tape-count-ports :svtv-spec fq468-shell-tape-count-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase owner fail locked upstream child lock-fault watchdog public-fault private-fault
                    matching append-valid step-valid extra-row complete winner count)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0))
     :lemma-args (:rule-classes nil) :rule-classes nil
     :unsigned-byte-hyps t :output-vars (append generated next-count)
     :hyp (and (<= 1 phase) (<= phase 20))
     :concl (and (equal append 0) (equal generated 0)
                 (equal next-count count))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-shell-pipeline-phase-closes-the-two-tape-write-ports
     :svtv-spec-thmname fq565-shell-pipeline-phase-closes-the-two-tape-write-ports
     :eliminate-override-vars :all :rule-classes nil)))

(defthm fq565-g50-the-live-shell-pipeline-holds-its-tape-count
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-shell-tape-count-pin 'phase-seen k outs))
         (count (fq468-shell-tape-count-pin 'count-seen k outs)))
    (implies (and (fq468-shell-live-tape-clock k envs outs)
                  (<= 1 phase) (<= phase 20))
             (and (equal (fq468-shell-tape-count-pin 'append k outs) 0)
                  (equal (fq468-shell-tape-count-pin 'generated k outs) 0)
                  (equal (fq468-shell-tape-count-pin 'count-seen (+ 2 k) outs) count))))
  :hints (("Goal"
           :use ((:instance fq565-g50-shell-pipeline-phase-closes-the-two-tape-write-ports
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-live-tape-clock fq468-shell-tape-count-pin fq468-clock fq468-outputs
                            (:e fq468-shell-tape-count-ports-fsm-output-map) (:e fq468-shell-tape-count-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq565-shell-live-pipeline-window (n k envs outs)
  (if (zp n)
      t
    (let ((phase (fq468-shell-tape-count-pin 'phase-seen k outs)))
      (and (fq468-shell-live-tape-clock k envs outs)
           (<= 1 phase) (<= phase 20)
           (fq565-shell-live-pipeline-window (1- n) (+ 2 k) envs outs)))))

(defthm fq565-g50-the-live-shell-pipeline-retains-the-entry-tape-count
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq565-shell-live-pipeline-window n k envs outs))
             (equal (fq468-shell-tape-count-pin 'count-seen (+ k (* 2 n)) outs)
                    (fq468-shell-tape-count-pin 'count-seen k outs))))
  :hints (("Goal"
           :induct (fq565-shell-live-pipeline-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-live-tape-clock
                               fq468-shell-tape-count-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq565-g50-the-live-shell-pipeline-holds-its-tape-count
           :do-not-induct t))
  :rule-classes nil)
