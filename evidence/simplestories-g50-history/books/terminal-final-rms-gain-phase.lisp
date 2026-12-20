(in-package "SV")

(include-book "terminal-final-rms-raw-control" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  `(def-svtv-generalized-thm fq468-final-rms-gain-control-phase-algebra
     :svtv fq468-final-rms-raw-control :svtv-spec fq468-final-rms-raw-control-spec
     :input-vars () :spec-override-vars ()
     :override-vars (ticks resultready doneready)
     :override-var-bindings ((phase 11) ,@(fq468-final-rms-gain-controls))
     :unsigned-byte-hyps t :hyp (< ticks 1999999)
     :output-vars (child-input nextphase nextfault)
     :concl (and (equal child-input 0) (equal nextphase 12) (equal nextfault 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-gain-phase-advances-without-an-input-offer
     :svtv-spec-thmname fq468-final-rms-gain-control-phase-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-final-rms-live-gain-opens-the-scaling-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-final-rms-gain-clock k envs outs)
                  (equal (fq468-final-rms-gain-pin 'phase-seen k outs) 11))
             (equal (fq468-final-rms-raw-input-pin 'service-state-seen (+ 2 k) outs) 12)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-gain-phase-advances-without-an-input-offer
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-final-rms-gain-clock
                            fq468-final-rms-gain-pin fq468-final-rms-raw-input-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
