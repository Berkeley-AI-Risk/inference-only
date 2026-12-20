(in-package "SV")

(include-book "final-rms-square-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-input-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-capture-keeps-input-exponent-algebra
     :svtv frsa-edge :svtv-spec frsa-spec
     :input-vars () :spec-override-vars () :override-vars (exponent)
     :override-var-bindings ((rms-reset 1) (rise-reset 1) (after-reset 1)
                              (clear 0) (rise-clear 0) (phase 1))
     :unsigned-byte-hyps t :output-vars (next-exponent)
     :concl (equal next-exponent exponent)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-child-keeps-its-exponent-at-a-capture-clock
     :svtv-spec-thmname fq468-final-rms-capture-keeps-input-exponent-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-g50-final-rms-scale-clock (k envs outs)
  (and (fq468-clock (frsa-edge-fsm-constraints) k envs outs)
       (equal (frst-pin 'rms-reset-seen k outs) 1)
       (equal (frst-pin 'rise-reset-seen (+ 1 k) outs) 1)
       (equal (frst-pin 'after-reset-seen (+ 2 k) outs) 1)
       (equal (frst-pin 'clear-seen k outs) 0)
       (equal (frst-pin 'rise-clear-seen (+ 1 k) outs) 0)))

(defun fq468-g50-final-rms-scale-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-final-rms-scale-clock k envs outs)
         (fq468-g50-final-rms-scale-clock (+ 2 k) envs outs)
         (fq468-g50-final-rms-scale-window (1- n) (+ 4 k) envs outs))))

(local
 (defthm fq468-final-rms-input-and-square-views-observe-the-child-scale
   (let ((edge (fq468-final-rms-input-edge-fsm-output-map)))
     (and (equal (frst-pin 'phase-seen k outs)
                 (fq468-projection-tile-pin 'phase-seen edge k outs))
          (equal (frst-pin 'exponent-seen k outs)
                 (fq468-projection-tile-pin 'next-exponent edge k outs))))
   :hints (("Goal" :in-theory (e/d (frst-pin fq468-projection-tile-pin) (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-even-one-capture-clock-carries-the-exponent
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-g50-final-rms-scale-clock k envs outs)
                   (equal (frst-pin 'phase-seen k outs) 1)
                   (unsigned-byte-p 8 (frst-pin 'exponent-seen k outs)))
              (equal (frst-pin 'exponent-seen (+ 2 k) outs)
                     (frst-pin 'exponent-seen k outs))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-child-keeps-its-exponent-at-a-capture-clock
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-outputs fq468-g50-final-rms-scale-clock fq468-clock frst-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-start-opens-capture-with-the-layer-five-exponent
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs)))
    (implies (and (fq468-g50-final-rms-input-live k envs outs)
                  (equal (fq468-projection-tile-pin 'shell-seen edge k outs) 11)
                  (equal (fq468-projection-tile-pin 'phase-seen edge k outs) 0)
                  (equal (fq468-projection-tile-pin 'hidden-seen edge k outs) 1)
                  (equal (fq468-projection-tile-pin 'elapsed-seen edge k outs) 0)
                  (unsigned-byte-p 8 exponent) (signed-byte-p 6 (logext 8 exponent)))
             (and (fq468-g50-final-rms-input-position 0 nil (+ 2 k) outs)
                  (equal (frst-pin 'exponent-seen (+ 2 k) outs) exponent))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-start-accepts-layer-five-with-selector-twelve
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-final-rms-input-and-square-views-observe-the-child-scale
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-input-live fq468-g50-final-rms-input-position
                            frst-pin fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            logext lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-read-and-send-keep-the-start-exponent
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (unsigned-byte-p 8 row) (unsigned-byte-p 8 exponent)
                   (fq468-g50-final-rms-input-position row nil k outs)
                   (fq468-g50-final-rms-input-pair-clocks k envs outs)
                   (fq468-g50-final-rms-scale-clock k envs outs)
                   (fq468-g50-final-rms-scale-clock (+ 2 k) envs outs)
                   (equal (frst-pin 'exponent-seen k outs) exponent))
              (equal (frst-pin 'exponent-seen (+ 4 k) outs) exponent)))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-read-holds-the-child-ingress-cursor
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-rms-input-and-square-views-observe-the-child-scale
                             (outs (fq468-outputs envs initst)))
                  (:instance fq468-final-rms-input-and-square-views-observe-the-child-scale
                             (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                  fq468-final-rms-even-one-capture-clock-carries-the-exponent
                  (:instance fq468-final-rms-even-one-capture-clock-carries-the-exponent (k (+ 2 k))))
            :in-theory (e/d (fq468-outputs fq468-g50-final-rms-input-pair-clocks
                             fq468-g50-final-rms-input-live fq468-g50-final-rms-input-position
                             frst-pin fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                             fq468-g50-final-rms-scale-clock fq468-g50-final-rms-relay-clock
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-final-rms-scale-induct (n row k)
   (if (zp n)
       (list row k)
     (fq468-final-rms-scale-induct (1- n) (+ 1 row) (+ 4 k)))))

(defthm fq468-g50-final-rms-input-window-retains-the-start-exponent
  (let* ((outs (fq468-outputs envs initst))
         (end (+ k (* 4 n))))
    (implies (and (natp n) (natp row) (natp k) (<= (+ row n) 256)
                  (unsigned-byte-p 8 exponent)
                  (equal (frst-pin 'exponent-seen k outs) exponent)
                  (fq468-g50-final-rms-input-position row nil k outs)
                  (fq468-g50-final-rms-input-window n k envs outs)
                  (fq468-g50-final-rms-scale-window n k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs))
             (equal (frst-pin 'exponent-seen end outs) exponent)))
  :hints (("Goal"
           :induct (fq468-final-rms-scale-induct n row k)
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-outputs frst-pin
                               fq468-g50-final-rms-input-position fq468-g50-final-rms-input-pair-clocks
                               fq468-g50-final-rms-scale-clock fq468-g50-layer-five-resident-frame)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-final-rms-read-and-send-keep-the-start-exponent
                 fq468-g50-final-rms-input-pair-captures-the-owned-layer-five-row)
           :in-theory (e/d (fq468-outputs unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm))
           :do-not-induct t))
  :rule-classes nil)
