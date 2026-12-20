(in-package "SV")

(include-book "uart-step-frame-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-append-frame-algebra
     :svtv fq468-uart-step-frame-ports :svtv-spec fq468-uart-step-frame-spec
     :input-vars (rst-low rst-rise rst-after) :spec-override-vars ()
     :override-vars (phase valid byte index crc unknown opcode token-low token-high active)
     :unsigned-byte-hyps t :output-vars (next-phase next-command shell-token shell-append shell-step)
     :hyp (and (equal rst-low 1) (equal rst-rise 1) (equal rst-after 1)
               (equal phase 0) (equal valid 1) (equal index 4) (equal unknown 0) (equal byte crc)
               (equal opcode 0) (unsigned-byte-p 4 token-high)
               (< (logapp 8 token-low token-high) 4019))
     :concl (and (equal next-phase 1) (equal next-command 0)
                 (equal shell-token (logapp 8 token-low token-high))
                 (equal shell-append active) (equal shell-step 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-crc-valid-uart-append-drives-the-exact-physical-shell-offer
     :svtv-spec-thmname fq468-uart-append-frame-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-uart-crc-valid-append-frame-clock (k low high envs outs)
  (let ((byte (fq468-uart-step-frame-pin 'byte-seen k outs)))
    (and (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) k envs outs)
         (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
         (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)
         (equal (fq468-uart-step-frame-pin 'phase-seen k outs) 0)
         (equal (fq468-uart-step-frame-pin 'valid-seen k outs) 1)
         (equal (fq468-uart-step-frame-pin 'index-seen k outs) 4)
         (equal (fq468-uart-step-frame-pin 'unknown-seen k outs) 0)
         (unsigned-byte-p 8 byte)
         (equal byte (fq468-uart-step-frame-pin 'crc-seen k outs))
         (equal (fq468-uart-step-frame-pin 'opcode-seen k outs) 0)
         (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
         (equal (fq468-uart-step-frame-pin 'token-low-seen k outs) low)
         (equal (fq468-uart-step-frame-pin 'token-high-seen k outs) high)
         (unsigned-byte-p 1 (fq468-uart-step-frame-pin 'active-seen (+ 2 k) outs)))))

(local
 (defthm fq468-uart-append-clock-probes-observe-the-shell-command
   (and (equal (fq468-uart-step-frame-pin 'shell-token k outs) (fq468-shell-prefix-pin 'token-seen k outs))
        (equal (fq468-uart-step-frame-pin 'shell-append k outs) (fq468-shell-prefix-pin 'append-seen k outs))
        (equal (fq468-uart-step-frame-pin 'shell-step k outs) (fq468-shell-prefix-pin 'step-seen k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq468-uart-step-frame-pin fq468-shell-prefix-pin
                             (:e fq468-uart-step-frame-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))))
   :rule-classes nil))

(defthm fq468-g50-uart-append-frame-offers-its-exact-payload-token-to-the-shell
  (let* ((outs (fq468-outputs envs initst))
         (offer (+ 2 k)))
    (implies (fq468-uart-crc-valid-append-frame-clock k low high envs outs)
             (and (equal (fq468-uart-step-frame-pin 'next-phase offer outs) 1)
                  (equal (fq468-uart-step-frame-pin 'next-command offer outs) 0)
                  (equal (fq468-shell-prefix-pin 'token-seen offer outs) (logapp 8 low high))
                  (equal (fq468-shell-prefix-pin 'append-seen offer outs)
                         (fq468-uart-step-frame-pin 'active-seen offer outs))
                  (equal (fq468-shell-prefix-pin 'step-seen offer outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-crc-valid-uart-append-drives-the-exact-physical-shell-offer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-uart-append-clock-probes-observe-the-shell-command
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-uart-crc-valid-append-frame-clock fq468-uart-step-frame-pin
                            fq468-clock fq468-outputs (:e fq468-uart-step-frame-ports-fsm-output-map)
                            (:e fq468-uart-step-frame-spec) unsigned-byte-p integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take logapp fq468-shell-prefix-pin
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
