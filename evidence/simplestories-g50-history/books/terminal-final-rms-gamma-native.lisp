(in-package "SV")

(include-book "terminal-final-rms-gamma-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-g50-final-rms-ingress-pin (pin k outs)
  (lhs-eval-zx (cadr (hons-get pin (fq468-final-rms-input-edge-fsm-output-map))) (nth k outs)))

(defund fq468-g50-final-rms-gamma-pin (pin k outs)
  (lhs-eval-zx (cadr (hons-get pin (fq468-terminal-final-rms-gamma-port-fsm-output-map))) (nth k outs)))

(defund fq468-g50-final-rms-gamma-memory-at (k envs)
  (lhs-eval-zx '((113152 :var ("u_machine" "u_machine" "u_token_shell"
                              "u_final_rmsnorm" "u_norm_rom" . "norm_rom") . 0))
               (nth k envs)))

(local
 (defthm fq468-final-rms-gamma-port-shares-the-controller-address
   (and (equal (fq468-g50-final-rms-gamma-pin 'read-seen k outs)
               (fq468-g50-final-rms-ingress-pin 'rom-read k outs))
        (equal (fq468-g50-final-rms-gamma-pin 'addr-seen k outs)
               (fq468-g50-final-rms-ingress-pin 'rom-address k outs)))
   :hints (("Goal" :in-theory (enable fq468-g50-final-rms-gamma-pin fq468-g50-final-rms-ingress-pin)))
   :rule-classes nil))

(local
 (fgl::def-fgl-thm fq468-final-rms-address-retains-the-exact-lane
   (implies (unsigned-byte-p 8 row)
            (and (unsigned-byte-p 12 (+ 3072 row))
                 (<= 3072 (+ 3072 row))
                 (< (+ 3072 row) 3328)
                 (equal (loghead 8 (+ 3072 row)) row)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-lane-read-latches-the-modeled-detached-gamma
  (let* ((outs (fq468-outputs envs initst))
         (lane (fq468-g50-final-rms-ingress-pin 'lane-seen k outs))
         (coefficient (fq468-g50-final-rms-gamma-pin 'coefficient (+ 2 k) outs))
         (meta (acl2::fq468-final-rms-metadata image)))
    (implies (and (fq468-clock (fq468-terminal-final-rms-gamma-port-fsm-constraints) k envs outs)
                  (lhprobe-constraintlist-overridemux-eval
                   (fq468-final-rms-input-edge-fsm-constraints)
                   (nthcdr k envs) (nthcdr k outs))
                  (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                  (equal (fq468-g50-final-rms-ingress-pin 'phase-seen k outs) 8)
                  (equal (fq468-g50-final-rms-ingress-pin 'sel-seen k outs) 12)
                  (unsigned-byte-p 8 lane)
                  (equal (fq468-g50-final-rms-gamma-memory-at k envs) *fq468-rms-gamma-memory*)
                  (equal (acl2::fq468-final-rms-gamma image) *fq468-model-final-rms-gamma*)
                  (equal meta *fq468-model-final-rms-metadata*))
             (and (equal coefficient
                         (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
                  (not (equal coefficient 512))
                  (equal (fq468-g50-final-rms-gamma-pin 'multiplier (+ 2 k) outs)
                         (acl2::ssv-meta-multiplier meta 0))
                  (equal (fq468-g50-final-rms-gamma-pin 'exponent (+ 2 k) outs)
                         (acl2::ssv-bits meta 0 8)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-lane-read-selects-the-detached-gamma-row (base-cycle k))
                 (:instance fq468-g50-final-rms-gamma-registers-capture-the-pinned-rom-word
                            (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-final-rms-gamma-port-shares-the-controller-address
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-address-retains-the-exact-lane
                            (row (fq468-g50-final-rms-ingress-pin 'lane-seen k (fq468-outputs envs initst))))
                 (:instance fq468-pinned-final-rms-gamma-matches-the-released-model-and-fits-the-lane
                            (row (fq468-g50-final-rms-ingress-pin 'lane-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-outputs fq468-clock fq468-g50-final-rms-ingress-pin
                            fq468-g50-final-rms-gamma-pin fq468-g50-final-rms-gamma-memory-at)
                           (fsm-eval g50-candidate-board-fsm loghead logtail lhs-eval-zx
                            fq468-final-rms-pinned-gamma-word acl2::fq468-final-rms-gamma
                            acl2::fq468-final-rms-metadata acl2::ssv-bits acl2::ssv-meta-multiplier
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar nth nthcdr take))
           :do-not-induct t))
  :rule-classes nil)
