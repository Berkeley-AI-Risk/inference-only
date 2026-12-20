(in-package "SV")

(include-book "uart-bridge-control-pin-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-reset-release-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-modeled-step-transfer-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "pre-layer-shell-phase-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *fq565-uart-initial-pin-and-control*
  '((0 0 0 0 0 0 1 1) (0 0 0 0 0) (0 0 0 0 0)))

(defund fq565-uart-pin-and-control-reset-clock (k envs outs)
  (and (fq468-clock (fq468-uart-rx-pad-ports-fsm-constraints) k envs outs)
       (fq468-clock (fq468-uart-request-prefix-ports-fsm-constraints) k envs outs)
       (fq468-clock (fq565-uart-bridge-control-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 0)
       (unsigned-byte-p 1 (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)))))

(defthm fq565-g50-a-sampled-board-reset-establishes-the-joint-uart-model-state
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-pin-and-control-at (+ 2 k) outs)))
    (implies (fq565-uart-pin-and-control-reset-clock k envs outs)
             (and (equal snapshot *fq565-uart-initial-pin-and-control*)
                  (fq565-uart-pin-and-control-defined-p snapshot))))
  :hints (("Goal"
           :use ((:instance fq565-g50-uart-rx-starts-idle-with-reset-released-after-the-rise
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq565-g50-uart-request-is-empty-with-reset-released-after-the-rise
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq565-g50-board-reset-initializes-all-uart-bridge-control-registers
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq565-uart-pin-and-control-reset-clock fq565-uart-pin-and-control-at
                            fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-at
                            fq565-uart-receiver-and-request-defined-p fq468-uart-rx-defined-state
                            fq565-uart-bridge-control-defined-p fq565-uart-bridge-control-at
                            fq468-uart-rx-state-at fq468-uart-rx-pin fq468-uart-request-prefix-at
                            fq468-uart-request-prefix-pin fq565-uart-bridge-control-pin
                            fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq565-uart-bridge-control-ports-fsm-output-map)
                            (:e fq468-uart-rx-pad-ports-fsm-output-map)
                            (:e fq468-uart-request-prefix-ports-fsm-output-map) (:e unsigned-byte-p))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take (:d unsigned-byte-p)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-reset-and-clock-count-give-natural-sample-indices
   (implies (and (natp reset) (natp n))
            (and (natp (+ 2 reset))
                 (natp (+ (+ 2 reset) (* 2 n)))))
   :rule-classes nil))

(defthm fq565-g50-reset-derives-the-joint-uart-state-from-sampled-pins-and-service
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (end (fq565-uart-pin-and-control-at (+ start (* 2 n)) outs)))
    (implies (and (natp n) (natp reset)
                  (fq565-uart-pin-and-control-reset-clock reset envs outs)
                  (fq565-uart-control-window n start envs outs))
             (and (fq565-uart-pin-and-control-defined-p end)
                  (equal end (fq565-uart-run-pin-and-control
                              (fq468-uart-rx-input-window n start envs)
                              (fq565-uart-control-service-window n start outs)
                              *fq565-uart-initial-pin-and-control*)))))
  :hints (("Goal"
           :use (fq565-reset-and-clock-count-give-natural-sample-indices
                 (:instance fq565-g50-a-sampled-board-reset-establishes-the-joint-uart-model-state (k reset))
                 (:instance fq565-g50-uart-bridge-control-follows-arbitrary-sampled-pin-histories (k (+ 2 reset))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(acl2::natp-when-gte-0 acl2::natp-when-integerp))
           :do-not-induct t))
  :rule-classes nil)

(defund fq565-uart-step-route-pin (name k outs)
  (fq468-projection-tile-pin name (fq565-uart-step-transfer-ports-fsm-output-map) k outs))

(defund fq565-uart-step-route-at (k outs)
  (list (fq565-uart-step-route-pin 'active-seen k outs)
        (fq565-uart-step-route-pin 'shell-ready-seen k outs)))

(defund fq565-uart-step-route-sample (k envs outs)
  (b* (((list active shell-ready) (fq565-uart-step-route-at k outs)))
    (and (natp k) (>= (len envs) (+ k 1))
         (lhprobe-constraintlist-overridemux-eval
          (fq565-uart-step-transfer-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (unsigned-byte-p 1 active)
         (unsigned-byte-p 1 shell-ready))))

(defund fq565-uart-pin-and-step-transfer (snapshot route)
  (let ((control (third snapshot)))
    (fq565-uart-modeled-shell-step-transfer (first control) (second control) (first route) (second route))))

(local
 (defthm fq565-g50-uart-pin-model-decodes-the-native-shell-step-take
   (b* ((outs (fq468-outputs envs initst))
        (snapshot (fq565-uart-pin-and-control-at k outs)))
     (implies (and (fq565-uart-step-route-sample k envs outs)
                   (fq565-uart-pin-and-control-defined-p snapshot))
              (equal (fq468-shell-prefix-pin 'step-take k outs)
                     (fq565-uart-pin-and-step-transfer snapshot (fq565-uart-step-route-at k outs)))))
   :hints (("Goal"
            :use ((:instance fq565-g50-uart-step-decode-and-shell-ready-determine-the-physical-step-transfer
                    (base-cycle k)))
            :in-theory (e/d (fq565-uart-step-route-sample fq565-uart-step-route-at fq565-uart-step-route-pin
                             fq565-uart-pin-and-step-transfer fq565-uart-pin-and-control-defined-p
                             fq565-uart-pin-and-control-at fq565-uart-receiver-and-request-at
                             fq565-uart-bridge-control-defined-p fq565-uart-bridge-control-at
                             fq565-uart-bridge-control-pin fq468-shell-prefix-pin fq468-outputs
                             fq468-projection-tile-pin
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq565-uart-step-transfer-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(defun fq565-uart-step-route-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-uart-step-route-sample k envs outs)
         (fq565-uart-control-clock k envs outs)
         (fq565-uart-step-route-window (1- n) (+ 2 k) envs outs))))

(defun fq565-uart-step-route-contacts (n k outs)
  (if (zp n)
      nil
    (cons (fq565-uart-step-route-at k outs)
          (fq565-uart-step-route-contacts (1- n) (+ 2 k) outs))))

(defun fq565-uart-modeled-no-step-prefix (samples services routes snapshot)
  (if (endp samples)
      t
    (and (equal (fq565-uart-pin-and-step-transfer snapshot (car routes)) 0)
         (fq565-uart-modeled-no-step-prefix
          (cdr samples) (cdr services) (cdr routes)
          (fq565-uart-pin-and-control-step (car samples) (car services) snapshot)))))

(defthm fq565-g50-the-uart-pin-model-identifies-windows-without-a-shell-step
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-pin-and-control-at k outs)))
    (implies (and (natp n) (natp k) (fq565-uart-step-route-window n k envs outs)
                  (fq565-uart-pin-and-control-defined-p snapshot))
             (equal (fq565-shell-no-step-transfer-prefix n k outs)
                    (fq565-uart-modeled-no-step-prefix
                     (fq468-uart-rx-input-window n k envs)
                     (fq565-uart-control-service-window n k outs)
                     (fq565-uart-step-route-contacts n k outs) snapshot))))
  :hints (("Goal"
           :induct (fq565-uart-step-route-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-step-route-sample
                               fq565-uart-control-clock fq565-uart-pin-and-control-at
                               fq565-uart-pin-and-control-defined-p fq565-uart-pin-and-control-step
                               fq565-uart-pin-and-step-transfer fq468-shell-prefix-pin
                               fq565-uart-control-service-at fq468-uart-rx-pad-input fq565-uart-step-route-at)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq565-g50-a-defined-uart-clock-follows-the-joint-pin-and-control-model
                 fq565-g50-uart-pin-model-decodes-the-native-shell-step-take)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-the-reset-rooted-uart-pin-model-identifies-windows-without-a-shell-step
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (k (+ start (* 2 before)))
       (modeled (fq565-uart-run-pin-and-control
                 (fq468-uart-rx-input-window before start envs)
                 (fq565-uart-control-service-window before start outs)
                 *fq565-uart-initial-pin-and-control*)))
    (implies (and (natp reset) (natp before) (natp n)
                  (fq565-uart-pin-and-control-reset-clock reset envs outs)
                  (fq565-uart-control-window before start envs outs)
                  (fq565-uart-step-route-window n k envs outs))
             (equal (fq565-shell-no-step-transfer-prefix n k outs)
                    (fq565-uart-modeled-no-step-prefix
                     (fq468-uart-rx-input-window n k envs)
                     (fq565-uart-control-service-window n k outs)
                     (fq565-uart-step-route-contacts n k outs) modeled))))
  :hints (("Goal"
           :use ((:instance fq565-reset-and-clock-count-give-natural-sample-indices (n before))
                 (:instance fq565-g50-reset-derives-the-joint-uart-state-from-sampled-pins-and-service (n before))
                 (:instance fq565-g50-the-uart-pin-model-identifies-windows-without-a-shell-step
                   (k (+ (+ 2 reset) (* 2 before)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(acl2::natp-when-gte-0 acl2::natp-when-integerp))
           :do-not-induct t))
  :rule-classes nil)
