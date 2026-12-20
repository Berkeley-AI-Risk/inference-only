(in-package "SV")

(include-book "head-argmax-native-view" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-selector-transcript" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-selector-environment (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-argmax-clock-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-compare-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defund fq468-g50-head-selector-live-sample (k outs)
  (let ((argmax (fq468-g50-head-argmax-clock-view)))
    (and (equal (fq468-projection-tile-pin 'reset-n argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'reset-n argmax (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'reset-n argmax (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'clear argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'locked argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'fault argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-fault argmax k outs) 0))))

(defund fq468-g50-head-selector-known-sample (k outs)
  (let ((argmax (fq468-g50-head-argmax-clock-view)))
    (and (unsigned-byte-p 13 (fq468-projection-tile-pin 'expected-row argmax k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'row-zero-exp argmax k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'best-valid argmax k outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'best-token argmax k outs))
         (unsigned-byte-p 50 (fq468-projection-tile-pin 'best-scaled argmax k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'best-exp argmax k outs))
         (if (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
             (and (unsigned-byte-p 1 (fq468-projection-tile-pin 'row-valid argmax k outs))
                  (unsigned-byte-p 13 (fq468-projection-tile-pin 'row-index argmax k outs))
                  (unsigned-byte-p 50 (fq468-projection-tile-pin 'row-scaled argmax k outs))
                  (unsigned-byte-p 8 (fq468-projection-tile-pin 'row-exp argmax k outs))
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'row-last argmax k outs)))
           (and (unsigned-byte-p 12 (fq468-projection-tile-pin 'pending-token argmax k outs))
                (unsigned-byte-p 50 (fq468-projection-tile-pin 'pending-scaled argmax k outs))
                (unsigned-byte-p 8 (fq468-projection-tile-pin 'pending-exp argmax k outs))
                (unsigned-byte-p 1 (fq468-projection-tile-pin 'row-better argmax k outs)))))))

(defmacro fq468-head-selector-native-theorem (name formula lemmas &rest enabled)
  `(defthm ,name
     ,formula
     :hints (("Goal" :use ,lemmas
              :in-theory (e/d (fq468-g50-head-selector-environment fq468-g50-head-selector-live-sample
                               fq468-g50-head-selector-known-sample fq468-g50-head-argmax-clock-view
                               fq468-projection-tile-pin ,@enabled)
                              (fsm-eval g50-candidate-board-fsm lhs-eval-zx logext loghead hc-raw-greater
                               unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                               svex-envlists-ovtestsimilar fq468-head-argmax-clock-fsm-constraints
                               fq468-head-compare-fsm-constraints))
              :do-not-induct t))
     :rule-classes nil))

(defund fq468-g50-head-selector-row-legal (k outs)
  (fq468-projection-tile-pin 'row-legal (fq468-head-argmax-clock-fsm-output-map) k outs))

(fq468-head-selector-native-theorem
  fq468-g50-head-selector-rows-retires-or-captures-an-offer
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (next (+ 2 k)))
    (implies (and (fq468-g50-head-selector-environment k envs outs)
                  (fq468-g50-head-selector-live-sample k outs)
                  (fq468-g50-head-selector-known-sample k outs)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1))
             (and (equal (fq468-projection-tile-pin 'row-ready argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase argmax next outs)
                         (cond ((not (fq468-head-row-take argmax k outs)) 1)
                               ((equal (fq468-g50-head-selector-row-legal k outs) 1) 4)
                               (t 3)))
                  (equal (fq468-projection-tile-pin 'expected-row argmax next outs)
                         (fq468-projection-tile-pin 'expected-row argmax k outs))
                  (equal (fq468-head-best-row argmax next outs) (fq468-head-best-row argmax k outs))
                  (equal (fq468-projection-tile-pin 'row-zero-exp argmax next outs)
                         (fq468-projection-tile-pin 'row-zero-exp argmax k outs)))))
  ((:instance fq468-g50-head-rows-keep-the-incumbent-until-compare
              (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
  fq468-g50-head-selector-row-legal fq468-head-row-take fq468-head-best-row)

(fq468-head-selector-native-theorem
  fq468-g50-head-selector-rows-captures-the-offered-bits
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (row (fq468-head-offered-row argmax k outs)))
    (implies (and (fq468-g50-head-selector-environment k envs outs)
                  (fq468-g50-head-selector-live-sample k outs)
                  (fq468-g50-head-selector-known-sample k outs)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (fq468-head-row-take argmax k outs))
             (equal (fq468-head-pending-row argmax (+ 2 k) outs)
                    (list (loghead 12 (hc-tuple-id row)) (hc-tuple-score row) (hc-tuple-exp row)))))
  ((:instance fq468-g50-head-row-transfer-captures-the-exact-pending-tuple
              (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
  fq468-head-row-take fq468-head-pending-row fq468-head-offered-row)

(fq468-head-selector-native-theorem
  fq468-g50-head-selector-legality-matches-the-offered-descriptor
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
        (argmax (fq468-g50-head-argmax-clock-view)))
    (implies (and (fq468-g50-head-selector-environment k envs outs)
                  (fq468-g50-head-selector-known-sample k outs)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1))
             (equal (fq468-g50-head-selector-row-legal k outs)
                    (if (fq468-head-selector-legal-offer argmax k outs) 1 0))))
  ((:instance fq468-g50-head-row-legality-is-exact-order-tail-and-basis (base-cycle k)))
  fq468-g50-head-selector-row-legal fq468-head-selector-legal-offer hc-exponent-qualifies)

(defthm fq468-g50-head-selector-rows-satisfies-the-physical-clock
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
        (argmax (fq468-g50-head-argmax-clock-view)))
    (implies (and (fq468-g50-head-selector-environment k envs outs)
                  (fq468-g50-head-selector-live-sample k outs)
                  (fq468-g50-head-selector-known-sample k outs)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1))
             (fq468-head-selector-rows-clock argmax k outs)))
  :hints (("Goal" :use (fq468-g50-head-selector-rows-retires-or-captures-an-offer
                        fq468-g50-head-selector-rows-captures-the-offered-bits
                        fq468-g50-head-selector-legality-matches-the-offered-descriptor)
           :in-theory (e/d (fq468-head-selector-rows-clock)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-argmax-clock-view
                             fq468-head-row-take fq468-head-offered-row fq468-head-pending-row
                             loghead))
           :do-not-induct t))
  :rule-classes nil)

(fq468-head-selector-native-theorem
  fq468-g50-head-selector-compare-satisfies-the-physical-clock
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
        (argmax (fq468-g50-head-argmax-clock-view)))
    (implies (and (fq468-g50-head-selector-environment k envs outs)
                  (fq468-g50-head-selector-live-sample k outs)
                  (fq468-g50-head-selector-known-sample k outs)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 4))
             (fq468-head-selector-compare-clock argmax k outs)))
  ((:instance fq468-g50-head-owned-compare-retires-one-row
              (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
   (:instance fq468-g50-head-compare-closes-the-row-input (base-cycle k))
   (:instance fq468-g50-head-compares-the-owned-signed-logits-exactly (base-cycle k)))
  fq468-head-selector-compare-clock fq468-head-pending-row fq468-head-best-row)

(local
 (defthm fq468-g50-head-selector-routed-row-has-its-exact-tail-flag
   (let ((argmax (fq468-g50-head-argmax-clock-view))
         (route (fq468-g50-head-argmax-input-view)))
     (implies (and (fq468-head-result-route-clock (fq468-g50-head-wrapper-view)
                                                  (fq468-g50-head-datapath-view)
                                                  (fq468-g50-head-shell-view) route k outs)
                   (fq468-head-row-take argmax k outs))
              (equal (fq468-projection-tile-pin 'row-last argmax k outs)
                     (if (equal (fq468-projection-tile-pin 'row-index argmax k outs) 4018) 1 0))))
   :hints (("Goal" :in-theory (enable fq468-head-result-route-clock fq468-head-row-take
                                     fq468-g50-head-argmax-clock-view fq468-g50-head-argmax-input-view
                                     fq468-projection-tile-pin)
            :do-not-induct t))
   :rule-classes nil))

(defund fq468-g50-head-selector-sample (k envs outs)
  (let ((argmax (fq468-g50-head-argmax-clock-view)))
    (and (member-equal (fq468-projection-tile-pin 'phase argmax k outs) '(1 4))
         (fq468-g50-head-selector-environment k envs outs)
         (fq468-g50-head-selector-live-sample k outs)
         (fq468-g50-head-selector-known-sample k outs)
         (implies (fq468-head-row-take argmax k outs)
                  (and (fq468-g50-head-route-environment k envs outs)
                       (fq468-g50-head-route-known-clock k outs)
                       (equal (fq468-projection-tile-pin 'phase (fq468-g50-head-datapath-view) k outs)
                              8))))))

(defthm fq468-g50-head-selector-sample-establishes-the-rows-or-compare-clock
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-selector-sample k envs outs)
             (fq468-head-selector-clock (fq468-g50-head-argmax-clock-view) k outs)))
  :hints (("Goal"
           :use (fq468-g50-head-selector-rows-satisfies-the-physical-clock
                 fq468-g50-head-selector-compare-satisfies-the-physical-clock
                 fq468-g50-head-projection-routes-to-the-physical-argmax-on-the-same-clock
                 (:instance fq468-g50-head-selector-routed-row-has-its-exact-tail-flag
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-head-selector-clock fq468-g50-head-selector-sample
                            fq468-g50-head-selector-live-sample)
                           (fsm-eval g50-candidate-board-fsm fq468-head-selector-rows-clock
                            fq468-head-selector-compare-clock fq468-head-row-take
                            fq468-head-result-route-clock))
           :do-not-induct t))
  :rule-classes nil)
