(in-package "SV")

(include-book "final-rms-normalizer-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Collect the actual input and output handshakes of the final normalizer.
; Each new accepted START opens an empty collection.
(defund fq468-final-rms-raw-frame-edge (k history outs)
  (cond ((and (equal (qfn-h-startv-at k outs) 1)
              (equal (qfn-o-startrdy-at k outs) 1))
         '(nil nil 0))
        (t (let ((take-input (and (equal (qfn-h-inv-at k outs) 1)
                                 (equal (qfn-o-inrdy-at k outs) 1)))
                 (take-output (and (equal (qfn-o-resv-at k outs) 1)
                                   (equal (qfn-h-resrdy-at k outs) 1))))
             (list (if take-input
                       (append (first history)
                               (list (logext 50 (qfn-h-inraw-at k outs))))
                     (first history))
                   (if take-input
                       (append (second history)
                               (list (logext 8 (qfn-h-inexp-at k outs))))
                     (second history))
                   (if take-output (+ 1 (third history)) (third history)))))))

(defun fq468-final-rms-raw-frame (clocks k history outs)
  (if (zp clocks) history
    (fq468-final-rms-raw-frame (1- clocks) (+ 2 k) (fq468-final-rms-raw-frame-edge k history outs) outs)))

(local (defthm fq468-final-rms-board-edge-collects-model-bookkeeping
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k)
                  (qfh-invariant k history outs)
                  (qfn-physical-clock k envs outs)
                  (qfn-signals-ok-at k envs outs))
             (equal (fq468-final-rms-raw-frame-edge k history outs)
                    (qfh-bookkeeping-edge history (qfn-model-state-at k outs)
                                                 (qfn-model-input-at k envs outs)))))
  :hints (("Goal" :use qfn-cycle-follows-the-model
           :in-theory
            (e/d (qfh-invariant fq468-final-rms-raw-frame-edge qfh-bookkeeping-edge qfn-model-input-at
                  acl2::nrm-values-next acl2::nrm-exps-next acl2::nrm-count-next
                  acl2::nrm-start-fire acl2::nrm-input-fire acl2::nrm-result-fire nth)
                 (qfn-model-state-at qfn-physical-clock fsm-eval
                  acl2::nrm-start-ready acl2::nrm-input-ready acl2::nrm-result-valid
                  acl2::nrm-cycle acl2::nrm-inv logext))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-final-rms-physical-handshakes-collect-the-accepted-normalizer-frame
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp clocks) (natp k)
                  (qfh-invariant k history outs)
                  (qfh-physical-window clocks k envs outs))
             (equal (fq468-final-rms-raw-frame clocks k history outs)
                    (qfh-history clocks k history envs outs))))
  :hints (("Goal" :induct (qfh-history-induct clocks k history envs
                                             (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (e/d (fq468-final-rms-raw-frame qfh-history qfh-physical-window qfh-history-induct)
                           (qfh-invariant fq468-final-rms-raw-frame-edge qfh-bookkeeping-edge
                            qfn-model-state-at qfn-model-input-at qfn-physical-clock
                            qfn-signals-ok-at fsm-eval g50-candidate-board-fsm)))
          ("Subgoal *1/2"
           :use (fq468-final-rms-board-edge-collects-model-bookkeeping
                 (:instance fq468-g50-final-rms-normalizer-invariant-follows-the-physical-clock-history
                   (n 1)))
           :do-not-induct t :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

