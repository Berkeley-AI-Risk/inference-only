(in-package "SV")

(include-book "head-uart-native-reply" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-native-serial" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-uart-pad-launch-sample (k envs outs)
  (let ((uart (fq468-g50-head-uart-reply-view))
        (tx (fq468-g50-head-uart-transmitter-view)))
    (implies (fq468-uart-byte-launch uart k outs)
             (and (natp k)
                  (fq468-g50-head-uart-tx-environment k envs outs)
                  (or (equal (fq468-projection-tile-pin 'busy tx k outs) 0)
                      (fq468-g50-head-uart-tx-owned-sample k envs outs))
                  (unsigned-byte-p 8 (fq468-projection-tile-pin 'byte uart k outs))
                  (fq468-g50-head-uart-tx-owned-samples 2170 (+ 2 k) envs outs)))))

(local
 (defthm fq468-head-uart-reply-and-transmitter-share-the-launch-pins
   (let ((uart (fq468-g50-head-uart-reply-view))
         (tx (fq468-g50-head-uart-transmitter-view))
         (response (fq468-uart-response-edge-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'byte-ready uart k outs)
                 (fq468-projection-tile-pin 'byte-ready tx k outs))
          (equal (fq468-projection-tile-pin 'byte-valid uart k outs)
                 (fq468-projection-tile-pin 'byte-valid response k outs))
          (equal (fq468-projection-tile-pin 'byte uart k outs)
                 (fq468-projection-tile-pin 'byte response k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-uart-reply-view fq468-g50-head-uart-result-view
                                  fq468-g50-head-uart-transmitter-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(local
 (defthm fq468-g50-head-uart-pad-launch-sample-identifies-the-physical-character
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (uart (fq468-g50-head-uart-reply-view))
          (tx (fq468-g50-head-uart-transmitter-view))
          (byte (fq468-projection-tile-pin 'byte uart k outs)))
     (implies (and (fq468-g50-head-uart-pad-launch-sample k envs outs)
                   (fq468-uart-byte-launch uart k outs))
              (equal (fq468-uart-pad-window 2170 (+ 2 k) tx outs)
                     (fq468-uart-framed-character 2170 0 byte))))
   :hints (("Goal"
            :use ((:instance fq468-head-uart-reply-and-transmitter-share-the-launch-pins
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  fq468-g50-head-uart-owned-sample-follows-the-native-pad-clock
                  fq468-g50-head-launched-bridge-byte-has-its-exact-physical-pad-waveform)
            :in-theory (e/d (fq468-g50-head-uart-pad-launch-sample fq468-uart-byte-launch)
                            (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                             fq468-uart-response-edge-fsm-output-map lhs-eval-zx
                             fq468-g50-head-uart-tx-environment fq468-g50-head-uart-tx-owned-sample
                             fq468-g50-head-uart-tx-owned-samples fq468-uart-tx-clock
                             fq468-uart-pad-window fq468-uart-framed-character))
            :do-not-induct t))
   :rule-classes nil))

(defun fq468-g50-head-uart-pad-launch-samples (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-uart-pad-launch-sample k envs outs)
         (fq468-g50-head-uart-pad-launch-samples (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-head-uart-pad-characters-encode-the-native-byte-transfers
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (uart (fq468-g50-head-uart-reply-view))
         (tx (fq468-g50-head-uart-transmitter-view)))
    (implies (and (natp n) (fq468-g50-head-uart-pad-launch-samples n k envs outs))
             (equal (fq468-uart-reply-pad-characters n k uart tx outs)
                    (fq468-uart-framed-reply (fq468-uart-reply-transfers n k uart outs)))))
  :hints (("Goal"
           :induct (fq468-g50-head-uart-pad-launch-samples n k envs
                                                           (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (e/d (fq468-uart-byte-launch)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-uart-pad-launch-sample
                             fq468-uart-pad-window fq468-uart-framed-character)))
          ("Subgoal *1/2" :use fq468-g50-head-uart-pad-launch-sample-identifies-the-physical-character))
  :rule-classes nil)

(defthm fq468-g50-head-uart-pad-serializes-the-step-reply-of-the-accepted-shell-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (uart (fq468-g50-head-uart-reply-view))
         (token (fq468-projection-tile-pin 'token shell k outs))
         (send (+ 2 k)))
    (implies (and (natp k) (natp n)
                  (fq468-g50-head-uart-route-sample k envs outs)
                  (fq468-g50-head-uart-core-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'release shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase (fq468-g50-head-uart-result-view) k outs) 2)
                  (equal (fq468-projection-tile-pin 'clear-pending (fq468-g50-head-uart-result-view)
                                                     k outs) 0)
                  (fq468-g50-head-uart-reply-samples n send envs outs)
                  (fq468-g50-head-uart-pad-launch-samples n send envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart (+ send (* 2 n)) outs) 4))
             (equal (fq468-uart-reply-pad-characters n send uart
                                                    (fq468-g50-head-uart-transmitter-view) outs)
                    (fq468-uart-framed-reply (fq468-uart-step-frame token)))))
  :hints (("Goal"
           :use (fq468-g50-head-uart-wait-captures-the-shell-token-on-its-acceptance-clock
                 fq468-g50-head-uart-transfers-the-five-step-reply-bytes-for-the-accepted-shell-token
                 (:instance fq468-g50-head-uart-pad-characters-encode-the-native-byte-transfers (k (+ 2 k))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-uart-reply-pad-characters
                               fq468-uart-framed-reply fq468-uart-step-frame fq468-uart-reply-transfers
                               fq468-uart-accepted-token-capture fq468-g50-head-uart-reply-samples
                               fq468-g50-head-uart-pad-launch-samples)
           :do-not-induct t))
  :rule-classes nil)
