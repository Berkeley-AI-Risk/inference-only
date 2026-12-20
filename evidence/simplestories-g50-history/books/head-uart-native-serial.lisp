(in-package "SV")

(include-book "head-publication-native-uart" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-tx-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-uart-transmitter-view ()
  (let ((tx (fq468-uart-tx-edge-fsm-output-map)))
    (list (list 'reset-n '("reset_n_i"))
          (cons 'busy (cdr (hons-get 'busy-seen tx)))
          (cons 'ordinal (cdr (hons-get 'ord-seen tx)))
          (cons 'timer (cdr (hons-get 'timer-seen tx)))
          (cons 'shift (cdr (hons-get 'shift-seen tx)))
          (cons 'byte-valid (cdr (hons-get 'valid-seen tx)))
          (cons 'byte (cdr (hons-get 'byte-seen tx)))
          (cons 'byte-ready (cdr (hons-get 'ready tx)))
          (cons 'pad (cdr (hons-get 'pad tx))))))

(defthm fq468-g50-head-uart-bridge-and-transmitter-share-the-byte-handshake
  (let ((uart (fq468-uart-response-edge-fsm-output-map))
        (tx (fq468-g50-head-uart-transmitter-view)))
    (and (equal (cadr (hons-get 'byte-ready tx)) (cadr (hons-get 'br-seen uart)))
         (equal (cadr (hons-get 'byte-valid tx)) (cadr (hons-get 'byte-valid uart)))
         (equal (cadr (hons-get 'byte tx)) (cadr (hons-get 'byte uart)))))
  :hints (("Goal" :in-theory (enable fq468-g50-head-uart-transmitter-view)))
  :rule-classes nil)

(defund fq468-g50-head-uart-tx-environment (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-uart-tx-edge-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)))

(defthm fq468-g50-uart-bridge-byte-launch-initializes-the-physical-character
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (uart (fq468-uart-response-edge-fsm-output-map))
         (tx (fq468-g50-head-uart-transmitter-view))
         (byte (fq468-projection-tile-pin 'byte uart k outs)))
    (implies (and (fq468-g50-head-uart-tx-environment k envs outs)
                  (equal (fq468-projection-tile-pin 'busy tx k outs) 0)
                  (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1)
                  (unsigned-byte-p 8 byte))
             (and (equal (fq468-projection-tile-pin 'br-seen uart k outs) 1)
                  (equal (fq468-uart-tx-sample tx (+ 2 k) outs) (fq468-uart-tx-launched byte)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-launches-one-217-clock-per-bit-character
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-uart-tx-environment fq468-g50-head-uart-transmitter-view
                            fq468-projection-tile-pin fq468-uart-tx-sample fq468-uart-tx-launched)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-uart-tx-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-uart-tx-owned-sample (k envs outs)
  (let* ((tx (fq468-g50-head-uart-transmitter-view))
         (registers (fq468-uart-tx-sample tx k outs)))
    (and (fq468-g50-head-uart-tx-environment k envs outs)
         (equal (fq468-projection-tile-pin 'reset-n tx k outs) 1)
         (equal (nth 0 registers) 1)
         (natp (nth 1 registers)) (<= (nth 1 registers) 9)
         (natp (nth 2 registers)) (<= (nth 2 registers) 216)
         (unsigned-byte-p 10 (nth 3 registers)))))

(defthm fq468-g50-head-uart-owned-sample-follows-the-native-pad-clock
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
        (tx (fq468-g50-head-uart-transmitter-view)))
    (implies (fq468-g50-head-uart-tx-owned-sample k envs outs)
             (and (fq468-uart-tx-clock tx k outs)
                  (equal (fq468-projection-tile-pin 'byte-ready tx k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-transmitter-keeps-each-bit-for-217-clocks
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-uart-tx-environment fq468-g50-head-uart-tx-owned-sample
                            fq468-g50-head-uart-transmitter-view fq468-projection-tile-pin
                            fq468-uart-tx-clock fq468-uart-tx-sample fq468-uart-tx-pad
                            fq468-uart-tx-advance unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx loghead logtail
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-uart-tx-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-head-uart-tx-owned-samples (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-uart-tx-owned-sample k envs outs)
         (fq468-g50-head-uart-tx-owned-samples (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-g50-head-uart-tx-owned-samples-form-the-waveform-window
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (fq468-g50-head-uart-tx-owned-samples n k envs outs)
              (fq468-uart-tx-window n k (fq468-g50-head-uart-transmitter-view) outs)))
   :hints (("Goal"
            :induct (fq468-g50-head-uart-tx-owned-samples n k envs
                                                         (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-uart-tx-owned-sample
                                fq468-uart-tx-clock))
           ("Subgoal *1/2" :use fq468-g50-head-uart-owned-sample-follows-the-native-pad-clock))
   :rule-classes nil))

(defthm fq468-g50-head-launched-bridge-byte-has-its-exact-physical-pad-waveform
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (uart (fq468-uart-response-edge-fsm-output-map))
         (tx (fq468-g50-head-uart-transmitter-view))
         (byte (fq468-projection-tile-pin 'byte uart k outs)))
    (implies (and (natp k)
                  (fq468-g50-head-uart-tx-environment k envs outs)
                  (equal (fq468-projection-tile-pin 'busy tx k outs) 0)
                  (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1)
                  (unsigned-byte-p 8 byte)
                  (fq468-g50-head-uart-tx-owned-samples 2170 (+ 2 k) envs outs))
             (equal (fq468-uart-pad-window 2170 (+ 2 k) tx outs)
                    (fq468-uart-framed-character 2170 0 byte))))
  :hints (("Goal"
           :use (fq468-g50-uart-bridge-byte-launch-initializes-the-physical-character
                 (:instance fq468-g50-head-uart-tx-owned-samples-form-the-waveform-window
                            (n 2170) (k (+ 2 k)))
                 (:instance fq468-uart-launched-byte-owns-the-full-2170-sample-pad-window
                            (k (+ 2 k))
                            (byte (fq468-projection-tile-pin 'byte (fq468-uart-response-edge-fsm-output-map)
                                     k (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (tx (fq468-g50-head-uart-transmitter-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-uart-tx-sample fq468-uart-tx-launched
                               fq468-g50-head-uart-tx-owned-samples fq468-uart-tx-window
                               fq468-uart-pad-window fq468-uart-framed-character)
           :do-not-induct t))
  :rule-classes nil)
