(in-package "SV")

(include-book "head-publication-native-uart" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-uart-reply-view ()
  (let ((uart (fq468-uart-response-edge-fsm-output-map)))
    (append (fq468-g50-head-uart-result-view)
            (list (list 'reset-n '("reset_n_i"))
                  (cons 'byte-ready (cdr (hons-get 'br-seen uart)))
                  (cons 'byte-valid (cdr (hons-get 'byte-valid uart)))
                  (cons 'byte (cdr (hons-get 'byte uart)))
                  (cons 'computed-crc (cdr (hons-get 'cc-seen uart)))))))

(defund fq468-g50-head-uart-reply-sample (k envs outs)
  (let ((uart (fq468-g50-head-uart-reply-view)))
    (and (fq468-g50-head-uart-core-clock k envs outs)
         (equal (fq468-projection-tile-pin 'reset-n uart k outs) 1)
         (equal (fq468-projection-tile-pin 'phase uart k outs) 3)
         (equal (fq468-projection-tile-pin 'response-kind uart k outs) 129)
         (natp (fq468-projection-tile-pin 'response-index uart k outs))
         (< (fq468-projection-tile-pin 'response-index uart k outs) 5)
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'response-token uart k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'response-crc uart k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'computed-crc uart k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'byte-ready uart k outs)))))

(defthm fq468-g50-head-uart-reply-sample-drives-the-native-byte-and-counter
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-uart-reply-sample k envs outs)
             (fq468-uart-reply-clock (fq468-g50-head-uart-reply-view) k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-send-offers-the-addressed-byte-until-ready
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-uart-step-reply-crc-is-the-fixed-frame-crc (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-uart-core-clock fq468-g50-head-uart-reply-sample
                            fq468-g50-head-uart-result-view fq468-g50-head-uart-reply-view
                            fq468-projection-tile-pin fq468-uart-reply-clock fq468-uart-reply-byte
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx loghead logtail
                            fq468-uart-token-crc lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar fq468-uart-response-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-head-uart-reply-samples (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-uart-reply-sample k envs outs)
         (fq468-g50-head-uart-reply-samples (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-head-uart-reply-samples-establish-the-byte-window
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-uart-reply-samples n k envs outs)
             (fq468-uart-reply-window n k (fq468-g50-head-uart-reply-view) outs)))
  :hints (("Goal"
           :induct (fq468-g50-head-uart-reply-samples n k envs
                                                     (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-uart-reply-clock
                               fq468-g50-head-uart-reply-sample))
          ("Subgoal *1/2" :use fq468-g50-head-uart-reply-sample-drives-the-native-byte-and-counter))
  :rule-classes nil)

(local
 (defthm fq468-g50-head-uart-result-capture-establishes-reply-ownership
   (let ((uart (fq468-g50-head-uart-reply-view))
         (next (+ 2 k)))
     (implies (fq468-uart-accepted-token-capture token (fq468-g50-head-uart-result-view) k outs)
              (and (equal (fq468-projection-tile-pin 'phase uart next outs) 3)
                   (equal (fq468-projection-tile-pin 'response-index uart next outs) 0)
                   (equal (fq468-projection-tile-pin 'response-token uart next outs) token))))
   :hints (("Goal"
            :in-theory (enable fq468-g50-head-uart-result-view fq468-g50-head-uart-reply-view
                               fq468-uart-accepted-token-capture
                               fq468-projection-tile-pin)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-uart-transfers-the-five-step-reply-bytes-for-the-accepted-shell-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (uart (fq468-g50-head-uart-reply-view))
         (send (+ 2 k))
         (end (+ send (* 2 n)))
         (token (fq468-projection-tile-pin 'token shell k outs)))
    (implies (and (natp k) (natp n)
                  (fq468-uart-accepted-token-capture token (fq468-g50-head-uart-result-view) k outs)
                  (fq468-g50-head-uart-reply-samples n send envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 4))
             (equal (fq468-uart-reply-transfers n send uart outs) (fq468-uart-step-frame token))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-uart-reply-samples-establish-the-byte-window (k (+ 2 k)))
                 (:instance fq468-g50-head-uart-result-capture-establishes-reply-ownership
                            (token (fq468-projection-tile-pin 'token (fq468-head-shell-clock-fsm-output-map)
                                     k (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-uart-completed-reply-transfers-the-five-owned-bytes
                            (k (+ 2 k))
                            (token (fq468-projection-tile-pin 'token (fq468-head-shell-clock-fsm-output-map)
                                     k (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (uart (fq468-g50-head-uart-reply-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-uart-accepted-token-capture
                               fq468-uart-reply-owned fq468-uart-reply-window
                               fq468-g50-head-uart-reply-samples fq468-uart-reply-transfers fq468-uart-step-frame)
           :do-not-induct t))
  :rule-classes nil)
