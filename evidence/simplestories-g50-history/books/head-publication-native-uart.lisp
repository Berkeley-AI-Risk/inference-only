(in-package "SV")

(include-book "head-shell-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-result-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-response-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-uart-result-view ()
  (let ((uart (fq468-uart-response-edge-fsm-output-map)))
    (list (cons 'phase (cdr (hons-get 'phase-seen uart)))
          (cons 'clear-pending (cdr (hons-get 'pc-seen uart)))
          (cons 'result-ready (cdr (hons-get 'result-ready uart)))
          (cons 'result-valid (cdr (hons-get 'rv-seen uart)))
          (cons 'result-token (cdr (hons-get 'rt-seen uart)))
          (cons 'response-index (cdr (hons-get 'index-seen uart)))
          (cons 'response-token (cdr (hons-get 'token-seen uart)))
          (cons 'response-kind (cdr (hons-get 'kind-seen uart)))
          (cons 'response-crc (cdr (hons-get 'crc-seen uart))))))

(defthm fq468-g50-head-shell-route-and-bridge-use-the-same-physical-result
  (let ((route (fq468-uart-guarded-result-ports-fsm-output-map))
        (uart (fq468-g50-head-uart-result-view))
        (shell (fq468-head-shell-clock-fsm-output-map)))
    (and (equal (cadr (hons-get 'uart-valid route)) (cadr (hons-get 'result-valid uart)))
         (equal (cadr (hons-get 'uart-token route)) (cadr (hons-get 'result-token uart)))
         (equal (cadr (hons-get 'ready-seen route)) (cadr (hons-get 'result-ready uart)))
         (equal (cadr (hons-get 'token-seen route)) (cadr (hons-get 'token shell)))
         (equal (cadr (hons-get 'valid-seen route)) (cadr (hons-get 'valid shell)))
         (equal (cadr (hons-get 'shell-ready route)) (cadr (hons-get 'ready-seen shell)))
         (equal (cadr (hons-get 'shell-take route)) (cadr (hons-get 'release shell)))))
  :hints (("Goal" :in-theory (enable fq468-g50-head-uart-result-view)))
  :rule-classes nil)

(defund fq468-g50-head-uart-route-sample (k envs outs)
  (let ((route (fq468-uart-guarded-result-ports-fsm-output-map)))
    (and (natp k) (< k (len envs))
         (lhprobe-constraintlist-overridemux-eval (fq468-uart-guarded-result-ports-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-projection-tile-pin 'active-seen route k outs) 1)
         (equal (fq468-projection-tile-pin 'failed-seen route k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'valid-seen route k outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'token-seen route k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'ready-seen route k outs)))))

(defthm fq468-g50-head-accepted-shell-token-enters-the-live-uart-result-pins
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (uart (fq468-g50-head-uart-result-view)))
    (implies (and (fq468-g50-head-uart-route-sample k envs outs)
                  (equal (fq468-projection-tile-pin 'release shell k outs) 1))
             (and (equal (fq468-projection-tile-pin 'result-valid uart k outs) 1)
                  (equal (fq468-projection-tile-pin 'result-ready uart k outs) 1)
                  (equal (fq468-projection-tile-pin 'result-token uart k outs)
                         (fq468-projection-tile-pin 'token shell k outs))
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'result-token uart k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-live-result-transfer-is-the-same-shell-transfer (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-uart-route-sample fq468-g50-head-uart-result-view
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-uart-guarded-result-ports-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-uart-core-clock (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-uart-response-edge-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 1)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 1)))

(defthm fq468-g50-head-uart-wait-captures-the-shell-token-on-its-acceptance-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (uart (fq468-g50-head-uart-result-view))
         (token (fq468-projection-tile-pin 'token shell k outs)))
    (implies (and (fq468-g50-head-uart-route-sample k envs outs)
                  (fq468-g50-head-uart-core-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'release shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase uart k outs) 2)
                  (equal (fq468-projection-tile-pin 'clear-pending uart k outs) 0))
             (and (fq468-uart-accepted-token-capture token uart k outs)
                  (equal (fq468-projection-tile-pin 'response-kind uart (+ 2 k) outs) 129)
                  (equal (fq468-projection-tile-pin 'response-crc uart (+ 2 k) outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-head-accepted-shell-token-enters-the-live-uart-result-pins
                 (:instance fq468-g50-uart-wait-captures-the-owned-step-reply
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-uart-core-clock fq468-g50-head-uart-result-view
                            fq468-uart-accepted-token-capture fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-uart-response-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)
