(in-package "SV")

(include-book "head-selector-native-winner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-shell-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(make-event
 (b* ((svtv-data (svtv-data-set-design *g50-board-design* svtv-data))
      ((mv err svtv-data) (svtv-data-maybe-compute-flatten svtv-data))
      ((when err) (mv err nil state svtv-data))
      ((mv err contacts)
       (svtv-data-namemap->lhsmap
        '((winner-valid . "u_machine.u_machine.u_token_shell.argmax_winner_valid")
          (winner-id . "u_machine.u_machine.u_token_shell.argmax_winner_token")
          (winner-ready . "u_machine.u_machine.u_token_shell.argmax_winner_ready"))
        svtv-data))
      ((when err) (mv err nil state svtv-data)))
   (mv nil (list 'defconst '*fq468-head-shell-winner-contacts* (list 'quote contacts))
       state svtv-data)))

(defund fq468-g50-head-shell-winner-view ()
  (list (list 'winner-valid (cdr (assoc-equal 'winner-valid *fq468-head-shell-winner-contacts*)))
        (list 'winner-id (cdr (assoc-equal 'winner-id *fq468-head-shell-winner-contacts*)))
        (list 'winner-ready (cdr (assoc-equal 'winner-ready *fq468-head-shell-winner-contacts*)))))

(defthm fq468-g50-head-shell-and-selector-share-the-winner-handshake-wires
  (let ((shell (fq468-g50-head-shell-winner-view))
        (selector (fq468-head-argmax-clock-fsm-output-map)))
    (and (equal (cadr (hons-get 'winner-valid shell)) (cadr (hons-get 'winner-valid selector)))
         (equal (cadr (hons-get 'winner-id shell)) (cadr (hons-get 'winner-id selector)))
         (equal (cadr (hons-get 'winner-ready shell)) (cadr (hons-get 'wr-seen selector)))))
  :rule-classes nil)

(defthm fq468-g50-head-shell-sees-the-retired-model-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-shell-winner-view))
         (end (+ k (* 2 n)))
         (token (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax end outs) 4))
                  (fq468-g50-head-selector-environment end envs outs)
                  (fq468-g50-head-selector-live-sample end outs)
                  (fq468-g50-head-winner-registers-known end outs))
             (and (natp token) (< token 4019)
                  (equal (fq468-projection-tile-pin 'winner-valid shell end outs) 1)
                  (equal (fq468-projection-tile-pin 'winner-id shell end outs) token))))
  :hints (("Goal"
           :use fq468-g50-head-retired-model-scan-offers-the-greedy-token
           :in-theory (e/d (fq468-projection-tile-pin fq468-g50-head-argmax-clock-view
                            fq468-g50-head-shell-winner-view)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                             fq468-head-model-selector-scan fq468-head-model-winner))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-shell-first-winner-sample (k envs outs)
  (let ((shell (fq468-head-shell-clock-fsm-output-map)))
    (and (natp k) (<= (+ k 3) (len envs))
         (lhprobe-constraintlist-overridemux-eval (fq468-head-shell-clock-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
         (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 21)
         (equal (fq468-projection-tile-pin 'clear-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'lk-seen shell k outs) 1)
         (equal (fq468-projection-tile-pin 'fail-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'up-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'cf-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'ws-seen shell k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'dv-seen shell k outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'held-seen shell k outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'count-seen shell k outs)))))

(defthm fq468-g50-head-shell-accepts-the-model-winner-and-enables-its-commit
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (end (+ k (* 2 n)))
         (token (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax end outs) 4))
                  (fq468-g50-head-selector-environment end envs outs)
                  (fq468-g50-head-selector-live-sample end outs)
                  (fq468-g50-head-winner-registers-known end outs)
                  (fq468-g50-head-shell-first-winner-sample end envs outs))
             (and (equal (fq468-projection-tile-pin 'winner-transfer shell end outs) 1)
                  (equal (fq468-projection-tile-pin 'append shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'selected shell end outs) token)
                  (equal (fq468-projection-tile-pin 'commit shell end outs)
                         (if (and (or (equal (fq468-projection-tile-pin 'ds-seen shell end outs) 1)
                                      (equal (fq468-projection-tile-pin 'dv-seen shell end outs) 1))
                                  (< (fq468-projection-tile-pin 'count-seen shell end outs) 2049))
                             1 0)))))
  :hints (("Goal"
           :use (fq468-g50-head-shell-sees-the-retired-model-token
                 (:instance fq468-g50-head-terminal-acknowledgements-authorize-the-selected-token
                            (base-cycle (+ k (* 2 n)))))
           :in-theory (e/d (fq468-g50-head-shell-first-winner-sample fq468-projection-tile-pin
                            fq468-g50-head-shell-winner-view unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints
                            fq468-head-model-selector-scan fq468-head-model-winner))
           :do-not-induct t))
  :rule-classes nil)
