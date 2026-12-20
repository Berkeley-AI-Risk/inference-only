(in-package "SV")

(include-book "head-tape-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-winner-handoff" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-tape-environment (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-tape-edge-fsm-constraints)
                                                (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(defund fq468-g50-head-tape-packed-word (slot k outs)
  (fq468-tape-slot-bits slot (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                                      k outs)))

(defund fq468-g50-head-tape-rails-fit (k outs)
  (let ((tape (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map) k outs)))
    (and (unsigned-byte-p 24588 (4vec->upper tape))
         (unsigned-byte-p 24588 (4vec->lower tape)))))

(local
 (defthm fq468-head-tape-reconstruct-watched-rails
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defthm fq468-g50-head-tape-writes-and-holds-the-watched-slot-on-the-native-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (pins (fq468-head-tape-edge-fsm-output-map))
         (count (fq468-projection-tile-pin 'count-seen pins k outs))
         (commit (fq468-projection-tile-pin 'commit-seen pins k outs))
         (token (fq468-projection-tile-pin 'token-seen pins k outs))
         (prior (fq468-g50-head-tape-packed-word slot k outs))
         (write (and (equal commit 1) (equal slot count))))
    (implies (and (fq468-g50-head-tape-environment k envs outs)
                  (fq468-g50-head-tape-rails-fit k outs)
                  (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'append-seen pins k outs) 0)
                  (unsigned-byte-p 12 count) (unsigned-byte-p 12 token)
                  (unsigned-byte-p 1 commit) (or (equal commit 0) (< count 2049))
                  (or write (integerp prior)))
             (equal (fq468-g50-head-tape-packed-word slot (+ 2 k) outs)
                    (if write token prior))))
  :hints (("Goal"
           :use ((:instance fq468-g50-native-tape-commit-installs-the-token-at-the-pre-edge-count
                            (base-cycle k) (base-cycle+2 (+ k 2))
                            (hi (4vec->upper
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm))))))
                 (:instance fq468-g50-native-tape-holds-the-unselected-watched-word
                            (base-cycle k) (base-cycle+2 (+ k 2))
                            (hi (4vec->upper
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-head-tape-environment fq468-g50-head-tape-packed-word
                            fq468-g50-head-tape-rails-fit fq468-projection-tile-pin fq468-tape-slot-bits)
                           (fsm-eval g50-candidate-board-fsm 4vec->upper 4vec->lower
                            lhs-eval-zx 4vec-part-select unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-tape-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-tape-keeps-the-watched-slot-without-an-admission
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (pins (fq468-head-tape-edge-fsm-output-map))
         (prior (fq468-g50-head-tape-packed-word slot k outs)))
    (implies (and (fq468-g50-head-tape-environment k envs outs)
                  (fq468-g50-head-tape-rails-fit k outs)
                  (natp slot) (< slot 2049) (integerp prior)
                  (equal (fq468-projection-tile-pin 'append-seen pins k outs) 0)
                  (equal (fq468-projection-tile-pin 'commit-seen pins k outs) 0))
             (equal (fq468-g50-head-tape-packed-word slot (+ 2 k) outs) prior)))
  :hints (("Goal"
           :use ((:instance fq468-g50-native-tape-holds-the-watched-word-without-admission
                            (base-cycle k) (base-cycle+2 (+ k 2))
                            (hi (4vec->upper
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                            (lo (4vec->lower
                                 (fq468-projection-tile-pin 'tape-seen (fq468-head-tape-edge-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (e/d (fq468-g50-head-tape-environment fq468-g50-head-tape-packed-word
                            fq468-g50-head-tape-rails-fit fq468-projection-tile-pin fq468-tape-slot-bits)
                           (fsm-eval g50-candidate-board-fsm 4vec->upper 4vec->lower
                            lhs-eval-zx 4vec-part-select unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-tape-edge-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-shell-and-tape-view-observe-the-same-write-pins
  (let ((shell (fq468-head-shell-clock-fsm-output-map))
        (tape (fq468-head-tape-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'count-seen shell)) (cadr (hons-get 'count-seen tape)))
         (equal (cadr (hons-get 'commit shell)) (cadr (hons-get 'commit-seen tape)))
         (equal (cadr (hons-get 'selected shell)) (cadr (hons-get 'token-seen tape)))
         (equal (cadr (hons-get 'append shell)) (cadr (hons-get 'append-seen tape)))))
  :rule-classes nil)

(defthm fq468-g50-head-first-winner-commit-writes-the-retired-model-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-head-shell-clock-fsm-output-map))
         (end (+ k (* 2 n)))
         (count (fq468-projection-tile-pin 'count-seen shell end outs))
         (token (hc-tuple-id (fq468-head-model-winner xs input-exp image)))
         (prior (fq468-g50-head-tape-packed-word slot end outs)))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax end outs) 4))
                  (fq468-g50-head-selector-environment end envs outs)
                  (fq468-g50-head-selector-live-sample end outs)
                  (fq468-g50-head-winner-registers-known end outs)
                  (fq468-g50-head-shell-first-winner-sample end envs outs)
                  (or (equal (fq468-projection-tile-pin 'ds-seen shell end outs) 1)
                      (equal (fq468-projection-tile-pin 'dv-seen shell end outs) 1))
                  (< count 2049)
                  (fq468-g50-head-tape-environment end envs outs)
                  (fq468-g50-head-tape-rails-fit end outs)
                  (natp slot) (< slot 2049) (or (equal slot count) (integerp prior)))
             (equal (fq468-g50-head-tape-packed-word slot (+ 2 end) outs)
                    (if (equal slot count) token prior))))
  :hints (("Goal"
           :use (fq468-g50-head-shell-accepts-the-model-winner-and-enables-its-commit
                 (:instance fq468-g50-head-tape-writes-and-holds-the-watched-slot-on-the-native-clock
                            (k (+ k (* 2 n))))
                 (:instance fq468-g50-head-shell-sees-the-retired-model-token))
           :in-theory (e/d (fq468-g50-head-shell-first-winner-sample fq468-projection-tile-pin
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            fq468-head-model-selector-scan fq468-head-model-winner
                            fq468-g50-head-tape-packed-word fq468-g50-head-tape-rails-fit
                            fq468-g50-head-tape-environment
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)
