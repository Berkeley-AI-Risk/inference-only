(in-package "SV")

(include-book "head-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-publication-view ()
  (let ((shell (fq468-head-shell-clock-fsm-output-map)))
    (list (cons 'phase (cdr (hons-get 'phase-seen shell)))
          (cons 'reset-n (cdr (hons-get 'rl-seen shell)))
          (cons 'clear (cdr (hons-get 'clear-seen shell)))
          (cons 'fault (cdr (hons-get 'fail-seen shell)))
          (cons 'locked (cdr (hons-get 'lk-seen shell)))
          (cons 'tape (cdr (hons-get 'tape-seen (fq468-head-tape-edge-fsm-output-map))))
          (cons 'tape-count (cdr (hons-get 'count-seen shell)))
          (cons 'generated-token (cdr (hons-get 'gt-seen shell)))
          (cons 'head-result-valid (cdr (hons-get 'extra-seen shell)))
          (cons 'head-done-seen (cdr (hons-get 'ds-seen shell)))
          (cons 'head-done-transfer (cdr (hons-get 'done-transfer shell)))
          (cons 'winner-seen (cdr (hons-get 'ws-seen shell)))
          (cons 'winner-transfer (cdr (hons-get 'winner-transfer shell)))
          (cons 'held-winner (cdr (hons-get 'held-seen shell)))
          (cons 'winner-token (cdr (hons-get 'of-seen shell)))
          (cons 'append-transfer (cdr (hons-get 'append shell)))
          (cons 'generated-commit (cdr (hons-get 'commit shell)))
          (cons 'token-ready (cdr (hons-get 'ready-seen shell)))
          (cons 'token-valid (cdr (hons-get 'valid shell)))
          (cons 'token (cdr (hons-get 'token shell)))
          (cons 'token-transfer (cdr (hons-get 'release shell))))))

(defund fq468-g50-head-shell-clock-environment (k envs outs)
  (and (natp k) (<= (+ k 3) (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-shell-clock-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))))

(defund fq468-g50-head-shell-live-clock (k envs outs)
  (let ((shell (fq468-head-shell-clock-fsm-output-map)))
    (and (fq468-g50-head-shell-clock-environment k envs outs)
         (equal (fq468-projection-tile-pin 'rl-seen shell k outs) 1)
         (equal (fq468-projection-tile-pin 'rr-seen shell (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'ra-seen shell (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'lk-seen shell k outs) 1)
         (equal (fq468-projection-tile-pin 'fail-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'up-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'cf-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'lf-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'wd-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'puf-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'prf-seen shell k outs) 0))))

; Clock and data qualification precede the claim about the offered winner.
(defund fq468-g50-head-publication-input-sample (k envs outs)
  (let* ((shell (fq468-head-shell-clock-fsm-output-map))
         (phase (fq468-projection-tile-pin 'phase-seen shell k outs))
         (winner-seen (fq468-projection-tile-pin 'ws-seen shell k outs))
         (winner-valid (fq468-projection-tile-pin 'wv-seen shell k outs))
         (offer (fq468-projection-tile-pin 'of-seen shell k outs)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (fq468-g50-head-tape-environment k envs outs)
         (fq468-g50-head-tape-rails-fit k outs)
         (equal (fq468-projection-tile-pin 'extra-seen shell k outs) 0)
         (case phase
           (21
            (and (unsigned-byte-p 1 winner-seen) (unsigned-byte-p 1 winner-valid)
                 (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen shell k outs))
                 (unsigned-byte-p 1 (fq468-projection-tile-pin 'dv-seen shell k outs))
                 (unsigned-byte-p 12 (fq468-projection-tile-pin 'held-seen shell k outs))
                 (unsigned-byte-p 12 (fq468-projection-tile-pin 'gt-seen shell k outs))
                 (unsigned-byte-p 12 offer)))
           (22 (unsigned-byte-p 1 (fq468-projection-tile-pin 'ready-seen shell k outs)))
           (otherwise nil)))))

(defund fq468-g50-head-publication-needs-winner (k outs)
  (let ((shell (fq468-head-shell-clock-fsm-output-map)))
    (and (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 21)
         (equal (fq468-projection-tile-pin 'ws-seen shell k outs) 0)
         (equal (fq468-projection-tile-pin 'wv-seen shell k outs) 1))))

(defund fq468-g50-head-publication-sample (winner k envs outs)
  (and (fq468-g50-head-publication-input-sample k envs outs)
       (implies (fq468-g50-head-publication-needs-winner k outs)
                (equal (fq468-projection-tile-pin 'of-seen (fq468-head-shell-clock-fsm-output-map) k outs)
                       winner))))

(local
 (defthm fq468-head-tape-count-fits-the-native-register
   (implies (and (natp x) (< x 2049))
            (and (unsigned-byte-p 12 x) (unsigned-byte-p 12 (+ 1 x))))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local
 (defthm fq468-head-vocabulary-id-fits-the-native-token-register
   (implies (and (natp x) (< x 4019))
            (unsigned-byte-p 12 x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local
 (defthm fq468-head-known-bit-is-zero-exactly-when-it-is-not-one
   (implies (unsigned-byte-p 1 x)
            (equal (equal x 0) (not (equal x 1))))
   :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local
 (defthm fq468-head-terminal-commit-installs-the-selected-token
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view))
          (raw (fq468-head-shell-clock-fsm-output-map))
          (selected (fq468-projection-tile-pin 'selected raw k outs)))
     (implies (and (fq468-g50-head-tape-environment k envs outs)
                   (fq468-g50-head-tape-rails-fit k outs)
                   (natp slot) (< slot 2049)
                   (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                   (unsigned-byte-p 12 selected)
                   (equal (fq468-projection-tile-pin 'append-transfer shell k outs) 0)
                   (equal (fq468-projection-tile-pin 'generated-commit shell k outs) 1))
              (equal (fq468-head-tape-word slot shell (+ 2 k) outs) selected)))
   :hints (("Goal"
            :use fq468-g50-head-tape-writes-and-holds-the-watched-slot-on-the-native-clock
            :in-theory (e/d (fq468-g50-head-publication-view fq468-projection-tile-pin
                             fq468-head-tape-word fq468-g50-head-tape-packed-word)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                             nth nthcdr fix acl2::zp-open unsigned-byte-p integer-range-p
                             fq468-g50-head-tape-environment fq468-g50-head-tape-rails-fit
                             fq468-tape-slot-bits))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-terminal-sample-establishes-the-publication-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (fq468-g50-head-publication-sample winner k envs outs)
                  (fq468-head-publication-ranked winner slot shell k outs))
             (fq468-head-publication-clock winner slot shell k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-terminal-acknowledgements-authorize-the-selected-token
                            (base-cycle k))
                 (:instance fq468-g50-head-terminal-clock-retains-acknowledgements-or-opens-token-hold
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 fq468-head-terminal-commit-installs-the-selected-token)
           :in-theory (e/d (fq468-g50-head-publication-sample fq468-g50-head-publication-input-sample
                            fq468-g50-head-publication-needs-winner fq468-g50-head-shell-live-clock
                            fq468-g50-head-shell-clock-environment
                            fq468-g50-head-publication-view fq468-projection-tile-pin
                            fq468-head-publication-clock fq468-head-publication-ranked
                            fq468-head-tape-word fq468-g50-head-tape-packed-word)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            nth nthcdr fix acl2::zp-open unsigned-byte-p integer-range-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints fq468-g50-head-tape-environment
                            fq468-g50-head-tape-rails-fit fq468-tape-slot-bits))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-hold-sample-establishes-the-publication-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 22)
                  (fq468-g50-head-publication-sample winner k envs outs)
                  (fq468-head-publication-ranked winner slot shell k outs))
             (fq468-head-publication-clock winner slot shell k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-public-token-holds-and-retires-without-a-second-append
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 fq468-g50-head-tape-keeps-the-watched-slot-without-an-admission)
           :in-theory (e/d (fq468-g50-head-publication-sample fq468-g50-head-publication-input-sample
                            fq468-g50-head-publication-needs-winner fq468-g50-head-shell-live-clock
                            fq468-g50-head-shell-clock-environment
                            fq468-g50-head-publication-view fq468-projection-tile-pin
                            fq468-head-publication-clock fq468-head-publication-ranked
                            fq468-head-tape-word fq468-g50-head-tape-packed-word)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            nth nthcdr fix acl2::zp-open unsigned-byte-p integer-range-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints fq468-g50-head-tape-environment
                            fq468-g50-head-tape-rails-fit fq468-tape-slot-bits))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-result-and-publication-views-share-the-last-transfer
   (equal (fq468-projection-tile-pin 'head-last-transfer (fq468-g50-head-shell-view) k outs)
          (fq468-projection-tile-pin 'last-seen (fq468-head-shell-clock-fsm-output-map) k outs))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(defthm fq468-g50-head-last-row-establishes-the-publication-entry
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (raw (fq468-head-shell-clock-fsm-output-map))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (natp slot) (< slot 2049)
                  (fq468-g50-head-shell-live-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 20)
                  (equal (fq468-projection-tile-pin 'head-last-transfer (fq468-g50-head-shell-view) k outs) 1)
                  (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen raw k outs))
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'dv-seen raw k outs))
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'held-seen raw k outs))
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'gt-seen raw k outs)))
             (and (fq468-head-publication-ranked winner slot shell (+ 2 k) outs)
                  (equal (fq468-projection-tile-pin 'phase shell (+ 2 k) outs) 21)
                  (equal (fq468-projection-tile-pin 'winner-seen shell (+ 2 k) outs) 0)
                  (equal (fq468-projection-tile-pin 'head-done-seen shell (+ 2 k) outs)
                         (if (or (equal (fq468-projection-tile-pin 'ds-seen raw k outs) 1)
                                 (equal (fq468-projection-tile-pin 'dv-seen raw k outs) 1))
                             1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-head-result-and-publication-views-share-the-last-transfer
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-final-row-opens-the-terminal-acknowledgements
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                            fq468-g50-head-publication-view
                            fq468-head-publication-ranked fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            nth nthcdr fix acl2::zp-open unsigned-byte-p integer-range-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints))
           :do-not-induct t))
  :rule-classes nil)
