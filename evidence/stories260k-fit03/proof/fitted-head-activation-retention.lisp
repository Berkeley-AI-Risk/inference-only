(in-package "SV")
(include-book "fitted-head-activation-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

; Qualify the data and column reached by each final-normalization store.
(defthmd ts-head-activation-eval-age-end
  (implies (unsigned-byte-p 3 (svex-eval (ts-head-clock-field :age) env))
           (equal (svex-eval (ts-head-clock-column-end) env)
                  (if (equal (svex-eval (ts-head-clock-field :age) env) 7) -1 0)))
  :hints (("Goal" :in-theory (e/d (ts-head-clock-column-end svex-eval svexlist-eval
                                   svex-apply 4vec-===)
                                  (ts-head-clock-field))
           :do-not-induct t)))

(defthmd ts-head-activation-eval-store-term
  (implies (unsigned-byte-p 3 (svex-eval (ts-head-clock-field :age) env))
           (equal (svex-eval (ts-head-activation-on-store form) env)
                  (if (equal (svex-eval (ts-head-clock-field :age) env) 7)
                      (svex-eval form env) 0)))
  :hints (("Goal" :use ts-head-activation-eval-age-end
           :in-theory (e/d (ts-head-activation-on-store svex-eval svexlist-eval
                            svex-apply 4vec-?* 3vec-?*)
                           (ts-head-clock-column-end ts-head-clock-field))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-qualified-store-address
  (implies (and (ts-head-activation-phase-p 97 env)
                (equal (svex-eval (ts-head-clock-field :age) env) 7))
           (equal (svex-eval (ts-head-activation-write-base) env)
                  (* 16 (svex-eval (ts-head-clock-field :row) env))))
  :hints (("Goal"
           :use (ts-head-activation-normalizer-addresses-the-output-column
                 (:instance ts-head-activation-eval-store-term
                            (form (ts-head-activation-write-base)))
                 (:instance ts-head-activation-eval-store-term
                            (form (svex-call 'concat (list 4 0 (ts-head-clock-field :row)))))
                 (:instance ts-head-activation-concat-of-low-six-is-16-times-column
                            (col (svex-eval (ts-head-clock-field :row) env))))
           :in-theory (union-theories '(ts-head-activation-phase-p ts-head-activation-store-address
                                        ts-head-activation-reference-store-address
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        (:e equal) (:e natp) (:e bitp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-qualified-normalizer-enable
  (implies (ts-head-activation-phase-p 97 env)
           (equal (svex-eval (ts-head-activation-write-enable) env)
                  (if (equal (svex-eval (ts-head-clock-field :age) env) 7) 1 0)))
  :hints (("Goal"
           :use (ts-head-activation-normalizer-enables-only-the-store
                 (:instance ts-head-activation-eval-store-term (form 1)))
           :in-theory (union-theories '(ts-head-activation-phase-p ts-head-activation-on-store
                                        ts-head-activation-normalizer-write-strobe
                                        ts-row-eval-of-integer (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-normalizer-store-updates-one-column
  (let* ((env (ts-row-edge-env rst rx prior))
         (age (svex-eval (ts-head-clock-field :age) env))
         (row (svex-eval (ts-head-clock-field :row) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-activation-phase-p 97 env)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off))
             (equal (ts-head-activation-memory-lane probe off (ts-row-state-after prior (list rst rx)))
                    (if (and (equal age 7) (equal probe row))
                        (4vec-concat 1 (svex-eval (nth off (ts-head-activation-write-data)) env) 0)
                      (ts-head-activation-memory-lane probe off prior)))))
  :hints (("Goal" :use ((:instance ts-head-activation-qualified-normalizer-enable
                                   (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-activation-qualified-store-address
                                   (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-activation-write-edge-changes-only-the-addressed-column
                                   (column (svex-eval (ts-head-clock-field :row)
                                                      (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-head-activation-phase-p (:e bitp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; PC 98 and PC 99 preserve the activation frame over their live prefixes.
(defun ts-head-activation-post-normalizer-position-p (pc env pos)
  (case pc
    (98 (ts-head-entry-clear-at-position-p env pos))
    (99 (and (ts-head-clock-live-mac-p env) (equal pos (ts-head-clock-position env))))
    (otherwise nil)))

(defun ts-head-activation-post-normalizer-window-p (pc history prior pos)
  (case pc
    (98 (ts-head-entry-live-clear-window-p history prior pos))
    (99 (ts-head-clock-uncanceled-window-p history prior pos))
    (otherwise nil)))

(defthmd ts-head-activation-position-disables-the-write-port
  (implies (ts-head-activation-post-normalizer-position-p pc env pos)
           (equal (svex-eval (ts-head-activation-write-enable) env) 0))
  :hints (("Goal" :cases ((equal pc 98) (equal pc 99))
           :use (ts-head-activation-live-head-does-not-write-the-frame
                 ts-head-activation-clear-pass-does-not-write-the-frame)
           :in-theory (union-theories '(ts-head-activation-post-normalizer-position-p
                                        ts-head-entry-clear-at-position-p ts-head-entry-eligible-p
                                        ts-head-activation-phase-p ts-head-activation-no-write
                                        ts-row-eval-of-integer (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-post-normalizer-window-supplies-the-next-edge
  (implies (and (consp history)
                (ts-head-activation-post-normalizer-window-p pc history prior pos))
           (let ((next (ts-row-state-after prior (car history))))
             (and (bitp (caar history)) (bitp (cadar history))
                  (ts-head-activation-post-normalizer-window-p pc (cdr history) next (1+ pos))
                  (implies (consp (cdr history))
                           (and (if (equal pc 98) (< pos 4095) (< pos 262143))
                                (equal (svex-eval (ts-control-cancel-form)
                                                  (ts-row-edge-env (caadr history) (cadadr history) next))
                                       0))))))
  :hints (("Goal" :cases ((equal pc 98) (equal pc 99))
           :expand ((ts-head-entry-live-clear-window-p history prior pos)
                    (ts-head-clock-uncanceled-window-p history prior pos)
                    (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))
                    (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))
           :in-theory (e/d (ts-head-activation-post-normalizer-window-p)
                           (ts-head-entry-live-clear-window-p ts-head-clock-uncanceled-window-p
                            ts-row-edge-env ts-row-state-after ts-control-cancel-form svex-eval
                            (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-activation-post-normalizer-position-advances
  (let* ((prior-edge (ts-row-edge-env (caar history) (cadar history) prior))
         (next (ts-row-state-after prior (car history)))
         (next-edge (ts-row-edge-env (caadr history) (cadadr history) next)))
    (implies (and (consp history) (consp (cdr history))
                  (ts-head-activation-post-normalizer-window-p pc history prior pos)
                  (ts-head-activation-post-normalizer-position-p pc prior-edge pos))
             (ts-head-activation-post-normalizer-position-p pc next-edge (1+ pos))))
  :hints (("Goal"
           :cases ((equal pc 98) (equal pc 99))
           :use (ts-head-activation-post-normalizer-window-supplies-the-next-edge
                 (:instance ts-head-entry-live-clear-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history)))
                 (:instance ts-head-clock-live-next-position-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history))))
           :in-theory (union-theories '(ts-head-activation-post-normalizer-position-p
                                        (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-activation-preservation-induction (history prior pos)
  (if (endp history) (list prior pos)
    (ts-head-activation-preservation-induction
      (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))

(defthmd ts-head-activation-column-ignores-framing
  (implies (unsigned-byte-p 6 column)
           (equal (4vec-part-select (* 16 column) 16 (4vec-concat 16384 word 0))
                  (4vec-part-select (* 16 column) 16 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-activation-post-normalizer-clock-preserves-the-word
  (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 6 probe)
                (ts-head-activation-post-normalizer-position-p pc (ts-row-edge-env rst rx prior) pos))
           (equal (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx)))
                  (ts-head-activation-column-word probe prior)))
  :hints (("Goal"
           :use ((:instance ts-head-activation-position-disables-the-write-port
                            (env (ts-row-edge-env rst rx prior)))
                 ts-head-activation-write-clock-is-the-physical-update
                 (:instance ts-head-activation-write-syntax-denotes-the-port
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-activation-register-is-observed-from-the-physical-state
                            (name "ram_MEM"))
                 (:instance ts-head-activation-column-ignores-framing
                            (column probe)
                            (word (svex-eval (ts-head-activation-current-register "ram_MEM")
                                             (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-head-activation-column-word (:e member-equal) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-clear-and-head-prefixes-preserve-the-word
  (implies (and (unsigned-byte-p 6 probe)
                (ts-head-activation-post-normalizer-window-p pc history prior pos)
                (implies (consp history)
                         (ts-head-activation-post-normalizer-position-p
                          pc (ts-row-edge-env (caar history) (cadar history) prior) pos)))
           (equal (ts-head-activation-column-word probe (ts-row-replay history prior))
                  (ts-head-activation-column-word probe prior)))
  :hints (("Goal"
           :induct (ts-head-activation-preservation-induction history prior pos)
           :in-theory (union-theories '((:induction ts-head-activation-preservation-induction)
                                        ts-row-replay car-cons cdr-cons (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-activation-post-normalizer-window-supplies-the-next-edge
                 ts-head-activation-post-normalizer-position-advances
                 (:instance ts-head-activation-post-normalizer-clock-preserves-the-word
                            (rst (caar history)) (rx (cadar history)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history))))
           :in-theory (union-theories '(ts-row-replay car-cons cdr-cons
                                        (:e consp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory)))))

; Read the retained frame through the exact fitted multiplier operand.
(defthmd ts-head-activation-issued-word-is-from-the-completed-frame
  (let* ((head-start (ts-row-replay clear-prefix frame))
         (before-read (ts-row-replay head-prefix head-start))
         (post-read (ts-row-state-after before-read (list rst0 rx0)))
         (read (ts-row-edge-env rst0 rx0 before-read))
         (hold (ts-row-edge-env rst1 rx1 post-read))
         (issue (ts-row-edge-env rst2 rx2 (ts-row-state-after post-read (list rst1 rx1))))
         (column (svex-eval (ts-head-clock-field :column) read))
         (clear-entry (ts-row-edge-env (caar clear-prefix) (cadar clear-prefix) frame))
         (mac-entry (ts-row-edge-env (caar head-prefix) (cadar head-prefix) head-start)))
    (implies (and (implies (consp clear-prefix) (ts-head-entry-clear-at-position-p clear-entry clear-pos))
                  (ts-head-entry-live-clear-window-p clear-prefix frame clear-pos)
                  (implies (consp head-prefix)
                           (and (ts-head-clock-live-mac-p mac-entry)
                                (equal head-pos (ts-head-clock-position mac-entry))))
                  (ts-head-clock-uncanceled-window-p head-prefix head-start head-pos)
                  (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                  (ts-head-clock-live-mac-p read) (ts-head-clock-live-mac-p hold)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0))
             (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                    (ts-head-activation-column-word column frame))))
  :hints (("Goal"
           :use ((:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 98) (history clear-prefix) (prior frame) (pos clear-pos)
                            (probe (svex-eval (ts-head-clock-field :column)
                                              (ts-row-edge-env rst0 rx0
                                                (ts-row-replay head-prefix (ts-row-replay clear-prefix frame))))))
                 (:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 99) (history head-prefix) (prior (ts-row-replay clear-prefix frame)) (pos head-pos)
                            (probe (svex-eval (ts-head-clock-field :column)
                                              (ts-row-edge-env rst0 rx0
                                                (ts-row-replay head-prefix (ts-row-replay clear-prefix frame))))))
                 (:instance ts-head-activation-addressed-word-reaches-the-age-two-multiplier
                            (prior (ts-row-replay head-prefix (ts-row-replay clear-prefix frame)))))
           :in-theory (union-theories '(ts-head-activation-post-normalizer-position-p
                                        ts-head-activation-post-normalizer-window-p
                                        ts-head-clock-live-mac-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
