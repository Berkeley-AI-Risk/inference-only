(in-package "SV")
(include-book "fitted-head-logit-fold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Connect sampled prefixes and indexed environments to the clock cursor.

(defun ts-head-logit-prefix-induction (history prior pos)
  (if (endp history) (list prior pos)
    (ts-head-logit-prefix-induction (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))

(defun ts-head-logit-entry-env (history prior next-rst next-rx)
  (if (endp history) (ts-row-edge-env next-rst next-rx prior)
    (ts-row-edge-env (caar history) (cadar history) prior)))

(defthmd ts-head-logit-prefix-advances-the-actual-position
  (let* ((first (ts-head-logit-entry-env history prior next-rst next-rx))
         (after (ts-row-edge-env next-rst next-rx (ts-row-replay history prior))))
    (implies (and (natp pos) (< (+ pos (len history)) 262144)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p history prior pos)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (ts-head-clock-live-mac-p after)
                  (equal (ts-head-clock-position after) (+ pos (len history))))))
  :hints (("Goal" :induct (ts-head-logit-prefix-induction history prior pos)
           :in-theory (union-theories '((:induction ts-head-logit-prefix-induction)
                                        ts-head-logit-entry-env ts-row-replay len
                                        (:e binary-+) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-activation-post-normalizer-window-supplies-the-next-edge (pc 99))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car history)))
                 (:instance ts-head-clock-live-next-position-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (if (consp (cdr history)) (caadr history) next-rst))
                            (next-rx (if (consp (cdr history)) (cadadr history) next-rx))))
           :in-theory (e/d (ts-head-logit-entry-env ts-row-replay len ts-head-activation-post-normalizer-window-p)
                           (ts-head-clock-uncanceled-window-p ts-head-clock-position
                            ts-head-clock-live-mac-p ts-row-edge-env ts-row-state-after
                            svex-eval (tau-system)))
           :cases ((consp (cdr history))))
          ("Subgoal *1/1"
           :in-theory (union-theories '(ts-head-logit-entry-env ts-row-replay len
                                        natp fix-of-number (:e binary-+) (:e consp) (:e equal))
                                      (theory 'minimal-theory)))))

(defun ts-head-logit-take-induction (n pins prior pos)
  (if (or (zp n) (endp pins)) (list prior pos)
    (ts-head-logit-take-induction (1- n) (cdr pins)
                                (ts-row-state-after prior (car pins)) (1+ pos))))

(defthmd ts-head-logit-take-window-keeps-qualification
  (implies (and (natp n) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior pos))
           (ts-head-clock-uncanceled-window-p (take n pins) prior pos))
  :hints (("Goal" :induct (ts-head-logit-take-induction n pins prior pos)
           :in-theory (e/d (ts-head-clock-uncanceled-window-p take)
                           (ts-row-state-after ts-row-edge-env svex-eval
                            ts-control-cancel-form (tau-system)))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-head-logit-nth-edge-of-window-is-qualified
  (let* ((sample (nth n pins))
         (env (ts-row-edge-env (car sample) (cadr sample) (ts-row-replay (take n pins) prior))))
    (implies (and (natp n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior pos))
             (and (bitp (car sample)) (bitp (cadr sample))
                  (< (+ pos n) 262144)
                  (equal (svex-eval (ts-control-cancel-form) env) 0))))
  :hints (("Goal" :induct (ts-head-logit-take-induction n pins prior pos)
           :in-theory (e/d (ts-head-clock-uncanceled-window-p ts-row-replay take nth len)
                           (ts-row-state-after ts-row-edge-env svex-eval
                            ts-control-cancel-form (tau-system)))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-head-logit-replay-of-appended-history
  (equal (ts-row-replay (append left right) prior)
         (ts-row-replay right (ts-row-replay left prior)))
  :hints (("Goal" :induct (ts-row-replay left prior)
           :in-theory (e/d (ts-row-replay binary-append)
                           (ts-row-state-after ts-row-edge-env svex-eval (tau-system))))))

(defthmd ts-head-logit-take-successor-splits-off-one-sample
  (implies (and (natp n) (< n (len pins)))
           (equal (take (1+ n) pins)
                  (append (take n pins) (list (nth n pins)))))
  :hints (("Goal" :induct (nth n pins)
           :in-theory (enable nth take binary-append))))

(defthmd ts-head-logit-slot-state-replays-the-taken-prefix
  (implies (and (natp n) (<= n (len pins)))
           (equal (ts-head-arithmetic-slot-state n pins prior)
                  (ts-row-replay (take n pins) prior)))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (e/d (acl2::take-of-zero ts-head-logit-zero-clock-slot-state
                            (:induction ts-head-arithmetic-slot-state))
                           (nth take ts-row-replay ts-row-state-after))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-logit-take-successor-splits-off-one-sample (n (1- n)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (1- n)))
                 (:instance ts-head-logit-replay-of-appended-history
                            (left (take (1- n) pins)) (right (list (nth (1- n) pins)))))
           :in-theory (e/d (ts-row-replay) (nth take ts-head-arithmetic-slot-state ts-row-state-after)))
          ("Subgoal *1/1" :in-theory (enable ts-row-replay))))

(defthmd ts-head-logit-indexed-edge-follows-the-live-prefix
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior))
        (env (ts-head-arithmetic-slot-env n pins prior)))
    (implies (and (natp n) (< n (len pins)) (natp pos)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos))
             (and (bitp (car (nth n pins))) (bitp (cadr (nth n pins)))
                  (ts-head-clock-live-mac-p env)
                  (equal (ts-head-clock-position env) (+ pos n)))))
  :hints (("Goal" :cases ((zp n))
           :use (ts-head-logit-nth-edge-of-window-is-qualified
                 ts-head-logit-take-window-keeps-qualification
                 ts-head-logit-slot-state-replays-the-taken-prefix
                 (:instance ts-head-logit-prefix-advances-the-actual-position
                            (history (take n pins))
                            (next-rst (car (nth n pins))) (next-rx (cadr (nth n pins)))))
           :in-theory (e/d (ts-head-arithmetic-slot-env ts-head-logit-entry-env
                            ts-head-logit-zero-clock-slot-state ts-head-logit-nth-zero-is-car
                            acl2::consp-of-take acl2::car-of-take acl2::len-of-take)
                           (ts-head-arithmetic-slot-state ts-head-clock-live-mac-p
                            ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-row-edge-env ts-row-replay svex-eval ts-control-cancel-form
                            take nth (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(fgl::def-fgl-thm ts-head-logit-numeric-position-decodes-the-row-clock
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 6 column) (unsigned-byte-p 9 row))
           (let ((pos (ts-head-clock-pack-position age column row)))
             (and (equal (loghead 3 pos) age)
                  (equal (loghead 6 (logtail 3 pos)) column)
                  (equal (logtail 9 pos) row))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-clock-pack-position))))

(defthmd ts-head-logit-live-position-decodes-the-physical-cursor
  (implies (ts-head-clock-live-mac-p env)
           (let ((pos (ts-head-clock-position env)))
             (and (equal (svex-eval (ts-head-clock-field :age) env) (loghead 3 pos))
                  (equal (svex-eval (ts-head-clock-field :column) env) (loghead 6 (logtail 3 pos)))
                  (equal (svex-eval (ts-head-clock-field :row) env) (logtail 9 pos)))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-numeric-position-decodes-the-row-clock
                            (age (svex-eval (ts-head-clock-field :age) env))
                            (column (svex-eval (ts-head-clock-field :column) env))
                            (row (svex-eval (ts-head-clock-field :row) env))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-clock-position)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the physical operands from a clock index without assuming their values.

(defun ts-head-logit-position-model-index (pos)
  (logapp 6 (loghead 6 (logtail 3 pos)) (logtail 9 pos)))

(defthmd ts-head-logit-read-index-comes-from-the-packed-position
  (implies (ts-head-clock-live-mac-p env)
           (equal (ts-head-weight-model-index env)
                  (ts-head-logit-position-model-index (ts-head-clock-position env))))
  :hints (("Goal" :use ts-head-logit-live-position-decodes-the-physical-cursor
           :in-theory (union-theories '(ts-head-weight-model-index ts-head-logit-position-model-index
                                        (:e binary-*) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-nonempty-take-starts-at-the-same-clock
  (implies (consp (take n pins))
           (equal (car (take n pins)) (car pins)))
  :hints (("Goal" :in-theory (enable acl2::car-of-take acl2::consp-of-take))))

(defthmd ts-head-logit-live-window-retains-the-column-word
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (natp n) (<= n (len pins)) (unsigned-byte-p 6 probe)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos))
             (equal (ts-head-activation-column-word probe
                      (ts-head-arithmetic-slot-state n pins prior))
                    (ts-head-activation-column-word probe prior))))
  :hints (("Goal"
           :use (ts-head-logit-slot-state-replays-the-taken-prefix
                 ts-head-logit-take-window-keeps-qualification
                 (:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 99) (history (take n pins))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car ts-head-activation-post-normalizer-window-p
                                        ts-head-activation-post-normalizer-position-p
                                        ts-head-logit-nonempty-take-starts-at-the-same-clock (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-decoded-column-fits-six-bits
  (unsigned-byte-p 6 (loghead 6 (logtail 3 pos))))

(defthmd ts-head-logit-indexed-issue-reads-the-trained-weight-and-retained-frame
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (issue (ts-head-arithmetic-slot-env (+ 2 n) pins prior))
         (column (loghead 6 (logtail 3 (+ pos n))))
         (weight (svex-eval (ts-head-arithmetic-field :weight) issue)))
    (implies (and (natp n) (< (+ 2 n) (len pins)) (natp pos)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos)
                  (equal (loghead 3 (+ pos n)) 0))
             (and (unsigned-byte-p 10 weight)
                  (equal (logext 10 weight)
                         (nth (ts-head-logit-position-model-index (+ pos n)) (s14-fixed-weight-words)))
                  (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                         (ts-head-activation-column-word column prior)))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n n))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n (1+ n)))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n (+ 2 n)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n n))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n (1+ n)))
                 (:instance ts-head-logit-read-index-comes-from-the-packed-position
                            (env (ts-head-arithmetic-slot-env n pins prior)))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env n pins prior)))
                 (:instance ts-head-weight-model-coefficient-reaches-the-actual-age-two-multiplier
                            (prior (ts-head-arithmetic-slot-state n pins prior))
                            (rst0 (car (nth n pins))) (rx0 (cadr (nth n pins)))
                            (rst1 (car (nth (1+ n) pins))) (rx1 (cadr (nth (1+ n) pins)))
                            (rst2 (car (nth (+ 2 n) pins))) (rx2 (cadr (nth (+ 2 n) pins))))
                 (:instance ts-head-activation-addressed-word-reaches-the-age-two-multiplier
                            (prior (ts-head-arithmetic-slot-state n pins prior))
                            (rst0 (car (nth n pins))) (rx0 (cadr (nth n pins)))
                            (rst1 (car (nth (1+ n) pins))) (rx1 (cadr (nth (1+ n) pins)))
                            (rst2 (car (nth (+ 2 n) pins))) (rx2 (cadr (nth (+ 2 n) pins))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (prior (ts-head-arithmetic-slot-state n pins prior))
                            (pins (nth n pins)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (prior (ts-head-arithmetic-slot-state (1+ n) pins prior))
                            (pins (nth (1+ n) pins)))
                 (:instance ts-head-logit-live-window-retains-the-column-word
                            (probe (loghead 6 (logtail 3 (+ pos n))))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-decoded-column-fits-six-bits
                                        acl2::fold-consts-in-+ acl2::commutativity-of-+
                                        acl2::natp-when-gte-0
                                        (:type-prescription acl2::logtail-type)
                                        bitops::unsigned-byte-p-of-loghead
                                        natp (:e integerp) (:e unsigned-byte-p) (:e equal) (:e nfix)
                                        (:e natp) (:e <) (:e binary-+) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))
