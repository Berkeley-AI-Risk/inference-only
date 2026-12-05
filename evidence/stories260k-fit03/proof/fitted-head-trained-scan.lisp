(in-package "SV")
(include-book "fitted-head-logit-score-route"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; A live suffix keeps the clock position and the defined activation frame.

(defthmd ts-head-logit-uncanceled-suffix-follows-the-taken-prefix
  (implies (and (natp n) (natp pos) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior pos))
           (ts-head-clock-uncanceled-window-p (nthcdr n pins)
             (ts-row-replay (take n pins) prior) (+ pos n)))
  :hints (("Goal" :induct (ts-head-logit-take-induction n pins prior pos)
           :in-theory (e/d (ts-head-clock-uncanceled-window-p ts-row-replay take nthcdr)
                           (ts-row-state-after ts-row-edge-env svex-eval
                            ts-control-cancel-form (tau-system)))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
  (implies (and (natp n) (natp pos) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior pos))
           (ts-head-clock-uncanceled-window-p (nthcdr n pins)
             (ts-head-arithmetic-slot-state n pins prior) (+ pos n)))
  :hints (("Goal" :use (ts-head-logit-slot-state-replays-the-taken-prefix
                                         ts-head-logit-uncanceled-suffix-follows-the-taken-prefix)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defun-sk ts-head-logit-defined-activation-frame-p (prior)
  (forall column
          (implies (unsigned-byte-p 6 column)
                   (unsigned-byte-p 16 (ts-head-activation-column-word column prior)))))

(defthmd ts-head-logit-uncanceled-prefix-keeps-a-defined-frame
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (after (ts-head-arithmetic-slot-state n pins prior)))
    (implies (and (natp n) (<= n (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos)
                  (ts-head-logit-defined-activation-frame-p prior))
             (ts-head-logit-defined-activation-frame-p after)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-defined-activation-frame-p-necc
                            (column (ts-head-logit-defined-activation-frame-p-witness
                                     (ts-head-arithmetic-slot-state n pins prior))))
                 (:instance ts-head-logit-live-window-retains-the-column-word
                            (probe (ts-head-logit-defined-activation-frame-p-witness
                                    (ts-head-arithmetic-slot-state n pins prior)))))
           :in-theory (union-theories '(ts-head-logit-defined-activation-frame-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-head-logit-constructed-row-clock-is-decodable
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column) (unsigned-byte-p 3 age))
           (let ((pos (+ (* 512 row) (* 8 column) age)))
             (and (equal (logtail 9 pos) row)
                  (equal (loghead 6 (logtail 3 pos)) column)
                  (equal (loghead 3 pos) age)
                  (equal (ts-head-logit-position-model-index pos) (+ (* 64 row) column)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-logit-position-model-index))))

; Derive the operands, arithmetic clocks, and bridges for a scheduled row.

(fgl::def-fgl-thm ts-head-logit-age-two-and-five-more-clocks-stay-in-one-slot
  (implies (and (unsigned-byte-p 18 pos) (unsigned-byte-p 3 clock) (<= clock 5)
                (equal (loghead 3 pos) 2))
           (equal (loghead 3 (+ pos clock)) (+ 2 clock)))
  :rule-classes nil)

(defthmd ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (unsigned-byte-p 18 pos) (unsigned-byte-p 3 clock) (<= clock 5)
                  (< clock (len pins)) (equal (loghead 3 pos) 2)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos))
             (ts-head-arithmetic-slot-live-at clock pins prior)))
  :hints (("Goal"
           :use (ts-head-logit-age-two-and-five-more-clocks-stay-in-one-slot
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n clock))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env clock pins prior))))
           :in-theory (e/d (ts-head-arithmetic-slot-live-at unsigned-byte-p integer-range-p natp)
                           (ts-head-arithmetic-slot-env ts-head-clock-live-mac-p ts-head-clock-position
                            ts-head-clock-field ts-head-clock-uncanceled-window-p
                            svex-eval loghead logtail (tau-system)))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-indexed-window-qualifies-the-arithmetic-slot
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (unsigned-byte-p 18 pos) (<= 6 (len pins))
                  (equal (loghead 3 pos) 2)
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos))
             (ts-head-arithmetic-live-slot-p pins prior)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 0))
                 (:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 1))
                 (:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 2))
                 (:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 3))
                 (:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 4))
                 (:instance ts-head-logit-indexed-window-qualifies-each-clock-of-an-arithmetic-slot (clock 5)))
           :in-theory (union-theories '(ts-head-arithmetic-live-slot-p
                                        (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-head-logit-column-read-position-uses-the-model-index
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column))
           (let ((pos (+ (* 512 row) (* 8 column))))
             (and (natp pos)
                  (equal (loghead 3 pos) 0)
                  (equal (loghead 6 (logtail 3 pos)) column)
                  (equal (ts-head-logit-position-model-index pos) (+ (* 64 row) column)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-logit-position-model-index))))

(defthmd ts-head-logit-slot-operands-are-the-model-row-and-frame-column
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (pos (+ (* 512 row) (* 8 column)))
         (after-read (ts-head-arithmetic-slot-state 2 pins prior))
         (issue-pins (nthcdr 2 pins))
         (weight (ts-head-logit-issue-weight issue-pins after-read))
         (activation (ts-head-logit-issue-activation issue-pins after-read)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (<= 3 (len pins))
                  (ts-head-clock-live-mac-p first) (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos)
                  (ts-head-logit-defined-activation-frame-p prior))
             (and (unsigned-byte-p 10 weight)
                  (unsigned-byte-p 16 activation)
                  (equal (logext 10 weight) (nth (+ (* 64 row) column) (s14-fixed-weight-words)))
                  (equal activation (ts-head-activation-column-word column prior)))))
  :hints (("Goal"
           :use (ts-head-logit-column-read-position-uses-the-model-index
                 (:instance ts-head-logit-indexed-issue-reads-the-trained-weight-and-retained-frame
                            (n 0) (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 0))
                 (:instance ts-head-logit-defined-activation-frame-p-necc (column column)))
           :in-theory (union-theories '(ts-head-logit-issue-weight ts-head-logit-issue-activation
                                        (:e bitp) (:e binary-+) (:e natp) (:e integerp)
                                        (:e equal) (:e unsigned-byte-p)
                                        fix-of-number unicity-of-0 natp commutativity-of-+
                                        (:forward-chaining acl2::unsigned-byte-p-forward))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defun ts-head-logit-scheduled-row-window-p (n row column pins prior)
  (let ((pos (+ (* 512 row) (* 8 column)))
        (first (ts-head-arithmetic-slot-env 0 pins prior)))
    (and (posp n) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
         (<= (+ column n) 64) (<= (* 8 n) (len pins))
         (ts-head-clock-live-mac-p first)
         (equal (ts-head-clock-position first) pos)
         (ts-head-clock-uncanceled-window-p pins prior pos)
         (ts-head-logit-defined-activation-frame-p prior))))

(defthmd ts-head-logit-scheduled-row-position-is-in-range
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column) (unsigned-byte-p 3 age))
           (and (natp (+ (* 512 row) (* 8 column) age))
                (unsigned-byte-p 18 (+ (* 512 row) (* 8 column) age))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-head-logit-scheduled-row-first-arithmetic-slot-is-live
  (implies (ts-head-logit-scheduled-row-window-p n row column pins prior)
           (ts-head-arithmetic-live-slot-p (nthcdr 2 pins)
                                          (ts-head-arithmetic-slot-state 2 pins prior)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-scheduled-row-position-is-in-range (age 0))
                 (:instance ts-head-logit-scheduled-row-position-is-in-range (age 2))
                 (:instance ts-head-logit-constructed-row-clock-is-decodable (age 2))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 2) (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 0))
                 (:instance ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
                            (n 2) (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-indexed-window-qualifies-the-arithmetic-slot
                            (pos (+ (* 512 row) (* 8 column) 2))
                            (pins (nthcdr 2 pins)) (prior (ts-head-arithmetic-slot-state 2 pins prior))))
           :in-theory (e/d (ts-head-logit-scheduled-row-window-p acl2::len-of-nthcdr)
                           (ts-head-arithmetic-slot-env ts-head-arithmetic-slot-state
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-head-arithmetic-live-slot-p ts-head-logit-defined-activation-frame-p
                            svex-eval nthcdr loghead logtail (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-scheduled-row-suffix-starts-at-the-next-column
  (implies (and (ts-head-logit-scheduled-row-window-p n row column pins prior)
                (< 1 n))
           (ts-head-logit-scheduled-row-window-p
            (1- n) row (1+ column) (nthcdr 8 pins)
            (ts-head-arithmetic-slot-state 8 pins prior)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-scheduled-row-position-is-in-range (age 0))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 8) (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 8) (right 0))
                 (:instance ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
                            (n 8) (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-uncanceled-prefix-keeps-a-defined-frame
                            (n 8) (pos (+ (* 512 row) (* 8 column)))))
           :in-theory (e/d (ts-head-logit-scheduled-row-window-p acl2::len-of-nthcdr
                            unsigned-byte-p integer-range-p)
                           (ts-head-arithmetic-slot-env ts-head-arithmetic-slot-state
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-head-logit-defined-activation-frame-p
                            svex-eval nthcdr loghead logtail (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-scheduled-row-two-columns-cover-the-bridge
  (implies (and (ts-head-logit-scheduled-row-window-p n row column pins prior) (< 1 n))
           (and (< 7 (len pins)) (< 8 (len pins)) (< 9 (len pins)) (<= 10 (len pins)) (< column 63)))
  :hints (("Goal" :in-theory (e/d (ts-head-logit-scheduled-row-window-p posp
                                   unsigned-byte-p integer-range-p)
                                  (ts-head-arithmetic-slot-env ts-head-clock-uncanceled-window-p
                                   ts-head-logit-defined-activation-frame-p ts-head-clock-live-mac-p
                                   ts-head-clock-position (tau-system)))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-scheduled-row-bridge-is-live
  (let* ((post-read (ts-head-arithmetic-slot-state 2 pins prior))
         (issue-pins (nthcdr 2 pins)))
    (implies (and (ts-head-logit-scheduled-row-window-p n row column pins prior) (< 1 n))
             (and (ts-head-logit-bridge-live-p issue-pins post-read)
                  (< (svex-eval (ts-head-clock-field :column)
                                (ts-head-arithmetic-slot-env 5 issue-pins post-read)) 63))))
  :hints (("Goal"
           :use (ts-head-logit-scheduled-row-two-columns-cover-the-bridge
                 ts-head-logit-column-read-position-uses-the-model-index
                 (:instance ts-head-logit-constructed-row-clock-is-decodable (age 7))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n 7)
                            (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n 8)
                            (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix (n 9)
                            (pos (+ (* 512 row) (* 8 column))))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env 7 pins prior)))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 5))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 6))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 7)))
           :in-theory (union-theories '(ts-head-logit-scheduled-row-window-p ts-head-logit-bridge-live-p
                                        acl2::nth-of-nthcdr acl2::fold-consts-in-+
                                        associativity-of-+ commutativity-of-+ (:e unsigned-byte-p)
                                        (:e binary-+) (:e equal) (:e natp) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-suffix-of-two-and-eight-commutes
  (equal (nthcdr 8 (nthcdr 2 pins)) (nthcdr 2 (nthcdr 8 pins)))
  :hints (("Goal" :in-theory (e/d (acl2::nthcdr-of-nthcdr) (nthcdr)))))

(defthmd ts-head-logit-state-after-two-and-eight-commutes
  (implies (<= 10 (len pins))
           (equal (ts-head-arithmetic-slot-state 8 (nthcdr 2 pins)
                                                 (ts-head-arithmetic-slot-state 2 pins prior))
                  (ts-head-arithmetic-slot-state 2 (nthcdr 8 pins)
                                                 (ts-head-arithmetic-slot-state 8 pins prior))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-slot-state-splits-at-a-clock (left 2) (right 8))
                 (:instance ts-head-logit-slot-state-splits-at-a-clock (left 8) (right 2)))
           :in-theory (union-theories '((:e natp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-drop-two-is-cddr
  (equal (nthcdr 2 pins) (cddr pins))
  :hints (("Goal" :in-theory (enable nthcdr))))

(defthmd ts-head-logit-drop-two-then-eight-is-drop-ten
  (equal (nthcdr 8 (cddr pins)) (nthcdr 10 pins))
  :hints (("Goal"
           :use (ts-head-logit-drop-two-is-cddr
                 (:instance acl2::nthcdr-of-nthcdr (acl2::a 8) (acl2::b 2) (acl2::x pins)))
           :in-theory (union-theories '((:e binary-+) (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-logit-scheduled-window-induction (n column pins prior)
  (if (or (zp n) (equal n 1)) (list column prior)
    (ts-head-logit-scheduled-window-induction (1- n) (1+ column) (nthcdr 8 pins)
                                               (ts-head-arithmetic-slot-state 8 pins prior))))

(defthmd ts-head-logit-scheduled-row-has-qualified-columns
  (implies (ts-head-logit-scheduled-row-window-p n row column pins prior)
           (ts-head-logit-live-columns-p n (nthcdr 2 pins)
                                          (ts-head-arithmetic-slot-state 2 pins prior)))
  :hints (("Goal"
           :induct (ts-head-logit-scheduled-window-induction n column pins prior)
           :in-theory (e/d (ts-head-logit-live-columns-p ts-head-logit-scheduled-row-window-p
                            (:induction ts-head-logit-scheduled-window-induction))
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-logit-defined-activation-frame-p ts-head-logit-bridge-live-p
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-field
                            ts-head-clock-uncanceled-window-p ts-head-arithmetic-live-slot-p
                            svex-eval nth nthcdr s14-fixed-weight-words (:e s14-fixed-weight-words) (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)
          ("Subgoal *1/2"
           :expand ((ts-head-logit-live-columns-p n (nthcdr 2 pins) (ts-head-arithmetic-slot-state 2 pins prior))
                    (ts-head-logit-live-columns-p n (cddr pins) (ts-head-arithmetic-slot-state 2 pins prior)))
           :use (ts-head-logit-scheduled-row-first-arithmetic-slot-is-live
                 ts-head-logit-slot-operands-are-the-model-row-and-frame-column
                 ts-head-logit-scheduled-row-bridge-is-live
                 ts-head-logit-scheduled-row-two-columns-cover-the-bridge
                 ts-head-logit-scheduled-row-suffix-starts-at-the-next-column
                 ts-head-logit-state-after-two-and-eight-commutes)
           :in-theory (e/d (ts-head-logit-live-columns-p ts-head-logit-scheduled-row-window-p
                            ts-head-logit-suffix-of-two-and-eight-commutes
                            ts-head-logit-drop-two-then-eight-is-drop-ten)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-logit-defined-activation-frame-p ts-head-logit-bridge-live-p
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-field
                            ts-head-clock-uncanceled-window-p ts-head-arithmetic-live-slot-p
                            svex-eval nth nthcdr s14-fixed-weight-words (:e s14-fixed-weight-words) (tau-system))))
          ("Subgoal *1/1"
           :expand ((ts-head-logit-live-columns-p n (nthcdr 2 pins) (ts-head-arithmetic-slot-state 2 pins prior))
                    (ts-head-logit-live-columns-p n (cddr pins) (ts-head-arithmetic-slot-state 2 pins prior)))
           :use (ts-head-logit-scheduled-row-first-arithmetic-slot-is-live
                 ts-head-logit-slot-operands-are-the-model-row-and-frame-column)
           :in-theory (e/d (ts-head-logit-live-columns-p ts-head-logit-scheduled-row-window-p)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-logit-defined-activation-frame-p ts-head-logit-bridge-live-p
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-field
                            ts-head-clock-uncanceled-window-p ts-head-arithmetic-live-slot-p
                            svex-eval nth nthcdr s14-fixed-weight-words (:e s14-fixed-weight-words) (tau-system))))))

; The integer dot product uses the authenticated model and the preserved frame.

(defun ts-head-logit-model-row-dot (n row column frame)
  (if (zp n) 0
    (+ (* (ifix (nth (+ (* 64 row) column) (s14-fixed-weight-words)))
          (logext 16 (ts-head-activation-column-word column frame)))
       (ts-head-logit-model-row-dot (1- n) row (1+ column) frame))))

(defthmd ts-head-logit-live-prefix-leaves-the-model-row-dot-unchanged
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (natp columns) (natp column) (<= (+ column columns) 64)
                  (natp n) (<= n (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) pos)
                  (ts-head-clock-uncanceled-window-p pins prior pos))
             (equal (ts-head-logit-model-row-dot columns row column
                      (ts-head-arithmetic-slot-state n pins prior))
                    (ts-head-logit-model-row-dot columns row column prior))))
  :hints (("Goal"
           :induct (ts-head-logit-model-row-dot columns row column prior)
           :in-theory (e/d (ts-head-logit-model-row-dot)
                           (ts-head-arithmetic-slot-env ts-head-arithmetic-slot-state
                            ts-head-activation-column-word s14-fixed-weight-words
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            nth logext (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-logit-live-window-retains-the-column-word (probe column)))
           :in-theory (e/d (ts-head-logit-model-row-dot unsigned-byte-p integer-range-p)
                           (ts-head-arithmetic-slot-env ts-head-arithmetic-slot-state
                            ts-head-activation-column-word s14-fixed-weight-words
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            nth logext (tau-system))))))

(defthmd ts-head-logit-integer-dot-of-one-slot
  (equal (ts-head-logit-integer-dot 1 pins prior)
         (ts-head-logit-signed-product pins prior))
  :hints (("Goal"
           :expand ((ts-head-logit-integer-dot 1 pins prior))
           :in-theory (e/d (ts-head-logit-integer-dot)
                           (ts-head-logit-signed-product ts-head-arithmetic-slot-state nthcdr))
           :do-not-induct t)))

(defthmd ts-head-logit-scheduled-row-dot-is-the-trained-model-dot
  (implies (ts-head-logit-scheduled-row-window-p n row column pins prior)
           (equal (ts-head-logit-integer-dot n (nthcdr 2 pins)
                                               (ts-head-arithmetic-slot-state 2 pins prior))
                  (ts-head-logit-model-row-dot n row column prior)))
  :hints (("Goal"
           :induct (ts-head-logit-scheduled-window-induction n column pins prior)
           :in-theory (e/d (ts-head-logit-integer-dot ts-head-logit-model-row-dot
                            ts-head-logit-scheduled-row-window-p
                            (:induction ts-head-logit-scheduled-window-induction))
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-activation-column-word s14-fixed-weight-words (:e s14-fixed-weight-words)
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-head-logit-defined-activation-frame-p svex-eval
                            nth nthcdr logext (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)
          ("Subgoal *1/2"
           :expand ((ts-head-logit-integer-dot n (nthcdr 2 pins) (ts-head-arithmetic-slot-state 2 pins prior))
                    (ts-head-logit-integer-dot n (cddr pins) (ts-head-arithmetic-slot-state 2 pins prior)))
           :use (ts-head-logit-slot-operands-are-the-model-row-and-frame-column
                 ts-head-logit-scheduled-row-suffix-starts-at-the-next-column
                 ts-head-logit-scheduled-row-two-columns-cover-the-bridge
                 ts-head-logit-state-after-two-and-eight-commutes
                 (:instance ts-head-logit-live-prefix-leaves-the-model-row-dot-unchanged
                            (n 8) (columns (1- n)) (column (1+ column))
                            (pos (+ (* 512 row) (* 8 column)))))
           :in-theory (e/d (ts-head-logit-integer-dot ts-head-logit-model-row-dot
                            ts-head-logit-scheduled-row-window-p
                            ts-head-logit-signed-product ts-head-logit-suffix-of-two-and-eight-commutes
                            ts-head-logit-drop-two-then-eight-is-drop-ten
                            unsigned-byte-p integer-range-p)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-activation-column-word s14-fixed-weight-words (:e s14-fixed-weight-words)
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-head-logit-defined-activation-frame-p svex-eval
                            nth nthcdr logext (tau-system))))
          ("Subgoal *1/1"
           :expand ((ts-head-logit-integer-dot n (nthcdr 2 pins) (ts-head-arithmetic-slot-state 2 pins prior))
                    (ts-head-logit-integer-dot n (cddr pins) (ts-head-arithmetic-slot-state 2 pins prior)))
           :use (ts-head-logit-slot-operands-are-the-model-row-and-frame-column)
           :in-theory (e/d (ts-head-logit-integer-dot ts-head-logit-model-row-dot
                            ts-head-logit-scheduled-row-window-p ts-head-logit-signed-product
                            ts-head-logit-integer-dot-of-one-slot)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-issue-weight ts-head-logit-issue-activation
                            ts-head-activation-column-word s14-fixed-weight-words (:e s14-fixed-weight-words)
                            ts-head-clock-live-mac-p ts-head-clock-position ts-head-clock-uncanceled-window-p
                            ts-head-logit-defined-activation-frame-p svex-eval
                            nth nthcdr logext (tau-system))))))

(defthmd ts-head-logit-qualified-clear-preserves-a-defined-frame
  (let* ((first (ts-row-edge-env (caar clears) (cadar clears) frame))
         (after (ts-row-replay clears frame)))
    (implies (and (ts-head-entry-clear-at-position-p first 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-logit-defined-activation-frame-p frame))
             (ts-head-logit-defined-activation-frame-p after)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-defined-activation-frame-p-necc
                            (prior frame)
                            (column (ts-head-logit-defined-activation-frame-p-witness
                                     (ts-row-replay clears frame))))
                 (:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 98) (history clears) (prior frame) (pos 0)
                            (probe (ts-head-logit-defined-activation-frame-p-witness
                                    (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-logit-defined-activation-frame-p
                                        ts-head-activation-post-normalizer-position-p
                                        ts-head-activation-post-normalizer-window-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-row-offset-fits-the-head-window
  (implies (and (unsigned-byte-p 9 row) (<= 262144 (len pins)))
           (let ((offset (* 512 row)))
             (and (natp offset)
                  (< offset (len pins))
                  (<= (+ offset 512) (len pins))
                  (<= 512 (len (nthcdr offset pins))))))
  :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p acl2::len-of-nthcdr)
                                  (nthcdr)))))

(defthmd ts-head-logit-nth-sample-is-first-of-suffix
  (implies (natp offset)
           (equal (car (nthcdr offset pins)) (nth offset pins)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-nth-zero-is-car (xs (nthcdr offset pins)))
                 (:instance acl2::nth-of-nthcdr (acl2::n 0) (acl2::m offset) (acl2::x pins)))
           :in-theory (union-theories '(acl2::nfix-when-natp unicity-of-0 fix-of-number
                                        (:e binary-+) (:e nfix) (:e equal) natp)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-cleared-head-scan-qualifies-any-scheduled-row
  (let* ((prior (ts-row-replay clears frame))
         (offset (* 512 row))
         (first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-logit-defined-activation-frame-p frame)
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (<= 262144 (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (unsigned-byte-p 9 row))
             (ts-head-logit-scheduled-row-window-p
              64 row 0 (nthcdr offset pins) (ts-head-arithmetic-slot-state offset pins prior))))
  :hints (("Goal"
           :use (ts-head-logit-row-offset-fits-the-head-window
                 ts-head-logit-qualified-clear-preserves-a-defined-frame
                 (:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clears) (prior frame) (pos 0)
                            (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock
                            (left (* 512 row)) (right 0) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-uncanceled-prefix-keeps-a-defined-frame
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0)))
           :in-theory (union-theories '(ts-head-logit-scheduled-row-window-p ts-head-arithmetic-slot-env
                                        fix-of-number unicity-of-0 ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car ts-head-logit-nth-sample-is-first-of-suffix
                                        (:e binary-+) (:e binary-*) (:e equal) (:e posp) (:e natp)
                                        (:e unsigned-byte-p) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-qualified-clear-leaves-the-model-row-dot-unchanged
  (let ((first (ts-row-edge-env (caar clears) (cadar clears) frame)))
    (implies (and (natp columns) (natp column) (<= (+ column columns) 64)
                  (ts-head-entry-clear-at-position-p first 0)
                  (ts-head-entry-live-clear-window-p clears frame 0))
             (equal (ts-head-logit-model-row-dot columns row column (ts-row-replay clears frame))
                    (ts-head-logit-model-row-dot columns row column frame))))
  :hints (("Goal"
           :induct (ts-head-logit-model-row-dot columns row column frame)
           :in-theory (e/d (ts-head-logit-model-row-dot)
                           (ts-head-activation-column-word ts-head-entry-clear-at-position-p
                            ts-head-entry-live-clear-window-p ts-row-replay ts-row-edge-env
                            s14-fixed-weight-words (:e s14-fixed-weight-words) nth logext (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 98) (history clears) (prior frame) (pos 0) (probe column)))
           :in-theory (e/d (ts-head-logit-model-row-dot unsigned-byte-p integer-range-p
                            ts-head-activation-post-normalizer-position-p
                            ts-head-activation-post-normalizer-window-p)
                           (ts-head-activation-column-word ts-head-entry-clear-at-position-p
                            ts-head-entry-live-clear-window-p ts-row-replay ts-row-edge-env
                            s14-fixed-weight-words (:e s14-fixed-weight-words) nth logext (tau-system))))))

(defthmd ts-head-logit-cleared-head-window-derives-each-trained-dot
  (let* ((prior (ts-row-replay clears frame))
         (offset (* 512 row))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (row-pins (nthcdr offset pins))
         (row-prior (ts-head-arithmetic-slot-state offset pins prior))
         (issue-pins (nthcdr 2 row-pins))
         (issue-state (ts-head-arithmetic-slot-state 2 row-pins row-prior)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-logit-defined-activation-frame-p frame)
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (<= 262144 (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (unsigned-byte-p 9 row))
             (and (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (equal (ts-head-logit-integer-dot 64 issue-pins issue-state)
                         (ts-head-logit-model-row-dot 64 row 0 frame)))))
  :hints (("Goal"
           :use (ts-head-logit-row-offset-fits-the-head-window
                 ts-head-logit-cleared-head-scan-qualifies-any-scheduled-row
                 (:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clears) (prior frame) (pos 0)
                            (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-head-logit-scheduled-row-has-qualified-columns
                            (n 64) (column 0) (pins (nthcdr (* 512 row) pins))
                            (prior (ts-head-arithmetic-slot-state (* 512 row) pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-scheduled-row-dot-is-the-trained-model-dot
                            (n 64) (column 0) (pins (nthcdr (* 512 row) pins))
                            (prior (ts-head-arithmetic-slot-state (* 512 row) pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-live-prefix-leaves-the-model-row-dot-unchanged
                            (columns 64) (column 0) (n (* 512 row)) (pos 0)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-qualified-clear-leaves-the-model-row-dot-unchanged
                            (columns 64) (column 0)))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car
                                        (:e binary-+) (:e equal) (:e natp) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-cleared-head-scan-writes-every-model-score-at-its-clock
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (offset (* 512 row))
         (store (ts-head-arithmetic-slot-env (+ offset 511) pins prior))
         (word (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-logit-defined-activation-frame-p frame)
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (<= 262144 (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-row-offset-fits-the-head-window
                 ts-head-logit-cleared-head-scan-qualifies-any-scheduled-row
                 ts-head-logit-cleared-head-window-derives-each-trained-dot
                 (:instance ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (* 512 row)) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-take-window-keeps-qualification
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock
                            (left (* 512 row)) (right 511) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-row-window-writes-the-zero-seeded-dot-to-the-score-banks
                            (earlier-mac (take (* 512 row) pins)) (pins (nthcdr (* 512 row) pins))))
           :in-theory (union-theories '(ts-head-logit-scheduled-row-window-p acl2::len-of-take
                                        acl2::nfix-when-natp
                                        (:e posp) (:e natp) (:e integerp) (:e nfix)
                                        fix-of-number unicity-of-0 commutativity-of-+ natp
                                        (:e binary-*) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))
