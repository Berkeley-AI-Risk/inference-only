(in-package "SV")
(include-book "fitted-head-logit-clock-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The fitted MAC register is defined at a qualified store and drives both score ports.

(defthmd ts-head-logit-complete-slot-defines-the-retained-mac
  (let* ((issue (ts-head-arithmetic-slot-env 0 pins prior))
         (capture (ts-head-arithmetic-slot-env 1 pins prior))
         (store (ts-head-arithmetic-slot-env 5 pins prior))
         (w (svex-eval (ts-head-arithmetic-field :weight) issue))
         (a (svex-eval (ts-head-arithmetic-field :norm) issue))
         (acc (svex-eval (ts-head-arithmetic-field :acc) capture))
         (sum (loghead 40 (+ acc (* (logext 10 w) (logext 16 a))))))
    (implies (and (ts-head-arithmetic-live-slot-p pins prior)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a) (unsigned-byte-p 40 acc))
             (and (unsigned-byte-p 40 (svex-eval (ts-head-score-mac-form) store))
                  (equal (svex-eval (ts-head-score-mac-form) store) sum))))
  :hints (("Goal"
           :use ((:instance ts-head-arithmetic-issue-loads-the-actual-dsp-input-registers
                            (prior (ts-head-arithmetic-slot-state 0 pins prior))
                            (rst (car (nth 0 pins))) (rx (cadr (nth 0 pins)))
                            (next-rst (car (nth 1 pins))) (next-rx (cadr (nth 1 pins))))
                 (:instance ts-head-arithmetic-captures-the-fitted-signed-product
                            (prior (ts-head-arithmetic-slot-state 1 pins prior))
                            (rst (car (nth 1 pins))) (rx (cadr (nth 1 pins)))
                            (next-rst (car (nth 2 pins))) (next-rx (cadr (nth 2 pins)))
                            (w (svex-eval (ts-head-arithmetic-field :weight) (ts-head-arithmetic-slot-env 0 pins prior)))
                            (a (svex-eval (ts-head-arithmetic-field :norm) (ts-head-arithmetic-slot-env 0 pins prior))))
                 (:instance ts-head-arithmetic-add-clock-saves-the-low-forty-bits
                            (prior (ts-head-arithmetic-slot-state 2 pins prior))
                            (rst (car (nth 2 pins))) (rx (cadr (nth 2 pins)))
                            (next-rst (car (nth 3 pins))) (next-rx (cadr (nth 3 pins))))
                 (:instance ts-head-arithmetic-mac-value-holds-from-add-to-store
                            (prior (ts-head-arithmetic-slot-state 3 pins prior))
                            (rst (car (nth 3 pins))) (rx (cadr (nth 3 pins)))
                            (next-rst (car (nth 4 pins))) (next-rx (cadr (nth 4 pins))))
                 (:instance ts-head-arithmetic-mac-value-holds-from-add-to-store
                            (prior (ts-head-arithmetic-slot-state 4 pins prior))
                            (rst (car (nth 4 pins))) (rx (cadr (nth 4 pins)))
                            (next-rst (car (nth 5 pins))) (next-rx (cadr (nth 5 pins)))))
           :in-theory (union-theories '(ts-head-arithmetic-live-slot-p ts-head-arithmetic-slot-env
                                        ts-head-arithmetic-slot-live-at ts-head-logit-slot-state-is-advanced-by-one-sample
                                        ts-head-clock-state-after-uses-the-two-pin-bits
                                        ts-head-logit-truncation-does-not-change-later-addition
                                        ts-head-logit-truncated-word-is-defined acl2::logext-type
                                        ts-head-arithmetic-field acl2::unsigned-byte-p-forward
                                        (:e member-equal) (:e natp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-head-logit-terminal-column-form (form)
  (svex-call '?* (list (ts-head-clock-row-end) form 0)))

(defun ts-head-logit-score-slot-form ()
  (ts-head-logit-terminal-column-form (ts-head-score-slot-form)))

(defun ts-head-logit-reference-score-slot-form ()
  (ts-head-logit-terminal-column-form *ts-head-score-slot-value*))

(ts-head-clock-check (ts-head-logit-score-slot-form) (ts-head-logit-reference-score-slot-form)
                     ts-head-logit-final-column-qualifies-score-slot)

(defthmd ts-head-logit-stored-word-is-the-score-mac
  (implies (and (ts-head-clock-live-mac-p env)
                (equal (svex-eval (ts-head-clock-field :age) env) 7)
                (unsigned-byte-p 40 (svex-eval (ts-head-score-mac-form) env)))
           (equal (svex-eval (ts-head-score-mac-form) env)
                  (ts-head-logit-store-word env)))
  :hints (("Goal"
           :use (ts-head-arithmetic-store-routes-the-mac-word-to-both-banks
                 (:instance ts-head-logit-rejoin-numeric-slices
                            (sum (svex-eval (ts-head-score-mac-form) env))))
           :in-theory (union-theories '(ts-head-logit-store-word ts-head-arithmetic-field)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-terminal-column-selects-score-form
  (implies (and (equal (svex-eval (ts-head-clock-field :age) env) 7)
                (equal (svex-eval (ts-head-clock-field :column) env) 63))
           (equal (svex-eval (ts-head-logit-terminal-column-form form) env)
                  (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-head-clock-eval-constant-test (form (ts-head-clock-field :age)) (n 7))
                 (:instance ts-head-clock-eval-constant-test (form (ts-head-clock-field :column)) (n 63)))
           :in-theory (union-theories '(ts-head-logit-terminal-column-form ts-head-clock-row-end
                                        ts-head-clock-column-end ts-head-clock-eval-boolean-and
                                        ts-head-clock-eval-boolean-mux ts-row-eval-of-integer
                                        (:e integerp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-final-store-is-a-physical-score-write
  (let ((row (svex-eval (ts-head-clock-field :row) env))
        (word (ts-head-logit-store-word env)))
    (implies (and (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 7)
                  (equal (svex-eval (ts-head-clock-field :column) env) 63)
                  (unsigned-byte-p 40 (svex-eval (ts-head-score-mac-form) env))
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) env) word)
                  (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) env)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-stored-word-is-the-score-mac
                 ts-head-logit-final-column-qualifies-score-slot
                 (:instance ts-head-logit-terminal-column-selects-score-form
                            (form (ts-head-score-slot-form)))
                 (:instance ts-head-logit-terminal-column-selects-score-form
                            (form *ts-head-score-slot-value*))
                 (:instance ts-head-score-slot-writes-its-indexed-mac-word
                            (index (svex-eval (ts-head-clock-field :row) env))
                            (mac (ts-head-logit-store-word env))))
           :in-theory (union-theories '(ts-head-score-slot-p ts-head-clock-live-mac-p
                                        (:e unsigned-byte-p)
                                        ts-head-clock-field ts-head-logit-score-slot-form
                                        ts-head-logit-reference-score-slot-form
                                        ts-row-eval-of-integer (:e integerp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Locate the fold result on the physical row timeline.

(defthmd ts-head-logit-taken-prefix-splits-at-a-clock
  (implies (and (natp left) (natp right) (<= (+ left right) (len pins)))
           (equal (append (take left pins) (take right (nthcdr left pins)))
                  (take (+ left right) pins)))
  :hints (("Goal" :induct (nthcdr left pins)
           :in-theory (enable take nthcdr binary-append len)
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-head-logit-slot-state-splits-at-a-clock
  (implies (and (natp left) (natp right) (<= (+ left right) (len pins)))
           (equal (ts-head-arithmetic-slot-state
                    right (nthcdr left pins) (ts-head-arithmetic-slot-state left pins prior))
                  (ts-head-arithmetic-slot-state (+ left right) pins prior)))
  :hints (("Goal"
           :use (ts-head-logit-taken-prefix-splits-at-a-clock
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n left))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n (+ left right)))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n right) (pins (nthcdr left pins))
                            (prior (ts-head-arithmetic-slot-state left pins prior)))
                 (:instance ts-head-logit-replay-of-appended-history
                            (left (take left pins)) (right (take right (nthcdr left pins)))))
           :in-theory (e/d (acl2::len-of-nthcdr) (nthcdr take ts-row-replay ts-head-arithmetic-slot-state))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-slot-env-splits-at-a-clock
  (implies (and (natp left) (natp right) (<= (+ left right) (len pins)))
           (equal (ts-head-arithmetic-slot-env
                    right (nthcdr left pins) (ts-head-arithmetic-slot-state left pins prior))
                  (ts-head-arithmetic-slot-env (+ left right) pins prior)))
  :hints (("Goal" :use ts-head-logit-slot-state-splits-at-a-clock
           :in-theory (e/d (ts-head-arithmetic-slot-env acl2::nth-of-nthcdr)
                           (ts-head-arithmetic-slot-state ts-row-edge-env nth nthcdr))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-logit-last-store-clock (n)
  (- (* 8 (nfix n)) 3))

(defthmd ts-head-logit-fold-final-store-is-at-the-indexed-clock
  (implies (and (posp n) (<= (ts-head-logit-last-store-clock n) (len pins)))
           (equal (ts-head-logit-observed-final-store n pins prior)
                  (ts-head-logit-store-word
                   (ts-head-arithmetic-slot-env (ts-head-logit-last-store-clock n) pins prior))))
  :hints (("Goal" :induct (ts-head-logit-observed-final-store n pins prior)
           :in-theory (e/d (ts-head-logit-last-store-clock ts-head-logit-observed-final-store
                            ts-head-logit-slot-stored-word acl2::len-of-nthcdr)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-store-word nthcdr))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/3" :use ((:instance ts-head-logit-slot-env-splits-at-a-clock
                                            (left 8) (right (ts-head-logit-last-store-clock (1- n)))))
           :in-theory (e/d (ts-head-logit-last-store-clock ts-head-logit-observed-final-store
                            ts-head-logit-slot-stored-word acl2::len-of-nthcdr)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            ts-head-logit-store-word nthcdr)))))

(defun ts-head-logit-observed-final-mac (n pins prior)
  (if (zp n) 0
    (if (equal n 1) (svex-eval (ts-head-score-mac-form) (ts-head-arithmetic-slot-env 5 pins prior))
      (ts-head-logit-observed-final-mac (1- n) (nthcdr 8 pins)
                                                     (ts-head-arithmetic-slot-state 8 pins prior)))))

(defthmd ts-head-logit-observed-final-mac-is-the-defined-store
  (implies (and (posp n) (ts-head-logit-live-columns-p n pins prior)
                (unsigned-byte-p 40 acc)
                (equal (ts-head-logit-captured-accumulator pins prior) acc))
           (and (unsigned-byte-p 40 (ts-head-logit-observed-final-mac n pins prior))
                (equal (ts-head-logit-observed-final-mac n pins prior)
                       (ts-head-logit-observed-final-store n pins prior))))
  :hints (("Goal"
           :induct (ts-head-logit-expected-dot n pins prior acc)
           :in-theory (union-theories '((:induction ts-head-logit-expected-dot)
                                        ts-head-logit-live-columns-p
                                        ts-head-logit-observed-final-store ts-head-logit-observed-final-mac ts-head-logit-expected-dot
                                        posp zp (:e equal) (:e binary-+) (:e <) (:e not))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-logit-complete-slot-stores-a-defined-dot-step
                 ts-head-logit-complete-slot-defines-the-retained-mac
                 ts-head-logit-adjacent-slot-reuses-the-stored-sum
                 (:instance ts-head-logit-live-columns-p-first-slot
                            (n (1- n)) (pins (nthcdr 8 pins))
                            (prior (ts-head-arithmetic-slot-state 8 pins prior))))
           :in-theory (union-theories '(ts-head-logit-issue-weight ts-head-logit-issue-activation
                                        ts-head-logit-captured-accumulator ts-head-logit-signed-product
                                        ts-head-logit-slot-stored-word
                                        ts-head-logit-live-columns-p ts-head-logit-observed-final-store
                                        ts-head-logit-expected-dot ts-head-logit-observed-final-mac
                                        ts-head-arithmetic-live-slot-p
                                        (:e unsigned-byte-p) (:e zp) (:e equal) (:e binary-+) (:e <)
                                        posp natp acl2::loghead-identity)
                                      (theory 'minimal-theory)))))

(defthmd ts-head-logit-fold-final-mac-is-at-the-indexed-clock
  (implies (and (posp n) (<= (ts-head-logit-last-store-clock n) (len pins)))
           (equal (ts-head-logit-observed-final-mac n pins prior)
                  (svex-eval (ts-head-score-mac-form)
                   (ts-head-arithmetic-slot-env (ts-head-logit-last-store-clock n) pins prior))))
  :hints (("Goal" :induct (ts-head-logit-observed-final-mac n pins prior)
           :in-theory (e/d (ts-head-logit-last-store-clock ts-head-logit-observed-final-mac
                            acl2::len-of-nthcdr)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            svex-eval nthcdr))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/3" :use ((:instance ts-head-logit-slot-env-splits-at-a-clock
                                            (left 8) (right (ts-head-logit-last-store-clock (1- n)))))
           :in-theory (e/d (ts-head-logit-last-store-clock ts-head-logit-observed-final-mac
                            acl2::len-of-nthcdr)
                           (ts-head-arithmetic-slot-state ts-head-arithmetic-slot-env
                            svex-eval nthcdr)))))

(fgl::def-fgl-thm ts-head-logit-clock-511-decodes-the-final-column
  (implies (unsigned-byte-p 9 row)
           (let ((pos (+ (* 512 row) 511)))
             (and (equal (logtail 9 pos) row)
                  (equal (loghead 6 (logtail 3 pos)) 63)
                  (equal (loghead 3 pos) 7))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-head-clock-pack-position))))

(defthmd ts-head-logit-full-row-covers-clock-511
  (implies (and (unsigned-byte-p 9 row) (<= 512 (len pins)))
           (and (natp (* 512 row)) (< 511 (len pins))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-head-logit-full-row-covers-clock-509-after-two
  (implies (<= 512 (len pins))
           (and (<= 511 (len pins))
                (<= 509 (len (nthcdr 2 pins)))))
  :hints (("Goal" :in-theory (e/d (acl2::len-of-nthcdr) (nthcdr)))))

(defthmd ts-head-logit-row-window-observes-the-final-store-clock
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior))
        (store (ts-head-arithmetic-slot-env 511 pins prior)))
    (implies (and (unsigned-byte-p 9 row) (<= 512 (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) (* 512 row))
                  (ts-head-clock-uncanceled-window-p pins prior (* 512 row)))
             (and (ts-head-clock-live-mac-p store)
                  (equal (svex-eval (ts-head-clock-field :row) store) row)
                  (equal (svex-eval (ts-head-clock-field :column) store) 63)
                  (equal (svex-eval (ts-head-clock-field :age) store) 7))))
  :hints (("Goal"
           :use (ts-head-logit-clock-511-decodes-the-final-column
                 ts-head-logit-full-row-covers-clock-511
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env 511 pins prior)))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 511) (pos (* 512 row))))
           :in-theory (union-theories '(commutativity-of-+ (:e natp)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-defined-final-mac-is-the-stored-word-at-clock-511
  (let* ((issue-pins (nthcdr 2 pins))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (store (ts-head-arithmetic-slot-env 511 pins prior))
         (word (ts-head-logit-observed-final-store 64 issue-pins issue-state))
         (mac (svex-eval (ts-head-score-mac-form) store)))
    (implies (and (<= 512 (len pins))
                  (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (unsigned-byte-p 40 acc)
                  (equal (ts-head-logit-captured-accumulator issue-pins issue-state) acc))
             (and (unsigned-byte-p 40 mac)
                  (equal mac word)
                  (equal (ts-head-logit-store-word store) word))))
  :hints (("Goal"
           :use (ts-head-logit-full-row-covers-clock-509-after-two
                 (:instance ts-head-logit-observed-final-mac-is-the-defined-store
                            (n 64) (pins (nthcdr 2 pins)) (prior (ts-head-arithmetic-slot-state 2 pins prior)))
                 (:instance ts-head-logit-fold-final-mac-is-at-the-indexed-clock
                            (n 64) (pins (nthcdr 2 pins)) (prior (ts-head-arithmetic-slot-state 2 pins prior)))
                 (:instance ts-head-logit-fold-final-store-is-at-the-indexed-clock
                            (n 64) (pins (nthcdr 2 pins)) (prior (ts-head-arithmetic-slot-state 2 pins prior)))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock (left 2) (right 509)))
           :in-theory (union-theories '((:e ts-head-logit-last-store-clock) (:e natp)
                                        (:e posp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-row-window-delivers-the-final-word-to-the-score-banks
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (store (ts-head-arithmetic-slot-env 511 pins prior))
         (issue-pins (nthcdr 2 pins))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (word (ts-head-logit-observed-final-store 64 issue-pins issue-state)))
    (implies (and (unsigned-byte-p 9 row) (<= 512 (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) (* 512 row))
                  (ts-head-clock-uncanceled-window-p pins prior (* 512 row))
                  (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (unsigned-byte-p 40 acc)
                  (equal (ts-head-logit-captured-accumulator issue-pins issue-state) acc)
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-row-window-observes-the-final-store-clock
                 ts-head-logit-defined-final-mac-is-the-stored-word-at-clock-511
                 (:instance ts-head-logit-final-store-is-a-physical-score-write
                            (env (ts-head-arithmetic-slot-env 511 pins prior))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-row-window-delivers-the-dot-to-the-score-banks
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (store (ts-head-arithmetic-slot-env 511 pins prior))
         (issue-pins (nthcdr 2 pins))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (word (loghead 40 (+ acc (ts-head-logit-integer-dot 64 issue-pins issue-state)))))
    (implies (and (unsigned-byte-p 9 row) (<= 512 (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) (* 512 row))
                  (ts-head-clock-uncanceled-window-p pins prior (* 512 row))
                  (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (unsigned-byte-p 40 acc)
                  (equal (ts-head-logit-captured-accumulator issue-pins issue-state) acc)
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-row-window-delivers-the-final-word-to-the-score-banks
                 (:instance ts-head-logit-column-recurrence
                            (n 64) (pins (nthcdr 2 pins))
                            (prior (ts-head-arithmetic-slot-state 2 pins prior)))
                 (:instance ts-head-logit-expected-dot-truncates-only-the-final-sum
                            (n 64) (pins (nthcdr 2 pins))
                            (prior (ts-head-arithmetic-slot-state 2 pins prior))))
           :in-theory (union-theories '((:e posp) (:forward-chaining acl2::unsigned-byte-p-forward))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; The qualified clear seeds the accumulator and preserves the activation frame.

(fgl::def-fgl-thm ts-head-logit-row-start-decodes-the-first-column
  (implies (unsigned-byte-p 9 row)
           (let ((pos (* 512 row)))
             (and (equal (logtail 9 pos) row)
                  (equal (loghead 3 pos) 0))))
  :rule-classes nil)

(defthmd ts-head-logit-row-start-decodes-row-and-age
  (implies (and (ts-head-clock-live-mac-p env) (unsigned-byte-p 9 row)
                (equal (ts-head-clock-position env) (* 512 row)))
           (and (equal (svex-eval (ts-head-clock-field :row) env) row)
                (equal (svex-eval (ts-head-clock-field :age) env) 0)))
  :hints (("Goal" :use (ts-head-logit-row-start-decodes-the-first-column
                        ts-head-logit-live-position-decodes-the-physical-cursor)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-third-sample-is-first-of-the-suffix
  (equal (car (nthcdr 2 pins)) (nth 2 pins))
  :hints (("Goal"
           :use ((:instance ts-head-logit-nth-zero-is-car (xs (nthcdr 2 pins)))
                 (:instance acl2::nth-of-nthcdr (acl2::n 0) (acl2::m 2) (acl2::x pins)))
           :in-theory (union-theories '((:e binary-+) (:e nfix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-row-window-enters-with-the-cleared-accumulator
  (let* ((prior (ts-row-replay earlier-mac (ts-row-replay clears frame)))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (issue-pins (nthcdr 2 pins)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-clock-uncanceled-window-p earlier-mac (ts-row-replay clears frame) 0)
                  (unsigned-byte-p 9 row) (equal (len earlier-mac) (* 512 row))
                  (<= 512 (len pins)) (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) (* 512 row))
                  (ts-head-clock-uncanceled-window-p pins prior (* 512 row)))
             (equal (ts-head-logit-captured-accumulator issue-pins issue-state) 0)))
  :hints (("Goal"
           :use (ts-head-logit-full-row-covers-clock-511
                 (:instance ts-head-logit-row-start-decodes-row-and-age
                            (env (ts-head-arithmetic-slot-env 0 pins
                                    (ts-row-replay earlier-mac (ts-row-replay clears frame)))))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 0) (pos (* 512 row))
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 1) (pos (* 512 row))
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-logit-indexed-edge-follows-the-live-prefix
                            (n 2) (pos (* 512 row))
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n 0) (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n 1) (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 0 pins))
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears frame))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 1 pins))
                            (prior (ts-head-arithmetic-slot-state 1 pins
                                      (ts-row-replay earlier-mac (ts-row-replay clears frame)))))
                 (:instance ts-head-logit-physical-zero-seeds-the-captured-accumulator
                            (pins (nthcdr 2 pins))
                            (rst (car (nth 0 pins))) (rx (cadr (nth 0 pins)))
                            (hold-rst (car (nth 1 pins))) (hold-rx (cadr (nth 1 pins)))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car ts-head-logit-third-sample-is-first-of-the-suffix
                                        (:e binary-+) (:e nfix) (:e natp)
                                        fix-of-number unicity-of-0 (:type-prescription len)
                                        (:e bitp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-indexed-issue-uses-the-frame-before-clear
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) frame))
         (prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (issue (ts-head-arithmetic-slot-env (+ 2 n) pins prior))
         (weight (svex-eval (ts-head-arithmetic-field :weight) issue)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (equal (svex-eval (ts-control-cancel-form) first) 0)
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (natp n) (equal (loghead 3 n) 0) (< (+ 2 n) (len pins)))
             (and (unsigned-byte-p 10 weight)
                  (equal (logext 10 weight)
                         (nth (ts-head-logit-position-model-index n) (s14-fixed-weight-words)))
                  (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                         (ts-head-activation-column-word (loghead 6 (logtail 3 n)) frame)))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clears) (prior frame) (pos 0)
                            (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-head-logit-indexed-issue-reads-the-trained-weight-and-retained-frame
                            (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-activation-clear-and-head-prefixes-preserve-the-word
                            (pc 98) (history clears) (prior frame) (pos 0)
                            (probe (loghead 6 (logtail 3 n)))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car ts-head-logit-decoded-column-fits-six-bits
                                        ts-head-activation-post-normalizer-window-p
                                        ts-head-activation-post-normalizer-position-p
                                        natp fix-of-number unicity-of-0
                                        (:e binary-+) (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd ts-head-logit-row-window-writes-the-zero-seeded-dot-to-the-score-banks
  (let* ((prior (ts-row-replay earlier-mac (ts-row-replay clears frame)))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (store (ts-head-arithmetic-slot-env 511 pins prior))
         (issue-pins (nthcdr 2 pins))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (word (loghead 40 (ts-head-logit-integer-dot 64 issue-pins issue-state))))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (ts-head-clock-uncanceled-window-p earlier-mac (ts-row-replay clears frame) 0)
                  (unsigned-byte-p 9 row) (equal (len earlier-mac) (* 512 row))
                  (<= 512 (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) (* 512 row))
                  (ts-head-clock-uncanceled-window-p pins prior (* 512 row))
                  (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
                  (equal (svex-eval (ts-head-score-word-form "head_score" 40) store) word)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store)
                         (if (equal plane 0) (4vec-part-select 0 32 word)
                           (4vec-part-select 32 8 word))))))
  :hints (("Goal"
           :use (ts-head-logit-row-window-enters-with-the-cleared-accumulator
                 (:instance ts-head-logit-row-window-delivers-the-dot-to-the-score-banks
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears frame)))
                            (acc 0)))
           :in-theory (union-theories '(fix-of-number unicity-of-0
                                        (:type-prescription ts-head-logit-integer-dot)
                                        (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
