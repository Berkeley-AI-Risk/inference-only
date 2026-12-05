(in-package "SV")
(include-book "fitted-mass-scan-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Earlier mass writes leave later score rows intact.

(defthmd ts-mass-scan-ready-writes-of-append
  (equal (ts-row-ready-writes plane (append first last) prior)
         (and (ts-row-ready-writes plane first prior)
              (ts-row-ready-writes plane last (ts-row-replay first prior))))
  :hints (("Goal" :induct (ts-row-replay first prior)
           :in-theory (union-theories '(ts-row-ready-writes ts-row-replay binary-append
                                        car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))))

(defthmd ts-mass-scan-row-untouched-of-append
  (equal (ts-sampler-row-untouched-p plane row (append first last) prior)
         (and (ts-sampler-row-untouched-p plane row first prior)
              (ts-sampler-row-untouched-p plane row last (ts-row-replay first prior))))
  :hints (("Goal" :induct (ts-row-replay first prior)
           :in-theory (union-theories '(ts-sampler-row-untouched-p ts-row-replay binary-append
                                        car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))))

(fgl::def-fgl-thm ts-mass-scan-earlier-clocks-address-earlier-rows
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 11 n) (< n (* 4 row)))
           (< (ts-mass-scan-row-at n) row))
  :rule-classes nil)

(defthmd ts-mass-scan-earlier-edge-is-a-ready-write-and-leaves-the-row-untouched
  (let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
         (sample (nth n pins))
         (state (ts-head-arithmetic-slot-state n pins prior)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 11 n) (< n (* 4 row)) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at 0 best first)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (list sample) state)
                  (ts-sampler-row-untouched-p plane row (list sample) state))))
  :hints (("Goal"
           :use (ts-mass-scan-physical-ports-follow-the-scheduled-row
                 ts-mass-scan-indexed-edge-has-live-pins
                 ts-mass-scan-timeline-arithmetic ts-mass-scan-earlier-clocks-address-earlier-rows
                 (:instance ts-sampler-aligned-base-address-selects-the-row (row (ts-mass-scan-row-at n))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-row-ready-writes ts-sampler-row-untouched-p
                                        unsigned-byte-p integer-range-p natp (:e integerp) (:e expt) (:e <)
                                        car-cons cdr-cons (:e consp) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-prefix-before-a-row-read-preserves-its-score
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior)))
    (implies (and (unsigned-byte-p 9 row) (natp n) (<= n (* 4 row)) (<= n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at 0 best first)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (take n pins) prior)
                  (ts-sampler-row-untouched-p plane row (take n pins) prior))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) zp natp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-mass-scan-earlier-edge-is-a-ready-write-and-leaves-the-row-untouched (n (1- n)))
                 (:instance ts-head-logit-take-successor-splits-off-one-sample (n (1- n)))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix (n (1- n)))
                 (:instance ts-mass-scan-ready-writes-of-append
                            (first (take (1- n) pins)) (last (list (nth (1- n) pins))))
                 (:instance ts-mass-scan-row-untouched-of-append
                            (first (take (1- n) pins)) (last (list (nth (1- n) pins)))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp acl2::take-of-zero ts-row-ready-writes ts-sampler-row-untouched-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e consp))
                                      (theory 'minimal-theory)))))

; The vocabulary head writes only its scheduled score row.

(ts-control-check 0 nil (ts-mass-scan-low-write-enable) (ts-sampler-store-score-form)
                  ts-mass-scan-idle-low-write-is-the-score-strobe)
(ts-control-check 0 nil (ts-mass-scan-high-write-enable) (ts-sampler-store-score-form)
                  ts-mass-scan-idle-high-write-is-the-score-strobe)

(defthmd ts-mass-scan-idle-write-enables-are-the-score-strobe
  (implies (and (ts-control-live-phase-p 0 nil env) (member-equal plane '(0 1)))
           (equal (svex-eval (ts-row-port-enable-form plane t) env)
                  (svex-eval (ts-sampler-store-score-form) env)))
  :hints (("Goal"
           :use (ts-mass-scan-idle-low-write-is-the-score-strobe ts-mass-scan-idle-high-write-is-the-score-strobe)
           :cases ((equal plane 0))
           :in-theory (union-theories '(ts-mass-scan-low-write-enable ts-mass-scan-high-write-enable
                                        member-equal car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-qualified-head-writes-only-at-the-indexed-score-strobe
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (env (ts-head-arithmetic-slot-env n head-pins prior))
         (row (logtail 9 n)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 18 n) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-row-port-enable-form plane t) env)
                         (if (equal (loghead 9 n) 511) 1 0))
                  (implies (equal (loghead 9 n) 511)
                           (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))))))
  :hints (("Goal"
           :cases ((equal (loghead 9 n) 511))
           :use (ts-head-maximum-indexed-clock-arithmetic
                 (:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
                 (:instance ts-head-maximum-indexed-head-clock-is-live (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
                            (rst (car (nth n head-pins))) (rx (cadr (nth n head-pins)))
                            (prior (ts-head-arithmetic-slot-state n head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-cleared-head-scan-writes-every-model-score-at-its-clock
                            (pins head-pins) (row (logtail 9 n)))
                 (:instance ts-mass-scan-idle-write-enables-are-the-score-strobe
                            (env (ts-head-arithmetic-slot-env n head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p natp unsigned-byte-p integer-range-p
                                        (:e natp) (:e integerp) (:e equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-mass-scan-later-head-clocks-have-later-rows
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 18 n) (< (+ (* 512 row) 511) n))
           (and (unsigned-byte-p 9 (logtail 9 n)) (< row (logtail 9 n))))
  :rule-classes nil)

(defthmd ts-mass-scan-later-head-edge-keeps-the-earlier-score-row
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (sample (nth n head-pins))
         (state (ts-head-arithmetic-slot-state n head-pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 18 n) (< (+ (* 512 row) 511) n)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (list sample) state)
                  (ts-sampler-row-untouched-p plane row (list sample) state))))
  :hints (("Goal"
           :use (ts-mass-scan-qualified-head-writes-only-at-the-indexed-score-strobe
                 ts-mass-scan-later-head-clocks-have-later-rows
                 (:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
                 (:instance ts-head-maximum-indexed-head-clock-is-live (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-sampler-aligned-base-address-selects-the-row (row (logtail 9 n))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-row-ready-writes ts-sampler-row-untouched-p
                                        unsigned-byte-p integer-range-p natp car-cons cdr-cons
                                        (:e consp) (:e bitp) (:e integerp) (:e equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; The remaining head clocks carry earlier scores to the handoff.

(defthmd ts-mass-scan-head-suffix-preserves-an-earlier-score
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (suffix (nthcdr start head-pins))
         (state (ts-head-arithmetic-slot-state start head-pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (natp n) (natp start)
                  (< (+ (* 512 row) 511) start) (<= (+ start n) 262144)
                  (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane (take n suffix) state)
                  (ts-sampler-row-untouched-p plane row (take n suffix) state))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n head-pins (ts-row-replay clears frame))
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) zp natp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-mass-scan-later-head-edge-keeps-the-earlier-score-row (n (+ start (1- n))))
                 (:instance ts-head-logit-slot-state-splits-at-a-clock
                            (left start) (right (1- n)) (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (1- n)) (pins (nthcdr start head-pins))
                            (prior (ts-head-arithmetic-slot-state start head-pins (ts-row-replay clears frame))))
                 (:instance acl2::nth-of-nthcdr (acl2::n (1- n)) (acl2::m start) (acl2::x head-pins))
                 (:instance ts-head-logit-take-successor-splits-off-one-sample (n (1- n)) (pins (nthcdr start head-pins)))
                 (:instance ts-mass-scan-ready-writes-of-append
                            (first (take (1- n) (nthcdr start head-pins)))
                            (last (list (nth (1- n) (nthcdr start head-pins))))
                            (prior (ts-head-arithmetic-slot-state start head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-row-untouched-of-append
                            (first (take (1- n) (nthcdr start head-pins)))
                            (last (list (nth (1- n) (nthcdr start head-pins))))
                            (prior (ts-head-arithmetic-slot-state start head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p acl2::len-of-nthcdr (:type-prescription len)
                                        zp natp unsigned-byte-p integer-range-p fix-of-number nfix
                                        unicity-of-0 acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp acl2::take-of-zero ts-row-ready-writes ts-sampler-row-untouched-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e consp))
                                      (theory 'minimal-theory)))))

(local (defthmd ts-mass-scan-head-boundary-subtracts-its-prefix
  (implies (integerp start)
           (equal (+ start (- 262144 start)) 262144))))

(defthmd ts-mass-scan-replay-remaining-head-edges-reaches-the-handoff
  (let* ((prior (ts-row-replay clears frame))
         (state (ts-head-arithmetic-slot-state start head-pins prior))
         (tail-pins (take (- 262144 start) (nthcdr start head-pins))))
    (implies (and (natp start) (<= start 262144) (<= 262144 (len head-pins)))
             (equal (ts-row-replay tail-pins state)
                    (ts-head-arithmetic-slot-state 262144 head-pins prior))))
  :hints (("Goal"
           :use (ts-mass-scan-head-boundary-subtracts-its-prefix
                 (:instance ts-head-logit-slot-state-splits-at-a-clock
                            (left start) (right (- 262144 start)) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (- 262144 start)) (pins (nthcdr start head-pins))
                            (prior (ts-head-arithmetic-slot-state start head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(acl2::len-of-nthcdr (:type-prescription len) nfix natp fix-of-number unicity-of-0
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e integerp) (:e natp) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Both physical score banks retain the row until its own score read.

(defun ts-mass-scan-head-score-clock (row)
  (+ (* 512 row) 511))

(defun ts-mass-scan-head-tail (row head-pins)
  (let ((start (1+ (ts-mass-scan-head-score-clock row))))
    (take (- 262144 start) (nthcdr start head-pins))))

(defun ts-mass-scan-head-to-read-gap (row head-pins mass-pins)
  (append (ts-mass-scan-head-tail row head-pins) (take (* 4 row) mass-pins)))

(fgl::def-fgl-thm ts-mass-scan-head-and-read-indices
  (implies (unsigned-byte-p 9 row)
           (let ((write-clock (ts-mass-scan-head-score-clock row))
                 (read-clock (* 4 row)))
             (and (unsigned-byte-p 18 write-clock) (unsigned-byte-p 11 read-clock)
                  (equal (logtail 9 write-clock) row)
                  (equal (loghead 3 write-clock) 7)
                  (equal (loghead 6 (logtail 3 write-clock)) 63)
                  (equal (ts-mass-scan-row-at read-clock) row)
                  (equal (ts-mass-scan-phase-at read-clock) 1))))
  :rule-classes nil)

(defthmd ts-mass-scan-head-write-clock-has-the-trained-score
  (let* ((prior (ts-row-replay clears frame))
         (clock (ts-mass-scan-head-score-clock row))
         (store (ts-head-arithmetic-slot-env clock head-pins prior))
         (sample (nth clock head-pins)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame) (unsigned-byte-p 9 row))
             (and (bitp (car sample)) (bitp (cadr sample))
                  (ts-head-score-slot-p store)
                  (equal (svex-eval (ts-head-score-index-form) store) row)
                  (equal (svex-eval (ts-head-score-mac-form) store)
                         (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))))
  :hints (("Goal"
           :use (ts-mass-scan-head-and-read-indices
                 (:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
                 (:instance ts-head-maximum-indexed-head-clock-is-live
                            (n (ts-mass-scan-head-score-clock row)) (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env (ts-mass-scan-head-score-clock row) head-pins
                                                           (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-terminal-contacts-qualify-the-score-slot
                            (env (ts-head-arithmetic-slot-env (ts-mass-scan-head-score-clock row) head-pins
                                                           (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-cleared-scan-drives-each-trained-mac-word (pins head-pins)))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-clock-field
                                        ts-mass-scan-head-score-clock unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-gap-between-head-write-and-read-leaves-the-row-intact
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (clock (ts-mass-scan-head-score-clock row))
         (after-write (ts-head-arithmetic-slot-state (1+ clock) head-pins prior))
         (gap (ts-mass-scan-head-to-read-gap row head-pins mass-pins)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (< (* 4 row) (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0) (member-equal plane '(0 1)))
             (and (ts-row-ready-writes plane gap after-write)
                  (ts-sampler-row-untouched-p plane row gap after-write))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
                            (next-rst (caar mass-pins)) (next-rx (cadar mass-pins)))
                 (:instance ts-mass-scan-prefix-before-a-row-read-preserves-its-score (n (* 4 row)) (pins mass-pins)
                            (best (ts-head-maximum-model-rows 512 frame 0))
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-head-suffix-preserves-an-earlier-score
                            (start (1+ (ts-mass-scan-head-score-clock row)))
                            (n (- 262144 (1+ (ts-mass-scan-head-score-clock row)))))
                 (:instance ts-mass-scan-replay-remaining-head-edges-reaches-the-handoff
                            (start (1+ (ts-mass-scan-head-score-clock row))))
                 (:instance ts-mass-scan-ready-writes-of-append
                            (first (ts-mass-scan-head-tail row head-pins)) (last (take (* 4 row) mass-pins))
                            (prior (ts-head-arithmetic-slot-state (1+ (ts-mass-scan-head-score-clock row))
                                                                head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-row-untouched-of-append
                            (first (ts-mass-scan-head-tail row head-pins)) (last (take (* 4 row) mass-pins))
                            (prior (ts-head-arithmetic-slot-state (1+ (ts-mass-scan-head-score-clock row))
                                                                head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-mass-scan-head-to-read-gap ts-mass-scan-head-tail ts-mass-scan-head-score-clock
                                        ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-head-logit-zero-clock-slot-state ts-head-logit-nth-zero-is-car
                                        unsigned-byte-p integer-range-p natp fix-of-number unicity-of-0
                                        acl2::fold-consts-in-+ commutativity-of-+ associativity-of-+
                                        (:e integerp) (:e expt) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the read state and its trained score on the same execution.

(defthmd ts-mass-scan-replay-from-one-score-write-to-its-read
  (let* ((prior (ts-row-replay clears frame))
         (clock (ts-mass-scan-head-score-clock row))
         (head-store (ts-head-arithmetic-slot-state clock head-pins prior))
         (head-entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (gap (ts-mass-scan-head-to-read-gap row head-pins mass-pins)))
    (implies (and (unsigned-byte-p 9 row) (<= 262144 (len head-pins)) (<= (* 4 row) (len mass-pins)))
             (equal (ts-row-replay (cons (nth clock head-pins) gap) head-store)
                    (ts-head-arithmetic-slot-state (* 4 row) mass-pins head-entry))))
  :hints (("Goal"
           :use (ts-mass-scan-head-and-read-indices
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n (ts-mass-scan-head-score-clock row)) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-mass-scan-replay-remaining-head-edges-reaches-the-handoff
                            (start (1+ (ts-mass-scan-head-score-clock row))))
                 (:instance ts-head-logit-replay-of-appended-history
                            (left (ts-mass-scan-head-tail row head-pins)) (right (take (* 4 row) mass-pins))
                            (prior (ts-head-arithmetic-slot-state (1+ (ts-mass-scan-head-score-clock row))
                                                                head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (* 4 row)) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-mass-scan-head-to-read-gap ts-mass-scan-head-tail
                                        ts-mass-scan-head-score-clock ts-row-replay
                                        unsigned-byte-p integer-range-p natp car-cons cdr-cons
                                        (:e integerp) (:e expt) (:e <) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-each-first-read-uses-this-steps-trained-score
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (read-state (ts-head-arithmetic-slot-state (* 4 row) mass-pins entry)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 9 row) (< (* 4 row) (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (equal (ts-score-path-ram-row row read-state)
                    (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))))
  :hints (("Goal"
           :use (ts-mass-scan-head-and-read-indices ts-mass-scan-head-write-clock-has-the-trained-score
                 ts-mass-scan-replay-from-one-score-write-to-its-read
                 (:instance ts-mass-scan-gap-between-head-write-and-read-leaves-the-row-intact (plane 0))
                 (:instance ts-mass-scan-gap-between-head-write-and-read-leaves-the-row-intact (plane 1))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n (ts-mass-scan-head-score-clock row)) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n (* 4 row)))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n (* 4 row)) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-score-retained-mac-is-the-addressed-score-row
                            (write-pins (nth (ts-mass-scan-head-score-clock row) head-pins))
                            (gap (ts-mass-scan-head-to-read-gap row head-pins mass-pins))
                            (read-pins (nth (* 4 row) mass-pins))
                            (prior (ts-head-arithmetic-slot-state (ts-mass-scan-head-score-clock row)
                                                                head-pins (ts-row-replay clears frame)))
                            (mac (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-score-retained-row-p
                                        ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p bitops::unsigned-byte-p-of-loghead
                                        unsigned-byte-p integer-range-p natp nfix
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e expt) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
