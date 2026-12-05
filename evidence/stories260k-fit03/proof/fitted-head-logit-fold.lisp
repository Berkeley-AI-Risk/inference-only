(in-package "SV")
(include-book "fitted-head-logit-feedback"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The next slot starts eight physical clocks after the current issue.

(defthmd ts-head-logit-positive-successor
  (implies (natp n)
           (and (not (zp (1+ n))) (equal (1- (1+ n)) n))))

(defthmd ts-head-logit-slot-state-is-advanced-by-one-sample
  (implies (natp n)
           (equal (ts-head-arithmetic-slot-state (1+ n) pins prior)
                  (ts-row-state-after (ts-head-arithmetic-slot-state n pins prior) (nth n pins))))
  :hints (("Goal"
           :expand ((ts-head-arithmetic-slot-state (1+ n) pins prior))
           :use ts-head-logit-positive-successor
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-slot-env-after-eight-is-a-shifted-slot
  (implies (member-equal n '(0 1))
           (equal (ts-head-arithmetic-slot-env (+ 8 n) pins prior)
                  (ts-head-arithmetic-slot-env n (nthcdr 8 pins)
                                               (ts-head-arithmetic-slot-state 8 pins prior))))
  :hints (("Goal" :cases ((equal n 0))
           :use ((:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 8))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n 0) (pins (nthcdr 8 pins))
                            (prior (ts-head-arithmetic-slot-state 8 pins prior))))
           :expand ((ts-head-arithmetic-slot-state 0 (nthcdr 8 pins)
                                                       (ts-head-arithmetic-slot-state 8 pins prior)))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env acl2::nth-of-nthcdr
                                        member-equal (:e member-equal) (:e binary-+)
                                        (:e natp) (:e nfix) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-logit-bridge-live-p (pins prior)
  (and (bitp (car (nth 6 pins))) (bitp (cadr (nth 6 pins)))
       (bitp (car (nth 7 pins))) (bitp (cadr (nth 7 pins)))
       (ts-head-clock-live-mac-p (ts-head-arithmetic-slot-env 6 pins prior))
       (ts-head-clock-live-mac-p (ts-head-arithmetic-slot-env 7 pins prior))))

(defthmd ts-head-logit-zero-clock-slot-state
  (equal (ts-head-arithmetic-slot-state 0 pins prior) prior)
  :hints (("Goal" :expand ((ts-head-arithmetic-slot-state 0 pins prior))
           :in-theory (union-theories '((:e zp)) (theory 'minimal-theory)))))

(defthmd ts-head-logit-adjacent-slot-reuses-the-stored-sum
  (let* ((store (ts-head-arithmetic-slot-env 5 pins prior))
         (capture (ts-head-arithmetic-slot-env 1 (nthcdr 8 pins)
                                                              (ts-head-arithmetic-slot-state 8 pins prior)))
         (word (ts-head-logit-store-word store)))
    (implies (and (ts-head-arithmetic-live-slot-p pins prior)
                  (ts-head-arithmetic-slot-live-at 0 (nthcdr 8 pins) (ts-head-arithmetic-slot-state 8 pins prior))
                  (ts-head-logit-bridge-live-p pins prior)
                  (< (svex-eval (ts-head-clock-field :column) store) 63)
                  (unsigned-byte-p 40 word))
             (equal (svex-eval (ts-head-arithmetic-field :acc) capture) word)))
  :hints (("Goal"
           :use ((:instance ts-head-logit-next-column-captures-the-preceding-store
                            (prior (ts-head-arithmetic-slot-state 5 pins prior))
                            (store-rst (car (nth 5 pins))) (store-rx (cadr (nth 5 pins)))
                            (rst (car (nth 6 pins))) (rx (cadr (nth 6 pins)))
                            (hold-rst (car (nth 7 pins))) (hold-rx (cadr (nth 7 pins)))
                            (issue-rst (car (nth 8 pins))) (issue-rx (cadr (nth 8 pins)))
                            (capture-rst (car (nth 9 pins))) (capture-rx (cadr (nth 9 pins))))
                 (:instance ts-head-logit-slot-env-after-eight-is-a-shifted-slot (n 0))
                 (:instance ts-head-logit-slot-env-after-eight-is-a-shifted-slot (n 1))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 5))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 6))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 7))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 8))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 5 pins)) (prior (ts-head-arithmetic-slot-state 5 pins prior)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 6 pins)) (prior (ts-head-arithmetic-slot-state 6 pins prior)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 7 pins)) (prior (ts-head-arithmetic-slot-state 7 pins prior)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 8 pins)) (prior (ts-head-arithmetic-slot-state 8 pins prior))))
           :in-theory (union-theories '(ts-head-logit-slot-state-is-advanced-by-one-sample
                                        ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-slot-env-after-eight-is-a-shifted-slot
                                        ts-head-arithmetic-slot-env ts-head-logit-bridge-live-p
                                        ts-head-arithmetic-live-slot-p ts-head-arithmetic-slot-live-at
                                        ts-head-clock-state-after-uses-the-two-pin-bits
                                        acl2::nth-of-nthcdr (:e nfix) (:e equal) (:e binary-+) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Induct over actual consecutive slots using the previous physical write as the next seed.

(defun ts-head-logit-issue-weight (pins prior)
  (svex-eval (ts-head-arithmetic-field :weight) (ts-head-arithmetic-slot-env 0 pins prior)))

(defun ts-head-logit-issue-activation (pins prior)
  (svex-eval (ts-head-arithmetic-field :norm) (ts-head-arithmetic-slot-env 0 pins prior)))

(defun ts-head-logit-captured-accumulator (pins prior)
  (svex-eval (ts-head-arithmetic-field :acc) (ts-head-arithmetic-slot-env 1 pins prior)))

(defun ts-head-logit-signed-product (pins prior)
  (* (logext 10 (ts-head-logit-issue-weight pins prior))
     (logext 16 (ts-head-logit-issue-activation pins prior))))

(defun ts-head-logit-slot-stored-word (pins prior)
  (ts-head-logit-store-word (ts-head-arithmetic-slot-env 5 pins prior)))

(defun ts-head-logit-live-columns-p (n pins prior)
  (if (zp n) t
    (and (ts-head-arithmetic-live-slot-p pins prior)
         (unsigned-byte-p 10 (ts-head-logit-issue-weight pins prior))
         (unsigned-byte-p 16 (ts-head-logit-issue-activation pins prior))
         (or (equal n 1)
             (and (ts-head-logit-bridge-live-p pins prior)
                  (< (svex-eval (ts-head-clock-field :column) (ts-head-arithmetic-slot-env 5 pins prior)) 63)
                  (ts-head-logit-live-columns-p (1- n) (nthcdr 8 pins)
                                                        (ts-head-arithmetic-slot-state 8 pins prior)))))))

(defun ts-head-logit-observed-final-store (n pins prior)
  (if (zp n) 0
    (if (equal n 1) (ts-head-logit-slot-stored-word pins prior)
      (ts-head-logit-observed-final-store (1- n) (nthcdr 8 pins)
                                                        (ts-head-arithmetic-slot-state 8 pins prior)))))

(defun ts-head-logit-expected-dot (n pins prior acc)
  (if (zp n) (loghead 40 acc)
    (ts-head-logit-expected-dot (1- n) (nthcdr 8 pins)
      (ts-head-arithmetic-slot-state 8 pins prior)
      (loghead 40 (+ acc (ts-head-logit-signed-product pins prior))))))

(defthmd ts-head-logit-live-columns-p-first-slot
  (implies (and (posp n) (ts-head-logit-live-columns-p n pins prior))
           (ts-head-arithmetic-live-slot-p pins prior))
  :hints (("Goal" :expand ((ts-head-logit-live-columns-p n pins prior))
           :in-theory (union-theories '(posp zp) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-head-logit-column-recurrence
  (implies (and (posp n) (ts-head-logit-live-columns-p n pins prior)
                (unsigned-byte-p 40 acc)
                (equal (ts-head-logit-captured-accumulator pins prior) acc))
           (equal (ts-head-logit-observed-final-store n pins prior)
                  (ts-head-logit-expected-dot n pins prior acc)))
  :hints (("Goal"
           :induct (ts-head-logit-expected-dot n pins prior acc)
           :in-theory (union-theories '((:induction ts-head-logit-expected-dot)
                                        ts-head-logit-live-columns-p
                                        ts-head-logit-observed-final-store ts-head-logit-expected-dot
                                        posp zp (:e equal) (:e binary-+) (:e <) (:e not))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-head-logit-complete-slot-stores-a-defined-dot-step
                 ts-head-logit-adjacent-slot-reuses-the-stored-sum
                 (:instance ts-head-logit-live-columns-p-first-slot
                            (n (1- n)) (pins (nthcdr 8 pins))
                            (prior (ts-head-arithmetic-slot-state 8 pins prior))))
           :in-theory (union-theories '(ts-head-logit-issue-weight ts-head-logit-issue-activation
                                        ts-head-logit-captured-accumulator ts-head-logit-signed-product
                                        ts-head-logit-slot-stored-word
                                        ts-head-logit-live-columns-p ts-head-logit-observed-final-store
                                        ts-head-logit-expected-dot
                                        ts-head-arithmetic-live-slot-p
                                        (:e unsigned-byte-p) (:e zp) (:e equal) (:e binary-+) (:e <)
                                        posp natp acl2::loghead-identity)
                                      (theory 'minimal-theory)))))

; The fitted clear supplies the zero seed, and only the final width matters.

(defthmd ts-head-logit-nth-zero-is-car
  (equal (nth 0 xs) (car xs))
  :hints (("Goal" :in-theory (enable nth))))

(defthmd ts-head-logit-physical-zero-seeds-the-captured-accumulator
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) frame))
         (after-clear (ts-row-replay clears frame))
         (before (ts-row-replay earlier-mac after-clear))
         (read (ts-row-edge-env rst rx before))
         (post-read (ts-row-state-after before (list rst rx)))
         (hold (ts-row-edge-env hold-rst hold-rx post-read))
         (issue-state (ts-row-state-after post-read (list hold-rst hold-rx)))
         (issue (ts-row-edge-env (caar pins) (cadar pins) issue-state))
         (row (svex-eval (ts-head-clock-field :row) read)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0)
                  (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx)
                  (bitp (caar pins)) (bitp (cadar pins))
                  (ts-head-clock-live-mac-p read)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0)
                  (ts-head-clock-live-mac-p hold) (ts-head-clock-live-mac-p issue))
             (equal (ts-head-logit-captured-accumulator pins issue-state) 0)))
  :hints (("Goal"
           :use ((:instance ts-logit-first-column-issues-with-a-zero-physical-accumulator
                            (prior frame) (issue-rst (caar pins)) (issue-rx (cadar pins)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample
                            (n 0) (prior (ts-row-state-after
                                           (ts-row-state-after
                                            (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                            (list rst rx))
                                           (list hold-rst hold-rx))))
                 (:instance ts-head-logit-accumulator-contact-comes-from-the-physical-state
                            (rst (car (nth 1 pins))) (rx (cadr (nth 1 pins)))
                            (prior (ts-row-state-after
                                     (ts-row-state-after
                                      (ts-row-state-after
                                       (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                       (list rst rx))
                                      (list hold-rst hold-rx))
                                     (car pins))))
                 (:instance ts-head-logit-forty-bits-ignore-sixty-four-bit-framing
                            (word (svex-env-lookup
                                    (s14-public-register-key '("core" . "accumulator"))
                                    (ts-row-state-after
                                     (ts-row-state-after
                                      (ts-row-state-after
                                       (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                       (list rst rx))
                                      (list hold-rst hold-rx))
                                     (car pins)))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (prior (ts-row-state-after
                                     (ts-row-state-after
                                      (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                      (list rst rx))
                                     (list hold-rst hold-rx)))
                            (pins (car pins))))
           :in-theory (union-theories '(ts-head-logit-captured-accumulator ts-head-arithmetic-slot-env
                                        ts-head-logit-zero-clock-slot-state (:e 4vec-concat)
                                        ts-head-logit-nth-zero-is-car car-cons cdr-cons (:e bitp) (:e natp) (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-logit-integer-dot (n pins prior)
  (if (zp n) 0
    (+ (ts-head-logit-signed-product pins prior)
       (ts-head-logit-integer-dot (1- n) (nthcdr 8 pins)
                                (ts-head-arithmetic-slot-state 8 pins prior)))))

(defthmd ts-head-logit-truncation-does-not-change-later-addition
  (implies (and (integerp x) (integerp y))
           (equal (loghead 40 (+ x (loghead 40 y)))
                  (loghead 40 (+ x y))))
  :hints (("Goal"
           :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x x) (acl2::y y))
                 (:instance bitops::loghead-of-+-of-loghead-same
                            (acl2::n 40) (acl2::x x) (acl2::y (loghead 40 y))))
           :in-theory (disable loghead bitops::loghead-of-+-of-loghead-same))))

(defthmd ts-head-logit-expected-dot-truncates-only-the-final-sum
  (implies (integerp acc)
           (equal (ts-head-logit-expected-dot n pins prior acc)
                  (loghead 40 (+ acc (ts-head-logit-integer-dot n pins prior)))))
  :hints (("Goal"
           :induct (ts-head-logit-expected-dot n pins prior acc)
           :in-theory (e/d (ts-head-logit-expected-dot ts-head-logit-integer-dot
                            ts-head-logit-signed-product ts-head-logit-truncation-does-not-change-later-addition)
                           (ts-head-logit-issue-activation ts-head-logit-issue-weight
                            ts-head-arithmetic-slot-state nthcdr loghead logext))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-head-logit-complete-physical-row-stores-the-zero-seeded-dot
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) frame))
         (after-clear (ts-row-replay clears frame))
         (before (ts-row-replay earlier-mac after-clear))
         (read (ts-row-edge-env rst rx before))
         (post-read (ts-row-state-after before (list rst rx)))
         (hold (ts-row-edge-env hold-rst hold-rx post-read))
         (issue-state (ts-row-state-after post-read (list hold-rst hold-rx)))
         (issue (ts-row-edge-env (caar pins) (cadar pins) issue-state))
         (row (svex-eval (ts-head-clock-field :row) read)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears frame 0)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0)
                  (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx)
                  (bitp (caar pins)) (bitp (cadar pins))
                  (ts-head-clock-live-mac-p read)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0)
                  (ts-head-clock-live-mac-p hold) (ts-head-clock-live-mac-p issue)
                  (ts-head-logit-live-columns-p 64 pins issue-state))
             (equal (ts-head-logit-observed-final-store 64 pins issue-state)
                    (loghead 40 (ts-head-logit-integer-dot 64 pins issue-state)))))
  :hints (("Goal"
           :use (ts-head-logit-physical-zero-seeds-the-captured-accumulator
                 (:instance ts-head-logit-column-recurrence
                            (n 64) (acc 0)
                            (prior (ts-row-state-after
                                     (ts-row-state-after
                                      (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                      (list rst rx))
                                     (list hold-rst hold-rx))))
                 (:instance ts-head-logit-expected-dot-truncates-only-the-final-sum
                            (n 64) (acc 0)
                            (prior (ts-row-state-after
                                     (ts-row-state-after
                                      (ts-row-replay earlier-mac (ts-row-replay clears frame))
                                      (list rst rx))
                                     (list hold-rst hold-rx)))))
           :in-theory (union-theories '((:e posp) (:e unsigned-byte-p) (:e integerp) unicity-of-0 fix-of-number
                                        (:type-prescription ts-head-logit-integer-dot))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
