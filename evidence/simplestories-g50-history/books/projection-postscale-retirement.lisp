(in-package "SV")

(include-book "projection-postscale-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/no-duplicatesp" :dir :system))

(defund fq468-projection-scale-takes-result (engine k outs)
  (and (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1)
       (equal (fq468-projection-tile-pin 'result-ready engine k outs) 1)))

(defund fq468-projection-scale-ready-clock (engine k outs)
  (equal (fq468-projection-scale-advance engine k outs)
         (or (not (fq468-projection-scale-valid 3 engine k outs))
             (equal (fq468-projection-tile-pin 'result-ready engine k outs) 1))))

(defun fq468-projection-scale-retirement-window (n k engine outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-projection-scale-retirement-window (1- n) k engine outs)
           (fq468-projection-scale-output-clock engine clock outs)
           (fq468-projection-scale-ready-clock engine clock outs)))))

; Pending tokens are in retirement order, with the oldest valid slot first.
(defund fq468-projection-scale-pending (slots)
  (append (and (nth 3 slots) (list (nth 3 slots)))
          (and (nth 2 slots) (list (nth 2 slots)))
          (and (nth 1 slots) (list (nth 1 slots)))
          (and (nth 0 slots) (list (nth 0 slots)))))

(defun fq468-projection-scale-mark-discarded (tokens)
  (if (endp tokens)
      nil
    (cons (cons :discarded (car tokens))
          (fq468-projection-scale-mark-discarded (cdr tokens)))))

; A physical handshake on the same clock as a flush is counted before the
; other slots are discarded. CLEAR closes the live gate, so its held result
; is discarded even when the receiver asserts ready.
(defund fq468-projection-scale-exit-events (slots advance flush take)
  (let ((last (nth 3 slots)))
    (cond (flush
           (let ((ordered (fq468-projection-scale-pending slots)))
             (if take
                 (cons (cons :retired last) (fq468-projection-scale-mark-discarded (cdr ordered)))
               (fq468-projection-scale-mark-discarded ordered))))
          ((and advance last) (list (cons (if take :retired :discarded) last)))
          (t nil))))

(defun fq468-projection-scale-events (n k engine tiles outs)
  (if (zp n)
      nil
    (let ((step (1- n))
          (clock (+ k (* 2 (1- n)))))
      (append (fq468-projection-scale-events step k engine tiles outs)
              (fq468-projection-scale-exit-events
               (fq468-projection-scale-history step k engine tiles outs)
               (fq468-projection-scale-advance engine clock outs)
               (fq468-projection-scale-flush engine clock outs)
               (fq468-projection-scale-takes-result engine clock outs))))))

(defun fq468-projection-scale-admissions (n k engine tiles outs)
  (if (zp n)
      nil
    (let* ((step (1- n))
           (clock (+ k (* 2 step)))
           (prior (fq468-projection-scale-admissions step k engine tiles outs))
           (record (fq468-projection-scale-issued-data engine tiles clock outs)))
      (if (and (not (fq468-projection-scale-flush engine clock outs))
               (fq468-projection-scale-advance engine clock outs) record)
          (append prior (list (cons step record)))
        prior))))

(defun fq468-projection-scale-event-tokens (events)
  (if (endp events)
      nil
    (cons (cdar events) (fq468-projection-scale-event-tokens (cdr events)))))

(local (defthm fq468-projection-scale-marking-retains-the-exact-tokens
  (equal (fq468-projection-scale-event-tokens (fq468-projection-scale-mark-discarded tokens))
         (list-fix tokens))))

(local (defthm fq468-projection-scale-appending-events-appends-their-tokens
  (equal (fq468-projection-scale-event-tokens (append left right))
         (append (fq468-projection-scale-event-tokens left) (fq468-projection-scale-event-tokens right)))))

(local (defthm fq468-projection-scale-flush-exits-all-pending-tokens
  (implies (or (not take) (nth 3 slots))
           (equal (fq468-projection-scale-event-tokens
                   (fq468-projection-scale-exit-events slots advance t take))
                  (fq468-projection-scale-pending slots)))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-exit-events fq468-projection-scale-pending)))))

(local (defthm fq468-projection-scale-exit-step-conserves-pending-tokens
  (let ((next-slots (cond (flush '(nil nil nil nil))
                          (advance (list incoming (nth 0 slots) (nth 1 slots) (nth 2 slots)))
                          (t slots))))
    (implies (implies take (and advance (nth 3 slots)))
             (equal (append (fq468-projection-scale-event-tokens
                             (fq468-projection-scale-exit-events slots advance flush take))
                            (fq468-projection-scale-pending next-slots))
                    (append (fq468-projection-scale-pending slots)
                            (and (not flush) advance incoming (list incoming))))))
  :hints (("Goal" :in-theory (enable fq468-projection-scale-exit-events fq468-projection-scale-pending)))))

(defthm fq468-projection-scale-handshake-requires-a-valid-slot-and-advance
  (let ((clock (+ k (* 2 n))))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs)
                  (fq468-projection-scale-takes-result engine clock outs))
             (and (fq468-projection-scale-advance engine clock outs)
                  (nth 3 (fq468-projection-scale-history n k engine tiles outs)))))
  :hints (("Goal"
           :use fq468-projection-offered-postscale-result-is-from-its-original-issue
           :in-theory (e/d (fq468-projection-scale-output-clock fq468-projection-scale-ready-clock
                            fq468-projection-scale-takes-result)
                           (fq468-projection-scale-window fq468-projection-scale-history
                            fq468-projection-scale-captured-stages fq468-projection-scale-token-stages nth))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-scale-clear-discards-the-pending-tokens-without-a-handshake
  (let* ((clock (+ k (* 2 n)))
         (prior (fq468-projection-scale-events n k engine tiles outs))
         (slots (fq468-projection-scale-history n k engine tiles outs)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-tile-pin 'clear engine clock outs) 1)
                  (equal (fq468-projection-tile-pin 'live engine clock outs) 0)
                  (fq468-projection-scale-output-clock engine clock outs))
             (and (not (fq468-projection-scale-takes-result engine clock outs))
                  (equal (fq468-projection-scale-history (+ 1 n) k engine tiles outs) '(nil nil nil nil))
                  (equal (fq468-projection-scale-events (+ 1 n) k engine tiles outs)
                         (append prior
                                 (fq468-projection-scale-mark-discarded
                                  (fq468-projection-scale-pending slots)))))))
  :hints (("Goal"
           :expand ((fq468-projection-scale-history (+ 1 n) k engine tiles outs)
                    (fq468-projection-scale-events (+ 1 n) k engine tiles outs))
           :in-theory (e/d (fq468-projection-scale-output-clock fq468-projection-scale-flush
                            fq468-projection-scale-exit-events fq468-projection-scale-takes-result)
                           (fq468-projection-scale-events fq468-projection-scale-history))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-scale-fault-edge-retains-the-sampled-handshake
  (let* ((clock (+ k (* 2 n)))
         (prior (fq468-projection-scale-events n k engine tiles outs))
         (slots (fq468-projection-scale-history n k engine tiles outs)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs)
                  (equal (fq468-projection-tile-pin 'control-error engine clock outs) 1)
                  (fq468-projection-scale-takes-result engine clock outs))
             (and (equal (fq468-projection-scale-history (+ 1 n) k engine tiles outs) '(nil nil nil nil))
                  (equal (fq468-projection-scale-events (+ 1 n) k engine tiles outs)
                         (append prior
                                 (cons (cons :retired (nth 3 slots))
                                       (fq468-projection-scale-mark-discarded
                                        (cdr (fq468-projection-scale-pending slots)))))))))
  :hints (("Goal"
           :use fq468-projection-scale-handshake-requires-a-valid-slot-and-advance
           :expand ((fq468-projection-scale-history (+ 1 n) k engine tiles outs)
                    (fq468-projection-scale-events (+ 1 n) k engine tiles outs))
           :in-theory (e/d (fq468-projection-scale-flush fq468-projection-scale-exit-events)
                           (fq468-projection-scale-events fq468-projection-scale-history nth))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-scale-observed-exits-and-pending-follow-one-admission
  (let* ((step (1- n))
         (clock (+ k (* 2 step)))
         (slots (fq468-projection-scale-history step k engine tiles outs))
         (advance (fq468-projection-scale-advance engine clock outs))
         (flush (fq468-projection-scale-flush engine clock outs))
         (take (fq468-projection-scale-takes-result engine clock outs))
         (record (fq468-projection-scale-issued-data engine tiles clock outs))
         (incoming (and record (cons step record))))
    (implies (and (natp k) (posp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window step k engine tiles outs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-ready-clock engine clock outs))
             (equal (append (fq468-projection-scale-event-tokens
                             (fq468-projection-scale-exit-events slots advance flush take))
                            (fq468-projection-scale-pending
                             (fq468-projection-scale-history n k engine tiles outs)))
                    (append (fq468-projection-scale-pending slots)
                            (and (not flush) advance record (list incoming))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-scale-handshake-requires-a-valid-slot-and-advance (n (1- n)))
                 (:instance fq468-projection-scale-exit-step-conserves-pending-tokens
                            (slots (fq468-projection-scale-history (1- n) k engine tiles outs))
                            (advance (fq468-projection-scale-advance engine (+ k (* 2 (1- n))) outs))
                            (flush (fq468-projection-scale-flush engine (+ k (* 2 (1- n))) outs))
                            (take (fq468-projection-scale-takes-result engine (+ k (* 2 (1- n))) outs))
                            (incoming (let ((record (fq468-projection-scale-issued-data
                                                     engine tiles (+ k (* 2 (1- n))) outs)))
                                        (and record (cons (1- n) record))))))
           :expand ((fq468-projection-scale-history n k engine tiles outs))
           :in-theory (e/d (fq468-projection-scale-exit-events)
                           (fq468-projection-scale-history fq468-projection-scale-window
                            fq468-projection-scale-exit-step-conserves-pending-tokens nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-scale-conservation-survives-a-new-tail
  (implies (equal (append retired pending) admitted)
           (equal (append retired pending incoming)
                  (append admitted incoming)))
  :hints (("Goal" :in-theory (disable acl2::associativity-of-append)))
  :rule-classes nil))

(defthm fq468-projection-scale-accounts-for-every-admitted-token-in-order
  (implies (and (natp k) (natp n)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-retirement-window n k engine outs))
           (equal (append (fq468-projection-scale-event-tokens (fq468-projection-scale-events n k engine tiles outs))
                          (fq468-projection-scale-pending (fq468-projection-scale-history n k engine tiles outs)))
                  (fq468-projection-scale-admissions n k engine tiles outs)))
  :hints (("Goal" :induct (fq468-projection-scale-retirement-window n k engine outs)
           :in-theory (disable fq468-projection-scale-history nth))
          ("Subgoal *1/1"
           :in-theory (enable fq468-projection-scale-pending fq468-projection-scale-history nth))
          ("Subgoal *1/2"
           :use (fq468-projection-scale-observed-exits-and-pending-follow-one-admission
                 (:instance fq468-projection-scale-conservation-survives-a-new-tail
                            (retired (fq468-projection-scale-event-tokens
                                      (fq468-projection-scale-events (1- n) k engine tiles outs)))
                            (pending (fq468-projection-scale-pending
                                      (fq468-projection-scale-history (1- n) k engine tiles outs)))
                            (admitted (fq468-projection-scale-admissions (1- n) k engine tiles outs))
                            (incoming (let* ((clock (+ k (* 2 (1- n))))
                                             (record (fq468-projection-scale-issued-data engine tiles clock outs)))
                                        (and (not (fq468-projection-scale-flush engine clock outs))
                                             (fq468-projection-scale-advance engine clock outs)
                                             record (list (cons (1- n) record)))))))))
  :rule-classes nil)

(local (defthm fq468-projection-scale-admitted-token-has-an-earlier-ordinal
  (implies (and (natp n) (member-equal token (fq468-projection-scale-admissions n k engine tiles outs)))
           (and (natp (car token)) (< (car token) n)))
  :hints (("Goal" :induct (fq468-projection-scale-admissions n k engine tiles outs)))
  :rule-classes nil))

(defthm fq468-projection-scale-admissions-have-unique-issue-identities
  (implies (natp n)
           (no-duplicatesp-equal (fq468-projection-scale-admissions n k engine tiles outs)))
  :hints (("Goal" :induct (fq468-projection-scale-admissions n k engine tiles outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-scale-admitted-token-has-an-earlier-ordinal
                            (n (1- n))
                            (token (cons (1- n) (fq468-projection-scale-issued-data
                                                 engine tiles (+ k (* 2 (1- n))) outs))))))))
