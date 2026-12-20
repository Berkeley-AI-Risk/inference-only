(in-package "SV")

(include-book "service-uart-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; A ready transaction can be identified before the capture and before
; observing any output samples. The hardware bridge may instead be
; waiting, cancelled by CLEAR, or unable to report a faulting result.
(defund fq684-deliverable (k outs)
  (and (fq684-uart-pending-p k outs)
       (equal (fq684-uart-pin 'active-seen k outs) 1)
       (equal (fq684-uart-pin 'failed-seen k outs) 0)
       (equal (fq684-uart-pin 'locked-seen k outs) 1)
       (equal (fq684-uart-pin 'shell-fail-seen k outs) 0)
       (equal (fq684-uart-pin 'child-seen k outs) 0)
       (equal (fq684-uart-pin 'clear-q k outs) 0)
       (equal (fq676-pin 'phase-seen k outs) 22)))

(defthm fq684-g50-ready-delivers-and-capture-is-owned
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n)))
    (implies (fq684-history reset n envs outs)
             (and (implies (fq684-deliverable k outs) (fq684-uart-capture-p k outs))
                  (implies (fq684-uart-capture-p k outs)
                           (and (equal (fq676-pin 'phase-seen k outs) 22)
                                (fq684-active k outs)
                                (fq684-uart-pending-p k outs)
                                (equal (fq676-pin 'token-take-seen k outs) 1)
                                (not (fq684-uart-pending-p (+ 2 k) outs)))))))
  :hints (("Goal"
           :use ((:instance fq684-uart-capture-and-step-ownership
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-uart-step-wait-and-result-capture
                    (reset (+ 2 reset)) (n (1- n)) (k (fq684-time reset n)))
                 (:instance fq684-uart-shell-observers-agree
                    (outs (fq468-outputs envs initst)) (k (fq684-time reset n))))
           :in-theory (e/d (fq684-history fq684-deliverable fq684-active (:e fq684-live)
                            fq684-uart-step-accepted-p)
                           ((tau-system) fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)


; Separate this stage from the wire guarantee so that truncated traces
; also establish ownership, the read history and the exact tape change.
(defthm fq684-g50-captured-step
  (let* ((outs (fq468-outputs envs initst)) (k (fq684-time reset n))
         (rec (fq684-transcript reset n outs)) (i (nth 0 rec))
         (start (fq684-time reset i))
         (source (fq684-service reset i envs outs))
         (base (fq676-pin 'committed-seen start outs))
         (token (fq684-win-pin 'generated k outs)))
    (implies (and (fq684-history reset n envs outs)
                  (fq684-win-history reset n envs outs)
                  (or (fq684-deliverable k outs) (fq684-uart-capture-p k outs)))
             (and (fq684-uart-capture-p k outs)
                  (posp i) (< i n)
                  (fq684-uart-step-accepted-p start outs)
                  (equal (nth 1 (fq684-uart-decision (+ 2 reset) (1- i) start envs outs)) 1)
                  (equal (fq676-pin 'phase-seen start outs) 0)
                  (equal (fq676-pin 'phase-seen (+ 2 start) outs) 1)
                  (natp base) (< base (len source))
                  (equal (nth 3 rec) (fq684-slots base (len source)))
                  (equal (nth 4 rec) (nthcdr base source))
                  (equal (fq676-pin 'committed-seen k outs) (len source))
                  (< token 4019)
                  (equal (fq684-winners reset n outs) (list token))
                  (equal (nth 5 rec) (list token))
                  (equal (fq684-tape reset n outs) (append source (list token)))
                  (equal (fq684-service reset n envs outs) (append source (list token))))))
  :hints (("Goal"
           :use (fq684-g50-ready-delivers-and-capture-is-owned
                 fq684-g50-owned-opening
                 fq684-g50-every-held-token-has-the-exact-replayed-suffix
                 fq684-g50-held-token-is-its-own-unique-winner
                 fq684-g50-service-from-reset)
           :in-theory (e/d (fq684-history) ((tau-system) fq468-outputs fq684-service
                            fq684-winners fq684-transcript fq684-slots nth nthcdr binary-append))
           :do-not-induct t))
  :rule-classes nil)
