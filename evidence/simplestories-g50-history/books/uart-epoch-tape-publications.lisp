(in-package "SV")

(include-book "shell-tape-publication-gaps" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-generated-tape-publication" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund fq468-epoch-publication-token (event)
  (b* (((assocs kind low high winner) event))
    (if (eq kind :append)
        (logapp 8 low high)
      winner)))

(defund fq468-epoch-framed-append-publishes-at (event offer envs outs)
  (b* (((assocs low high idle-clocks previous prior) event)
       (frame (fq468-uart-framed-command-crc-clock 0 low high idle-clocks prior)))
    (and (equal offer (+ 2 frame))
         (fq468-uart-framed-parser-input
          (fq468-uart-framed-command-bytes 0 low high) idle-clocks previous prior envs outs)
         (equal (car (fq468-uart-request-prefix-at (+ 2 prior) outs)) 0)
         (fq468-clock (fq468-uart-step-frame-ports-fsm-constraints) frame envs outs)
         (equal (fq468-uart-request-prefix-pin 'phase-seen frame outs) 0)
         (unsigned-byte-p 8 low) (unsigned-byte-p 4 high) (< (logapp 8 low high) 4019)
         (equal (fq468-uart-step-frame-pin 'active-seen offer outs) 1)
         (fq468-uart-append-tape-contacts offer envs outs))))

(defund fq468-epoch-publication-event-clock (event k envs outs)
  (case (cdr (assoc 'kind event))
    (:append (fq468-epoch-framed-append-publishes-at event k envs outs))
    (:generated
     (and (fq468-shell-healthy-generated-publication-clock k envs outs)
          (equal (fq468-head-tape-pin 'token-seen k outs) (cdr (assoc 'winner event)))))
    (otherwise nil)))

(defun fq468-epoch-publication-calendar (events tail k envs outs)
  (if (endp events)
      (and (natp tail) (fq468-shell-publication-quiet-window tail k envs outs))
    (let* ((event (car events))
           (gap (cdr (assoc 'gap event)))
           (clk (+ k (* 2 gap))))
      (and (natp gap)
           (fq468-shell-publication-quiet-window gap k envs outs)
           (fq468-epoch-publication-event-clock event clk envs outs)
           (fq468-epoch-publication-calendar (cdr events) tail (+ 2 clk) envs outs)))))

(defun fq468-epoch-publication-calendar-clocks (events tail)
  (if (endp events)
      (nfix tail)
    (+ 1 (nfix (cdr (assoc 'gap (car events))))
       (fq468-epoch-publication-calendar-clocks (cdr events) tail))))

(defun fq468-epoch-publication-tokens (events)
  (if (endp events)
      nil
    (cons (fq468-epoch-publication-token (car events))
          (fq468-epoch-publication-tokens (cdr events)))))

(defun fq468-index-epoch-publication-tokens (tokens slot)
  (if (endp tokens)
      nil
    (cons (cons slot (car tokens))
          (fq468-index-epoch-publication-tokens (cdr tokens) (+ 1 slot)))))

(local
 (defthm fq468-epoch-publication-calendar-clock-count-is-natural
   (natp (fq468-epoch-publication-calendar-clocks events tail))
   :rule-classes :type-prescription))

(local
 (defthm fq468-epoch-publication-event-determines-one-indexed-token
   (let* ((outs (fq468-outputs envs initst))
          (count (fq468-tape-pin 'count-seen k outs)))
     (implies (fq468-epoch-publication-event-clock event k envs outs)
              (and (natp count)
                   (equal (fq468-tape-pin 'count-seen (+ 2 k) outs) (+ 1 count))
                   (equal (fq468-shell-tape-publications 1 k envs outs)
                          (list (cons count (fq468-epoch-publication-token event)))))))
   :hints (("Goal"
            :use ((:instance fq468-g50-a-framed-append-publishes-the-exact-token-in-the-live-epoch-tape
                    (low (cdr (assoc 'low event))) (high (cdr (assoc 'high event)))
                    (idle-clocks (cdr (assoc 'idle-clocks event))) (previous (cdr (assoc 'previous event)))
                    (prior (cdr (assoc 'prior event))))
                  fq468-g50-a-healthy-generated-commit-publishes-the-selected-token-at-the-next-slot)
            :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-epoch-publication-event-clock fq468-epoch-framed-append-publishes-at
                           fq468-epoch-publication-token))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-an-epoch-publishes-in-order-from-framed-appends-and-generated-commits
  (let* ((outs (fq468-outputs envs initst))
         (n (fq468-epoch-publication-calendar-clocks events tail))
         (count (fq468-tape-pin 'count-seen k outs)))
    (implies (and (natp k) (natp count)
                  (fq468-epoch-publication-calendar events tail k envs outs))
             (and (equal (fq468-shell-tape-publications n k envs outs)
                         (fq468-index-epoch-publication-tokens (fq468-epoch-publication-tokens events) count))
                  (equal (fq468-tape-pin 'count-seen (+ k (* 2 n)) outs)
                         (+ count (len events))))))
  :hints (("Goal"
           :induct (fq468-epoch-publication-calendar events tail k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-tape-pin fq468-epoch-publication-event-clock
                               fq468-shell-publication-quiet-window fq468-shell-tape-publications
                               fq468-epoch-publication-token)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq468-g50-live-tape-without-append-or-commit-has-no-publications (n tail))))
          ("Subgoal *1/3"
           :use ((:instance fq468-g50-live-tape-without-append-or-commit-has-no-publications
                   (n (cdr (assoc 'gap (car events)))))
                 (:instance fq468-epoch-publication-event-determines-one-indexed-token
                   (event (car events)) (k (+ k (* 2 (cdr (assoc 'gap (car events)))))))
                 (:instance fq468-g50-tape-publications-concatenate-at-the-shared-clock
                   (n (cdr (assoc 'gap (car events))))
                   (m (+ 1 (fq468-epoch-publication-calendar-clocks (cdr events) tail)))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-tape-publications-concatenate-at-the-shared-clock
                   (n 1) (m (fq468-epoch-publication-calendar-clocks (cdr events) tail))
                   (k (+ k (* 2 (cdr (assoc 'gap (car events)))))) (outs (fq468-outputs envs initst))))
           :do-not-induct t))
  :rule-classes nil)
