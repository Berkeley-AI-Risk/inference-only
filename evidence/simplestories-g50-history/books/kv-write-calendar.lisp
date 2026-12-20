(in-package "SV")

(include-book "kv-write-shadow-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-request-taken (cache k outs)
  (and (equal (fq468-projection-tile-pin 'write-valid cache k outs) 1)
       (equal (fq468-projection-tile-pin 'write-ready cache k outs) 1)))

(defund fq468-kv-write-completion-taken (cache k outs)
  (and (equal (fq468-projection-tile-pin 'completion-valid cache k outs) 1)
       (equal (fq468-projection-tile-pin 'completion-ready cache k outs) 1)))

(defund fq468-kv-write-completed-count (cache k outs)
  (if (equal (fq468-projection-tile-pin 'state cache k outs) 4)
      18
    (+ (* 9 (nfix (fq468-projection-tile-pin 'head cache k outs)))
       (nfix (fq468-projection-tile-pin 'word cache k outs)))))

(defund fq468-kv-write-issued-count (cache k outs)
  (+ (fq468-kv-write-completed-count cache k outs)
     (if (equal (fq468-projection-tile-pin 'state cache k outs) 3) 1 0)))

(defund fq468-kv-write-descriptor (cache k outs)
  (list (fq468-projection-tile-pin 'write-layer cache k outs)
        (fq468-projection-tile-pin 'write-position cache k outs)
        (fq468-projection-tile-pin 'write-head cache k outs)
        (fq468-projection-tile-pin 'write-word cache k outs)
        (fq468-projection-tile-pin 'write-shadow cache k outs)))

(defund fq468-kv-write-reference-descriptor (layer position ordinal)
  (let* ((head (if (< ordinal 9) 0 1))
         (word (- ordinal (* 9 head))))
    (list layer position head word (fq468-kv-write-shadow-address layer position head word))))

; The guarded cache writes one word at a time and holds its descriptor in
; WRITE_WAIT until a good completion. This interval ends when both rows
; have persisted. The semantic COMMIT, which advances the prefix, is later.
(defund fq468-kv-write-clock (layer position cache k outs)
  (let* ((next (+ 2 k))
         (state (fq468-projection-tile-pin 'state cache k outs))
         (head (fq468-projection-tile-pin 'head cache k outs))
         (word (fq468-projection-tile-pin 'word cache k outs))
         (issue (fq468-kv-write-request-taken cache k outs))
         (complete (fq468-kv-write-completion-taken cache k outs))
         (last (and (equal head 1) (equal word 8))))
    (and (natp layer) (< layer 6) (natp position) (< position 2048)
         (member-equal state '(2 3 4))
         (or (equal head 0) (equal head 1))
         (natp word) (< word 9)
         (equal (fq468-projection-tile-pin 'write-valid cache k outs) (if (equal state 2) 1 0))
         (equal (fq468-projection-tile-pin 'completion-ready cache k outs) (if (equal state 3) 1 0))
         (implies issue
                  (and (equal (fq468-projection-tile-pin 'write-layer cache k outs) layer)
                       (equal (fq468-projection-tile-pin 'write-position cache k outs) position)
                       (equal (fq468-projection-tile-pin 'write-head cache k outs) head)
                       (equal (fq468-projection-tile-pin 'write-word cache k outs) word)
                       (equal (fq468-projection-tile-pin 'write-shadow cache k outs)
                              (fq468-kv-write-shadow-address layer position head word))))
         (implies complete (equal (fq468-projection-tile-pin 'completion-fault cache k outs) 0))
         (equal (fq468-projection-tile-pin 'state cache next outs)
                (cond (issue 3) (complete (if last 4 2)) (t state)))
         (equal (fq468-projection-tile-pin 'head cache next outs)
                (if (and complete (equal word 8)) 1 head))
         (equal (fq468-projection-tile-pin 'word cache next outs)
                (cond ((not complete) word) ((not (equal word 8)) (+ 1 word)) (last 8) (t 0)))
         (equal (fq468-projection-tile-pin 'persisted cache next outs)
                (if (or (equal state 4) (and complete last)) 1 0))
         (equal (fq468-projection-tile-pin 'prefixes cache next outs)
                (fq468-projection-tile-pin 'prefixes cache k outs)))))

(defun fq468-kv-write-window (n k layer position cache outs)
  (if (zp n)
      t
    (and (fq468-kv-write-clock layer position cache k outs)
         (fq468-kv-write-window (1- n) (+ 2 k) layer position cache outs))))

(defun fq468-kv-write-request-history (n k cache outs)
  (if (zp n)
      nil
    (let ((remaining (fq468-kv-write-request-history (1- n) (+ 2 k) cache outs)))
      (if (fq468-kv-write-request-taken cache k outs)
          (cons (fq468-kv-write-descriptor cache k outs) remaining)
        remaining))))

(defun fq468-kv-write-completion-count (n k cache outs)
  (if (zp n)
      0
    (+ (if (fq468-kv-write-completion-taken cache k outs) 1 0)
       (fq468-kv-write-completion-count (1- n) (+ 2 k) cache outs))))

(defun fq468-kv-write-reference-history (n ordinal layer position)
  (if (zp n)
      nil
    (cons (fq468-kv-write-reference-descriptor layer position ordinal)
          (fq468-kv-write-reference-history (1- n) (+ 1 ordinal) layer position))))

(local (defthm fq468-kv-write-clock-retires-only-the-active-rank
  (let ((issue (fq468-kv-write-request-taken cache k outs))
        (complete (fq468-kv-write-completion-taken cache k outs)))
    (implies (fq468-kv-write-clock layer position cache k outs)
             (and (equal (fq468-kv-write-issued-count cache (+ 2 k) outs)
                         (+ (fq468-kv-write-issued-count cache k outs) (if issue 1 0)))
                  (equal (fq468-kv-write-completed-count cache (+ 2 k) outs)
                         (+ (fq468-kv-write-completed-count cache k outs) (if complete 1 0)))
                  (implies issue
                           (equal (fq468-kv-write-descriptor cache k outs)
                                  (fq468-kv-write-reference-descriptor
                                   layer position (fq468-kv-write-issued-count cache k outs))))
                  (equal (fq468-projection-tile-pin 'prefixes cache (+ 2 k) outs)
                         (fq468-projection-tile-pin 'prefixes cache k outs)))))
  :hints (("Goal"
           :in-theory (enable fq468-kv-write-clock fq468-kv-write-request-taken fq468-kv-write-completion-taken
                              fq468-kv-write-completed-count fq468-kv-write-issued-count
                              fq468-kv-write-descriptor fq468-kv-write-reference-descriptor)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-kv-write-window-keeps-one-ordered-layer-position-ledger
  (let* ((end (+ k (* 2 n)))
         (issued (fq468-kv-write-issued-count cache k outs))
         (requests (fq468-kv-write-request-history n k cache outs)))
    (implies (and (natp n) (natp k) (fq468-kv-write-window n k layer position cache outs))
             (and (equal (fq468-kv-write-issued-count cache end outs) (+ issued (len requests)))
                  (equal (fq468-kv-write-completed-count cache end outs)
                         (+ (fq468-kv-write-completed-count cache k outs)
                            (fq468-kv-write-completion-count n k cache outs)))
                  (equal requests (fq468-kv-write-reference-history (len requests) issued layer position))
                  (equal (fq468-projection-tile-pin 'prefixes cache end outs)
                         (fq468-projection-tile-pin 'prefixes cache k outs)))))
  :hints (("Goal" :induct (fq468-kv-write-window n k layer position cache outs)
           :in-theory (disable fq468-kv-write-clock fq468-kv-write-descriptor fq468-kv-write-reference-descriptor))
          ("Subgoal *1/2"
           :use (fq468-kv-write-clock-retires-only-the-active-rank)
           :in-theory (disable fq468-kv-write-clock fq468-kv-write-completed-count fq468-kv-write-issued-count
                               fq468-kv-write-descriptor fq468-kv-write-reference-descriptor)))
  :rule-classes nil)

(defthm fq468-kv-write-pending-contains-two-completed-head-rows-before-commit
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'state cache k outs) 2)
                  (equal (fq468-projection-tile-pin 'head cache k outs) 0)
                  (equal (fq468-projection-tile-pin 'word cache k outs) 0)
                  (fq468-kv-write-window n k layer position cache outs)
                  (equal (fq468-projection-tile-pin 'state cache end outs) 4))
             (and (equal (fq468-kv-write-request-history n k cache outs)
                         (fq468-kv-write-reference-history 18 0 layer position))
                  (equal (fq468-kv-write-completion-count n k cache outs) 18)
                  (equal (fq468-projection-tile-pin 'prefixes cache end outs)
                         (fq468-projection-tile-pin 'prefixes cache k outs)))))
  :hints (("Goal"
           :use (fq468-kv-write-window-keeps-one-ordered-layer-position-ledger)
           :in-theory (e/d (fq468-kv-write-completed-count fq468-kv-write-issued-count)
                           (fq468-kv-write-window fq468-kv-write-request-history fq468-kv-write-completion-count
                            fq468-kv-write-reference-history))
           :do-not-induct t))
  :rule-classes nil)
