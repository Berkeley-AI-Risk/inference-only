(in-package "SV")

(include-book "head-group-results" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund fq468-head-result-route-clock (wrapper datapath shell argmax k outs)
  (let* ((row (fq468-projection-tile-pin 'result-row wrapper k outs))
         (last-row (fq468-projection-tile-pin 'result-last wrapper k outs))
         (expected (fq468-projection-tile-pin 'head-result-index datapath k outs))
         (qualified (and (equal (fq468-projection-tile-pin 'fault datapath k outs) 0)
                         (equal (fq468-projection-tile-pin 'clear shell k outs) 0)
                         (equal row expected)
                         (equal last-row (if (equal expected 4018) 1 0))))
         (scan (equal (fq468-projection-tile-pin 'phase shell k outs) 20))
         (offer (and qualified (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) 1)))
         (accept (and scan (equal (fq468-projection-tile-pin 'row-ready argmax k outs) 1)))
         (retire (and accept offer (equal (fq468-projection-tile-pin 'fault shell k outs) 0))))
    (and (equal (fq468-projection-tile-pin 'phase datapath k outs) 8)
         (equal (fq468-projection-tile-pin 'result-ready wrapper k outs)
                (if (and qualified accept (equal (fq468-projection-tile-pin 'fault shell k outs) 0)) 1 0))
         (equal (fq468-projection-tile-pin 'head-result-transfer shell k outs) (if retire 1 0))
         (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs)
                (if (and retire (equal last-row 1)) 1 0))
         (equal (fq468-projection-tile-pin 'row-valid argmax k outs) (if (and scan offer) 1 0))
         (equal (fq468-projection-tile-pin 'row-index argmax k outs) (if offer row 0))
         (equal (fq468-projection-tile-pin 'row-scaled argmax k outs)
                (if offer (fq468-projection-tile-pin 'result-raw wrapper k outs) 0))
         (equal (fq468-projection-tile-pin 'row-exp argmax k outs)
                (if offer (fq468-projection-tile-pin 'result-exponent wrapper k outs) 0))
         (equal (fq468-projection-tile-pin 'row-last argmax k outs) (if offer last-row 0)))))

(defthm fq468-head-projection-and-argmax-transfer-the-same-encoded-row
  (let ((row (fq468-projection-tile-pin 'result-row wrapper k outs))
        (raw (fq468-projection-tile-pin 'result-raw wrapper k outs))
        (exp (fq468-projection-tile-pin 'result-exponent wrapper k outs)))
    (implies (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                  (equal (fq468-projection-tile-pin 'fault shell k outs) 0)
                  (implies (fq468-projection-wrapper-takes-result wrapper k outs)
                           (and (natp group) (unsigned-byte-p 13 row)
                                (equal (fq468-projection-tile-pin 'row-base engine k outs) (* 64 group))
                                (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))))
             (and (equal (fq468-projection-wrapper-takes-result wrapper k outs)
                         (fq468-head-row-take argmax k outs))
                  (implies (fq468-head-row-take argmax k outs)
                           (and (equal (fq468-head-offered-row argmax k outs)
                                       (fq468-head-encode-projection-result
                                        group (fq468-projection-result-wrapper-record engine wrapper k outs)))
                                (equal (fq468-projection-tile-pin 'row-last argmax k outs)
                                       (if (equal row 4018) 1 0))
                                (equal (fq468-projection-tile-pin 'head-result-transfer shell k outs) 1)
                                (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs)
                                       (if (equal row 4018) 1 0)))))))
  :hints (("Goal"
           :in-theory (e/d (fq468-head-result-route-clock fq468-projection-wrapper-takes-result
                            fq468-head-row-take fq468-head-offered-row fq468-head-encode-projection-result
                            fq468-projection-result-wrapper-record bitops::cancel-logext-under-loghead
                            acl2::loghead-identity unsigned-byte-p integer-range-p)
                           (loghead logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-clear-suppresses-both-row-transfers-in-head-phase
  (implies (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                (equal (fq468-projection-tile-pin 'clear shell k outs) 1))
           (and (not (fq468-projection-wrapper-takes-result wrapper k outs))
                (not (fq468-head-row-take argmax k outs))
                (equal (fq468-projection-tile-pin 'head-result-transfer shell k outs) 0)
                (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs) 0)))
  :hints (("Goal" :in-theory (enable fq468-head-result-route-clock fq468-head-row-take
                                    fq468-projection-wrapper-takes-result)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-shell-fault-closes-the-projection-result-handshake
  (implies (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                (equal (fq468-projection-tile-pin 'fault shell k outs) 1))
           (and (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 0)
                (not (fq468-projection-wrapper-takes-result wrapper k outs))
                (equal (fq468-projection-tile-pin 'head-result-transfer shell k outs) 0)
                (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs) 0)))
  :hints (("Goal" :in-theory (enable fq468-head-result-route-clock
                                    fq468-projection-wrapper-takes-result)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-head-group-route-window (n k group engine wrapper datapath shell argmax outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-head-group-route-window (1- n) k group engine wrapper datapath shell argmax outs)
           (fq468-head-result-route-clock wrapper datapath shell argmax clock outs)
           (equal (fq468-projection-tile-pin 'fault shell clock outs) 0)
           (implies (fq468-projection-wrapper-takes-result wrapper clock outs)
                    (and (natp group)
                         (unsigned-byte-p 13 (fq468-projection-tile-pin 'result-row wrapper clock outs))
                         (equal (fq468-projection-tile-pin 'row-base engine clock outs) (* 64 group))
                         (unsigned-byte-p 50 (fq468-projection-tile-pin 'result-raw wrapper clock outs))
                         (unsigned-byte-p 8 (fq468-projection-tile-pin 'result-exponent wrapper clock outs))))))))

(defun fq468-head-argmax-observed-rows (n k argmax outs)
  (if (zp n)
      nil
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-head-argmax-observed-rows (1- n) k argmax outs)))
      (if (fq468-head-row-take argmax clock outs)
          (append prior (list (fq468-head-offered-row argmax clock outs)))
        prior))))

(local
 (defthm fq468-head-encode-appended-results
   (equal (fq468-head-encode-projection-results group (append left right))
          (append (fq468-head-encode-projection-results group left)
                  (fq468-head-encode-projection-results group right)))))

(defthm fq468-head-argmax-receives-the-ordered-projection-group-records
  (implies (fq468-head-group-route-window n k group engine wrapper datapath shell argmax outs)
           (equal (fq468-head-argmax-observed-rows n k argmax outs)
                  (fq468-head-encode-projection-results
                   group (fq468-projection-wrapper-observed-results n k engine wrapper outs))))
  :hints (("Goal"
           :induct (fq468-head-group-route-window n k group engine wrapper datapath shell argmax outs)
           :in-theory (disable fq468-head-result-route-clock fq468-head-row-take
                               fq468-head-offered-row fq468-projection-wrapper-takes-result
                               fq468-projection-result-wrapper-record fq468-head-encode-projection-result))
          ("Subgoal *1/2"
           :use ((:instance fq468-head-projection-and-argmax-transfer-the-same-encoded-row
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

; The gaps use the same route as the group windows. A quiet wrapper gap
; therefore contributes no argmax acceptance, even if it holds valid low
; for an arbitrary number of clocks.
(defun fq468-head-result-route-cuts (cuts group k engine wrapper datapath shell argmax outs)
  (if (endp cuts)
      t
    (let* ((gap (caar cuts))
           (clocks (cadar cuts))
           (start (+ k (* 2 gap))))
      (and (fq468-head-group-route-window gap k group engine wrapper datapath shell argmax outs)
           (fq468-head-group-route-window clocks start group engine wrapper datapath shell argmax outs)
           (fq468-head-result-route-cuts (cdr cuts) (+ 1 group) (+ start (* 2 clocks))
                                         engine wrapper datapath shell argmax outs)))))

(defun fq468-head-cut-clocks (cuts)
  (if (endp cuts)
      0
    (+ (nfix (caar cuts)) (nfix (cadar cuts)) (fq468-head-cut-clocks (cdr cuts)))))

(local
 (defthm fq468-head-group-result-window-has-a-positive-length
   (implies (fq468-head-group-result-window n k group xs input-exp image engine tiles wrapper outs)
            (posp n))
   :hints (("Goal" :in-theory (enable fq468-head-group-result-window)))
   :rule-classes :forward-chaining))

(defthm fq468-head-argmax-observed-rows-split
  (implies (and (natp left) (natp right) (natp k))
           (equal (fq468-head-argmax-observed-rows (+ left right) k argmax outs)
                  (append (fq468-head-argmax-observed-rows left k argmax outs)
                          (fq468-head-argmax-observed-rows right (+ k (* 2 left)) argmax outs))))
  :hints (("Goal" :induct (fq468-head-argmax-observed-rows right (+ k (* 2 left)) argmax outs)
           :in-theory (disable fq468-head-offered-row fq468-head-row-take))
          ("Subgoal *1/2" :expand ((fq468-head-argmax-observed-rows (+ left right) k argmax outs))))
  :rule-classes nil)

(defthm fq468-head-argmax-cut-calendar-receives-exactly-the-wrapper-transcript
  (implies (and (fq468-head-completed-group-cuts cuts group k xs input-exp image engine tiles wrapper outs)
                (fq468-head-result-route-cuts cuts group k engine wrapper datapath shell argmax outs))
           (equal (fq468-head-argmax-observed-rows (fq468-head-cut-clocks cuts) k argmax outs)
                  (fq468-head-observed-group-cuts cuts group k engine wrapper outs)))
  :hints (("Goal"
           :induct (fq468-head-completed-group-cuts cuts group k xs input-exp image engine tiles wrapper outs)
           :in-theory (disable fq468-head-group-result-window fq468-head-group-route-window
                               fq468-head-argmax-observed-rows fq468-projection-wrapper-observed-results
                               fq468-head-encode-projection-result)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/3"
           :use ((:instance fq468-head-argmax-observed-rows-split
                            (left (caar cuts)) (right (+ (cadar cuts) (fq468-head-cut-clocks (cdr cuts)))))
                 (:instance fq468-head-argmax-observed-rows-split
                            (left (cadar cuts)) (right (fq468-head-cut-clocks (cdr cuts)))
                            (k (+ k (* 2 (caar cuts)))))
                 (:instance fq468-head-argmax-receives-the-ordered-projection-group-records
                            (n (caar cuts)))
                 (:instance fq468-head-argmax-receives-the-ordered-projection-group-records
                            (n (cadar cuts)) (k (+ k (* 2 (caar cuts)))))))
          ("Subgoal *1/1" :expand ((fq468-head-argmax-observed-rows 0 k argmax outs))))
  :rule-classes nil)

(defthm fq468-head-argmax-accepts-all-4019-model-logits-in-order
  (implies (and (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles wrapper outs)
                (fq468-head-result-route-cuts cuts 0 k engine wrapper datapath shell argmax outs))
           (let ((rows (fq468-head-argmax-observed-rows (fq468-head-cut-clocks cuts) k argmax outs)))
             (and (equal rows (fq468-head-model-logits xs input-exp image))
                  (equal (len rows) 4019))))
  :hints (("Goal"
           :use (fq468-head-job7-qualified-group-retirements-carry-all-4019-logits
                 (:instance fq468-head-argmax-cut-calendar-receives-exactly-the-wrapper-transcript (group 0)))
           :in-theory (disable fq468-head-completed-group-cuts fq468-head-result-route-cuts
                               fq468-head-observed-group-cuts fq468-head-argmax-observed-rows)
           :do-not-induct t))
  :rule-classes nil)
