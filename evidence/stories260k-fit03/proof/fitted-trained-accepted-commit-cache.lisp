; Carry the executable cache of a completed STEP through its observed fitted commit.
(in-package "SV")
(include-book "fitted-trained-accepted-cache-to-scoring-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd ts-lpos-layer-clock-is-natural-and-covers-its-prefix
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lfront-layer-clock pos)) (natp (ts-lfront-output-clock pos))
       (<= 94352 (ts-lfront-layer-clock pos)) (<= 108944 (ts-lfront-layer-clock pos))
       (<= 109456 (ts-lfront-layer-clock pos)) (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :in-theory (enable ts-lfront-layer-clock ts-lfront-output-clock ts-latt-clock-span
        ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
        natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-clock-arithmetic
 (implies (unsigned-byte-p 7 pos)
  (let* ((clock (ts-lfront-layer-clock pos)) (normalizer (ts-lpos-fifth-normalizer-clock pos))
         (end (ts-lpos-end-clock pos)) (proj (ts-lpos-fifth-projection-clock pos)))
   (and (natp normalizer) (natp end) (natp proj) (natp (* 4 clock))
        (<= normalizer end) (<= proj end) (<= (ts-lfront-output-clock pos) clock))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (e/d (ts-lpos-fifth-normalizer-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock natp)
                   (ts-lfront-layer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-position-index-in-range
 (implies (and (natp pos) (posp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (and (unsigned-byte-p 7 pos) (natp (1+ pos)) (unsigned-byte-p 7 (1+ pos)) (< pos limit)
       (natp (1- n)) (equal (+ (1+ pos) (1- n)) (+ pos n))))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-prefix-clock-is-natural
 (implies (and (natp pos) (natp n) (<= (+ pos n) limit) (unsigned-byte-p 7 limit))
  (natp (ts-lpos-prefix-clock pos n)))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
     :in-theory (union-theories '((:induction ts-lpos-prefix-clock) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lpos-position-index-in-range ts-lpos-clock-arithmetic)
    :expand ((ts-lpos-prefix-clock pos n))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos 0))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-lpos-sampler-clock-arithmetic-strict
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lpos-commit-clock pos)) (natp (ts-lpos-draw-clock pos)) (natp (ts-lpos-phase-clock pos))
       (< (ts-lpos-end-clock pos) (ts-lpos-commit-clock pos))
       (equal (+ (ts-lpos-fifth-projection-clock pos) 690145) (1- (ts-lpos-commit-clock pos)))))
 :hints (("Goal" :use (ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (ts-lpos-commit-clock ts-lpos-draw-clock ts-lpos-phase-clock ts-lpos-end-clock
        ts-lpos-fifth-projection-clock ts-lfront-layer-clock natp) (ts-lpos-fifth-normalizer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-request-clock-arithmetic
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
  (let* ((k (ts-lpos-request-terminal-clock cached limit)) (proj (ts-lpos-request-projection-clock cached limit))
         (score (ts-lpos-request-before-scoring-clock cached limit)) (commit (ts-lpos-request-commit-clock cached limit)))
   (and (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
     (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use (
    (:instance ts-lpos-prefix-clock-is-natural (pos cached) (n (- limit cached)))
    (:instance ts-lpos-clock-arithmetic (pos limit))
    (:instance ts-lpos-layer-clock-is-natural-and-covers-its-prefix (pos limit))
    (:instance ts-lpos-sampler-clock-arithmetic-strict (pos limit)))
  :in-theory (e/d (ts-lpos-request-terminal-clock ts-lpos-request-projection-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-commit-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock ts-lpos-commit-clock natp
       unsigned-byte-p integer-range-p)
    (ts-lpos-fifth-normalizer-clock ts-lpos-prefix-clock ts-lfront-layer-clock ts-lfront-output-clock))
  :do-not-induct t))))

(local (defthmd ts-lpos-the-accepted-request-length-and-clock-cuts
 (let* ((limit (ts-lpos-request-limit regs)) (k (ts-lpos-request-terminal-clock cached limit))
        (proj (ts-lpos-request-projection-clock cached limit))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (commit (ts-lpos-request-commit-clock cached limit)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
   (and (equal limit (1- (len tape))) (unsigned-byte-p 7 limit)
       (natp k) (natp proj) (natp score) (natp commit) (natp (+ k 520)) (natp (+ k (ts-lpos-end-clock limit)))
       (<= k proj) (<= k score) (<= (+ k 520) commit) (<= (+ k (ts-lpos-end-clock limit)) commit))))
 :hints (("Goal" :use ((:instance ts-lpos-request-clock-arithmetic (limit (ts-lpos-request-limit regs))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit acl2::loghead-identity
      unsigned-byte-p integer-range-p posp natp (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(local (defthmd ts-tailframe-append-associative
 (equal (append (append a b) c) (append a b c))
 :hints (("Goal" :induct (len a) :in-theory (enable binary-append)))))

(local (defthmd ts-kfinal-a-reached-vocabulary-frame-supplies-the-controls-through-the-mass-scan
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-lpos-request-precursor-p rst rx prior regs cached pins)
         (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-link-core-history-p (ts-fb-ticks 264192 score pins) (ts-mp-state-at score pins start))))
 :hints (("Goal" :use (ts-kfinal-request-clearing-clock-cuts
     ts-kfinal-the-accepted-step-keeps-the-sampler-idle-up-through-scoring-entry
     ts-kfinal-an-accepted-step-attaches-the-final-normalizer-to-the-scoring-frame
     (:instance ts-tailbus-the-264192-vocabulary-and-mass-clocks-supply-the-protocol-inputs-before-the-draw
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx prior)))
       (normalized (ts-head-logit-reference-normalization (ts-lpos-request-limit regs)
                        (ts-lpos-model-prefix (len tape) 0 nil tape) tape))))
   :in-theory (union-theories '(
       ts-tailframe-shift-ticks ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number natp
       (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (draw (ts-lpos-request-draw-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
         (ts-lpos-request-precursor-p rst rx prior regs cached pins)
         (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-link-core-history-p (cons (list rst rx) (ts-fb-ticks draw 0 pins)) prior)))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    ts-kfinal-a-reached-vocabulary-frame-supplies-the-controls-through-the-mass-scan
    (:instance ts-tailserial-a-decoded-step-supplies-every-pre-scoring-clock-to-the-packet-parser
       (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-tailframe-join (a (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (b 264192) (k 0))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
       (a (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
       (b (ts-fb-ticks 264192 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))))
  :expand ((ts-mp-state-at 0 pins (ts-lpos-launched-state rst rx prior))
      (append (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins))
              (ts-fb-ticks 264192 (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins)))
   :in-theory (union-theories '(ts-lpos-request-precursor-p ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state ts-lpos-request-draw-clock ts-lpos-request-before-scoring-clock
       ts-row-replay binary-append ts-tailframe-zero acl2::unicity-of-0 car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ fix-of-number (:e natp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
 (implies (natp clear)
   (equal (append (append serial-prefix (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
                     (ts-fb-ticks 268288 0 (nthcdr clear pins)))
          (append serial-prefix (cons (list rst rx) (ts-fb-ticks (+ clear 268288) 0 pins)))))
 :hints (("Goal" :use (
    (:instance ts-tailframe-shift-ticks (n 268288) (j 0) (k clear))
    (:instance ts-tailframe-join (a clear) (b 268288) (k 0))
    (:instance ts-tailframe-append-associative
       (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks clear 0 pins)))
       (c (ts-fb-ticks 268288 0 (nthcdr clear pins)))))
  :in-theory (union-theories '(binary-append acl2::unicity-of-0 fix-of-number
    car-cons cdr-cons (:e endp) (:e consp) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw
 (equal (+ 268288 (ts-kfinal-request-clearing-clock cached limit))
        (ts-lpos-request-draw-clock cached limit))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-clearing-clock ts-kfinal-request-last-layer-clock
     ts-lpos-request-draw-clock ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock
     ts-lpos-end-clock ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-last-ready-p (nthcdr clear pins) (ts-mp-state-at clear pins start))))
 :hints (("Goal" :use (
    (:instance ts-kfinal-request-clearing-clock-cuts (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-accepted-step-keeps-the-sampler-idle-up-through-scoring-entry
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-the-live-accepted-request-supplies-uart-controls-until-the-draw
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
    (:instance ts-kfinal-268288-clocks-separate-clearing-entry-from-the-draw (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-slicing-the-request-history-at-the-vocabulary-frame-preserves-the-generator-history
       (clear (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))))
    (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
      (a serial-prefix) (b (cons (list rst rx) (ts-fb-ticks (ts-lpos-request-draw-clock cached (ts-lpos-request-limit regs)) 0 pins)))
      (prior (ts-row-state-after powerup (list 0 first-rx))))
    (:instance ts-last-the-reset-and-serial-prefix-supply-the-two-draw-words-on-the-original-clock-history
       (prefix (append serial-prefix (cons (list rst rx) (ts-fb-ticks (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) 0 pins))))
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
       (n (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (k 0)
       (prior (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))))
   :in-theory (union-theories '(ts-last-ready-p ts-rng-words-p ts-lpos-launched-state
       ts-head-logit-replay-of-appended-history ts-ft-shifting-the-input-to-any-clock-preserves-its-observations ts-tailframe-zero
       ts-row-replay car-cons cdr-cons endp (:e endp) (:e consp) (:e car) (:e cdr)
       acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0
       fix-of-number natp (:compound-recognizer acl2::natp-compound-recognizer)
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-accepted-vocabulary-window-preserves-each-cache-word-at-commit
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (end (ts-lpos-request-commit-clock cached limit)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset) (booleanp v)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p end pins start))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at end pins start))
          (ts-kbus-original v head col inner ell (ts-mp-state-at score pins start)))))
 :hints (("Goal" :use (
     ts-kfinal-the-qualified-request-supplies-the-ready-sampler-frame
     (:instance ts-kfinal-request-clearing-clock-cuts (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-kfinal-an-accepted-step-attaches-the-final-normalizer-to-the-scoring-frame
       (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
     (:instance ts-kfinal-the-flat-post-clear-trace-retains-the-cache-at-the-commit
       (pos (ts-lpos-request-limit regs))
       (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
       (pins (nthcdr (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix
                                        (ts-row-state-after powerup (list 0 first-rx))))))))
  :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number natp
      (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kfinal-an-accepted-live-step-delivers-the-full-executable-cache-at-commit
 (let* ((reset (ts-row-state-after powerup (list 0 first-rx)))
        (prior (ts-row-replay serial-prefix reset))
        (start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (end (ts-lpos-request-commit-clock cached limit))
        (out (ts-mp-state-at end pins start)))
 (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
       (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p end pins start))
    (ts-kframe-cache-prefix-agrees-p (len tape) 0 out (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
 :hints (("Goal" :use (
   (:instance ts-kfinal-accepted-terminal-cache-remains-through-the-vocabulary-entry
      (prior (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
   (:instance ts-kframe-cache-prefix-agrees-p-necc
      (pos (len tape)) (progressed 0) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
      (prior (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx))))))
      (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
           (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
           (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
      (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
           (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
           (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
      (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
           (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
           (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
      (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
           (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
           (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
      (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
           (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
                  pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
           (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))))
  :expand ((ts-kframe-cache-prefix-agrees-p (len tape) 0
      (ts-mp-state-at (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs))
           pins (ts-lpos-launched-state rst rx (ts-row-replay serial-prefix (ts-row-state-after powerup (list 0 first-rx)))))
      (ts-lpos-model-prefix (len tape) 0 nil tape) tape))
  :in-theory (union-theories '(ts-kfinal-the-accepted-vocabulary-window-preserves-each-cache-word-at-commit)
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
