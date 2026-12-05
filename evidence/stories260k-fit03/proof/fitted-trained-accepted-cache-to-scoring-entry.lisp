; Carry the terminal fitted reference cache and normalized frame to scoring entry.
(in-package "SV")
(include-book "fitted-trained-flat-sampled-commit-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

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

(local (defthmd ts-kfinal-the-first-ticked-pin-is-the-window-start
 (implies (posp n)
   (equal (nth 0 (ts-fb-ticks n k pins)) (nth k pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n k pins))
    :in-theory (union-theories '(posp nth zp car-cons cdr-cons (:e zp) (:e equal) (:e consp))
       (theory 'minimal-theory)) :do-not-induct t))))

(local (defun ts-kfinal-body-suffix-induct (s n pins prior)
 (if (or (zp n) (endp pins)) (list s prior)
    (ts-kfinal-body-suffix-induct (ts-body-next-coordinate s) (1- n)
                  (cdr pins) (ts-row-state-after prior (car pins))))))

(defthmd ts-kfinal-a-qualified-running-prefix-has-qualified-suffixes
 (let* ((suffix (nthcdr n pins)) (out (ts-row-replay (take n pins) prior))
        (coord (ts-body-current suffix out)))
 (implies (and (natp n) (<= n (len pins)) (equal s (ts-body-current pins prior))
               (ts-body-canonical-active-p s) (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
  (and (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord suffix)
       (ts-run-contacts-p suffix out))))
 :hints (("Goal" :induct (ts-kfinal-body-suffix-induct s n pins prior)
   :in-theory (union-theories '((:induction ts-kfinal-body-suffix-induct) posp zp natp endp len
       (:e zp) (:e len) (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement)
    :expand ((take n pins) (nthcdr n pins)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (ts-row-replay (take n pins) prior)
       (:free (ps) (ts-row-replay (cons (car pins) ps) prior)))
    :in-theory (union-theories '(posp zp natp nfix endp len acl2::commutativity-of-+ car-cons cdr-cons (:e len)
        (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ((:instance acl2::take-of-zero (x pins)))
    :expand ((take n pins) (ts-row-replay nil prior) (nthcdr n pins))
    :in-theory (union-theories '(posp zp natp nfix endp len acl2::commutativity-of-+ car-cons cdr-cons (:e len)
        (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fb-length (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth))))))

(local (defun ts-lpos-tick-prefix-induct (n m k)
 (if (zp n) (list m k) (ts-lpos-tick-prefix-induct (1- n) (1- m) (1+ k)))))

(local (defthmd ts-lpos-ticks-restrict-to-a-prefix
 (implies (and (natp n) (natp m) (natp k) (<= n m))
  (equal (take n (ts-fb-ticks m k pins)) (ts-fb-ticks n k pins)))
 :hints (("Goal" :induct (ts-lpos-tick-prefix-induct n m k)
   :in-theory (e/d (ts-fb-ticks take natp zp) (nth))))))

(local (defthmd ts-tailframe-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins)) (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins) :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-tailframe-shift-ticks
 (implies (and (natp n) (natp j) (natp k))
   (equal (ts-fb-ticks n j (nthcdr k pins)) (ts-fb-ticks n (+ j k) pins)))
 :hints (("Goal" :induct (ts-fb-ticks n j pins) :in-theory (e/d (ts-fb-ticks natp zp acl2::nth-of-nthcdr) (nth nthcdr))))))

(defun ts-kfinal-request-last-layer-clock (cached limit)
 (+ (ts-lpos-request-terminal-clock cached limit) (ts-lpos-end-clock limit)))

(local (defthmd ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring
 (equal (ts-lpos-request-before-scoring-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 14480))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-before-scoring-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-279762-clocks-separate-the-terminal-layer-from-commit
 (equal (ts-lpos-request-commit-clock cached limit)
        (+ (ts-kfinal-request-last-layer-clock cached limit) 279762))
 :hints (("Goal" :in-theory (enable ts-kfinal-request-last-layer-clock ts-lpos-request-commit-clock
       ts-lpos-request-projection-clock ts-lpos-fifth-projection-clock ts-lpos-end-clock
       ts-lfront-layer-clock)))))

(local (defthmd ts-kfinal-removing-the-clock-prefix-leaves-the-suffix
 (equal (nthcdr (len prefix) (append prefix tail)) tail)
 :hints (("Goal" :induct (len prefix) :in-theory (enable nthcdr len binary-append)))))

(local (defthmd ts-kfinal-ticked-suffix-at-an-explicit-offset
 (implies (and (natp n) (natp tail))
   (equal (nthcdr n (ts-fb-ticks (+ n tail) 0 pins))
          (ts-fb-ticks tail n pins)))
 :hints (("Goal" :use (
   (:instance ts-tailframe-join (a n) (b tail) (k 0))
   (:instance ts-kfinal-removing-the-clock-prefix-leaves-the-suffix
        (prefix (ts-fb-ticks n 0 pins)) (tail (ts-fb-ticks tail n pins)))
   (:instance ts-fb-length (k 0)))
   :in-theory (union-theories '(natp acl2::nfix-when-natp
      fix-of-number acl2::unicity-of-0 acl2::inverse-of-+ acl2::commutativity-of-+ (:e nthcdr) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-a-terminal-ticked-body-suffix-has-the-model-contacts
 (let* ((all (ts-fb-ticks (+ k 14480) 0 pins)) (tail (ts-fb-ticks 14480 k pins))
        (out (ts-mp-state-at k pins prior)) (coord (ts-body-current tail out)))
 (implies (and (natp k) (equal s (ts-body-current all prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s all) (ts-run-contacts-p all prior))
    (and (ts-body-canonical-active-p coord) (ts-run-before-head-p coord tail) (ts-run-contacts-p tail out))))
 :hints (("Goal" :use (
      (:instance ts-kfinal-a-qualified-running-prefix-has-qualified-suffixes
           (n k) (pins (ts-fb-ticks (+ k 14480) 0 pins)))
      (:instance ts-kfinal-ticked-suffix-at-an-explicit-offset (n k) (tail 14480))
      (:instance ts-fb-length (n (+ k 14480)) (k 0))
      (:instance ts-lpos-ticks-restrict-to-a-prefix (n k) (m (+ k 14480)) (k 0))
      (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n k) (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e zp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-from-the-terminal-position-completion-through-scoring-start-the-cache-is-unchanged
 (let* ((all (ts-fb-ticks (+ k 14480) 0 pins)) (tail (ts-fb-ticks 14480 k pins))
        (out (ts-mp-state-at k pins prior)) (coord (ts-body-current tail out)))
 (implies (and (natp k) (equal s (ts-body-current all prior)) (ts-body-canonical-active-p s)
      (ts-run-before-head-p s all) (ts-run-contacts-p all prior)
      (<= 90 (nth 2 coord)) (equal (nth 8 coord) (nth 9 coord)) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-mp-state-at (+ k 14480) pins prior))
           (ts-kbus-original v head col inner ell out))))
 :hints (("Goal" :use (
    ts-kfinal-a-terminal-ticked-body-suffix-has-the-model-contacts
    (:instance ts-kfinal-final-normalization-and-head-clearing-retain-the-cache
     (s (ts-body-current (ts-fb-ticks 14480 k pins) (ts-mp-state-at k pins prior)))
     (pins (ts-fb-ticks 14480 k pins)) (prior (ts-mp-state-at k pins prior)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 14480)))
   :in-theory (union-theories '(acl2::commutativity-of-+ (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-tape-position-terminal-entry-points-at-the-first-final-normalizer-clock
 (let* ((tail (ts-fb-ticks 14480 k pins)) (out (ts-mp-state-at k pins prior))
        (coord (ts-body-current tail out)))
 (implies (and (natp k) (unsigned-byte-p 7 limit)
              (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 4 limit limit) (nth k pins) out))
   (and (equal (nth 2 coord) 90) (equal (nth 8 coord) limit) (equal (nth 9 coord) limit))))
 :hints (("Goal" :use ((:instance ts-kfinal-the-first-ticked-pin-is-the-window-start (n 14480)))
    :expand ((ts-fb-ticks 14480 k pins))
    :in-theory (union-theories '(ts-tailroot-state-p ts-pc-coordinate ts-qn-env ts-body-current
      nth car-cons cdr-cons (:e posp) (:e natp) (:e <) (:e zp) (:e equal) (:e binary-+) (:e car) (:e cdr) (:e consp))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-a-position-clock-is-natural-for-every-causal-position
 (implies (unsigned-byte-p 7 limit)
   (natp (ts-lpos-end-clock limit)))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
     ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
     unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
 (let* ((out (ts-mp-state-at (ts-lpos-end-clock limit) pins prior))
        (after (ts-lpos-model-output limit ram tape)))
  (implies (and (unsigned-byte-p 7 limit) (ts-lpos-tape-p limit limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lpos-end-clock limit) pins prior))
    (and (ts-kframe-cache-prefix-agrees-p (1+ limit) 0 out after tape)
         (ts-ref-x-ram-agrees-p out after tape)
         (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 limit limit) (nth (ts-lpos-end-clock limit) pins) out))))
 :hints (("Goal" :use (
    (:instance ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache (pos limit))
    (:instance ts-lpos-five-completed-layers-supply-the-cache-prefix-of-the-next-position
          (pos limit) (prior (ts-mp-state-at (ts-lpos-end-clock limit) pins prior)) (ram (ts-lpos-model-output limit ram tape))))
  :in-theory (union-theories '(ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate member-equal endp car-cons cdr-cons
       unsigned-byte-p integer-range-p natp (:e expt) (:e endp) (:e consp) (:e <) (:e natp) (:e equal))
        (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-a-terminal-position-leaves-the-executable-full-tape-cache
 (implies (and (unsigned-byte-p 7 limit) (equal (1+ limit) (len tape)))
  (equal (ts-lpos-model-output limit (ts-lpos-model-prefix limit 0 nil tape) tape)
         (ts-lpos-model-prefix (len tape) 0 nil tape)))
 :hints (("Goal" :use ((:instance ts-lpos-executable-prefixes-compose (a limit) (b 1) (pos 0) (ram nil)))
   :expand ((:free (p ram) (ts-lpos-model-prefix 1 p ram tape))
            (:free (p ram) (ts-lpos-model-prefix 0 p ram tape)))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp acl2::commutativity-of-+
       acl2::unicity-of-0 fix-of-number (:e <) (:e expt) (:e zp) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-the-accepted-tape-completes-its-last-computed-cache-page
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-kfinal-request-last-layer-clock cached limit))
        (out (ts-mp-state-at end pins start))
        (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (and (natp end) (unsigned-byte-p 7 limit) (equal (1+ limit) (len tape))
        (ts-kframe-cache-prefix-agrees-p (len tape) 0 out ram tape)
        (ts-ref-x-ram-agrees-p out ram tape)
        (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 limit limit) (nth end pins) out))))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-kfinal-279762-clocks-separate-the-terminal-layer-from-commit (limit (ts-lpos-request-limit regs)))
    ts-lpos-an-accepted-step-reaches-the-terminal-position-with-the-executable-cache
    (:instance ts-kfinal-a-position-clock-is-natural-for-every-causal-position (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-a-terminal-position-leaves-the-executable-full-tape-cache (limit (ts-lpos-request-limit regs)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
         (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
         (i (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
         (n (ts-lpos-end-clock (ts-lpos-request-limit regs)))
         (k (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-kfinal-a-terminal-position-supplies-the-complete-cache-and-normalizer
         (limit (ts-lpos-request-limit regs))
         (ram (ts-lpos-model-prefix (ts-lpos-request-limit regs) 0 nil tape))
         (pins (nthcdr (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs)) pins))
         (prior (ts-mp-state-at (ts-lpos-request-terminal-clock cached (ts-lpos-request-limit regs))
                               pins (ts-lpos-launched-state rst rx prior)))))
  :in-theory (union-theories '(ts-kfinal-request-last-layer-clock ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       acl2::nth-of-nthcdr natp acl2::nfix-when-natp acl2::commutativity-of-+ acl2::associativity-of-+
       acl2::fold-consts-in-+ acl2::unicity-of-0 fix-of-number
       (:compound-recognizer acl2::natp-compound-recognizer) (:type-prescription len) (:e natp) (:e equal) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kfinal-an-accepted-step-keeps-each-computed-terminal-cache-word-through-head-entry
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (end (ts-kfinal-request-last-layer-clock cached limit)) (score (ts-lpos-request-before-scoring-clock cached limit)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-mp-state-at score pins start))
           (ts-kbus-original v head col inner ell (ts-mp-state-at end pins start)))))
 :hints (("Goal" :use (
    ts-kfinal-the-accepted-tape-completes-its-last-computed-cache-page
    (:instance ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
       (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-kfinal-tape-position-terminal-entry-points-at-the-first-final-normalizer-clock
       (k (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)))
       (limit (ts-lpos-request-limit regs)) (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-kfinal-from-the-terminal-position-completion-through-scoring-start-the-cache-is-unchanged
       (k (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)))
       (s (ts-run-initial cached (ts-lpos-request-limit regs))) (prior (ts-lpos-launched-state rst rx prior))))
  :in-theory (union-theories '(ts-lpos-request-precursor-p ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       member-equal endp car-cons cdr-cons bitops::unsigned-byte-p-of-loghead (:e nfix) (:e natp) (:e <)
       (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal))
       (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kfinal-accepted-terminal-cache-remains-through-the-vocabulary-entry
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit))
        (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (ts-kframe-cache-prefix-agrees-p (len tape) 0 (ts-mp-state-at score pins start) ram tape)))
 :hints (("Goal" :use (
    ts-kfinal-the-accepted-tape-completes-its-last-computed-cache-page
    (:instance ts-kframe-cache-prefix-agrees-p-necc
       (pos (len tape)) (progressed 0) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
       (prior (ts-mp-state-at (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))
                              pins (ts-lpos-launched-state rst rx prior)))
       (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
          (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                          pins (ts-lpos-launched-state rst rx prior))
          (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
       (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
          (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                          pins (ts-lpos-launched-state rst rx prior))
          (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
       (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
          (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                          pins (ts-lpos-launched-state rst rx prior))
          (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
       (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
          (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                          pins (ts-lpos-launched-state rst rx prior))
          (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))
       (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness (len tape) 0
          (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                          pins (ts-lpos-launched-state rst rx prior))
          (ts-lpos-model-prefix (len tape) 0 nil tape) tape)))))
  :expand ((ts-kframe-cache-prefix-agrees-p (len tape) 0
               (ts-mp-state-at (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))
                               pins (ts-lpos-launched-state rst rx prior))
               (ts-lpos-model-prefix (len tape) 0 nil tape) tape))
  :in-theory (union-theories '(ts-kfinal-an-accepted-step-keeps-each-computed-terminal-cache-word-through-head-entry)
        (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defun ts-kfinal-request-clearing-clock (cached limit)
 (+ (ts-kfinal-request-last-layer-clock cached limit) 10384))

(defthmd ts-kfinal-request-clearing-clock-cuts
 (let* ((limit (ts-lpos-request-limit regs))
        (clear (ts-kfinal-request-clearing-clock cached limit))
        (end (ts-kfinal-request-last-layer-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
               (ts-lpos-request-precursor-p rst rx prior regs cached pins)
               (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins (ts-lpos-launched-state rst rx prior)))
  (and (natp clear) (natp end) (unsigned-byte-p 7 limit) (<= cached limit)
        (equal (+ 4096 clear) (ts-lpos-request-before-scoring-clock cached limit))
        (equal (+ 269378 clear) (ts-lpos-request-commit-clock cached limit)))))
 :hints (("Goal" :use (
     ts-kfinal-the-accepted-tape-completes-its-last-computed-cache-page
     (:instance ts-kfinal-14480-clocks-separate-the-terminal-layer-from-scoring (limit (ts-lpos-request-limit regs)))
     (:instance ts-kfinal-279762-clocks-separate-the-terminal-layer-from-commit (limit (ts-lpos-request-limit regs))))
  :in-theory (union-theories '(ts-kfinal-request-clearing-clock ts-lpos-request-entry-p
     natp acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
     fix-of-number (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kfinal-an-accepted-step-attaches-the-final-normalizer-to-the-scoring-frame
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (clear (ts-kfinal-request-clearing-clock cached limit))
        (frame (ts-mp-state-at clear pins start)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
       (ts-lpos-request-precursor-p rst rx prior regs cached pins)
       (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (and (ts-head-entry-clear-at-position-p (ts-mp-env-at clear pins start) 0)
        (ts-head-logit-frame-realizes-reference-normalization-p
          frame (ts-head-logit-reference-normalization limit ram tape) tape)
        (ts-nc-live-window-p 269378 (nthcdr clear pins) frame))))
 :hints (("Goal" :use (
    ts-kfinal-the-accepted-tape-completes-its-last-computed-cache-page ts-kfinal-request-clearing-clock-cuts
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))) (n 10384)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))) (n 269378)
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (ts-lpos-request-commit-clock cached (ts-lpos-request-limit regs)))
       (i (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)))
       (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-tailframe-the-trained-final-normalizer-supplies-the-physical-vocabulary-frame-and-clear-entry
       (pos (ts-lpos-request-limit regs)) (ram (ts-lpos-model-prefix (len tape) 0 nil tape))
       (pins (nthcdr (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs)) pins))
       (prior (ts-mp-state-at (ts-kfinal-request-last-layer-clock cached (ts-lpos-request-limit regs))
                             pins (ts-lpos-launched-state rst rx prior)))
       (q (nth (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs)) pins)))
    (:instance ts-clearing-the-entry-state-sets-the-logit-clear-condition
       (limit (ts-lpos-request-limit regs))
       (env (ts-mp-env-at (ts-kfinal-request-clearing-clock cached (ts-lpos-request-limit regs))
                         pins (ts-lpos-launched-state rst rx prior)))))
  :in-theory (union-theories '(ts-kfinal-request-clearing-clock ts-mp-env-at
        ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
        acl2::nfix-when-natp acl2::commutativity-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
        fix-of-number acl2::unicity-of-0 (:compound-recognizer acl2::natp-compound-recognizer)
        (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tailframe-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))

(defthmd ts-kfinal-the-accepted-step-keeps-the-sampler-idle-up-through-scoring-entry
 (let* ((limit (ts-lpos-request-limit regs)) (start (ts-lpos-launched-state rst rx prior))
        (score (ts-lpos-request-before-scoring-clock cached limit)))
 (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
        (ts-lpos-request-precursor-p rst rx prior regs cached pins)
        (ts-nc-live-window-p (ts-lpos-request-commit-clock cached limit) pins start))
   (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at score pins start)) 0)))
 :hints (("Goal" :use (
    ts-lpos-the-accepted-request-length-and-clock-cuts
    (:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
      (q (nth (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) pins))
      (pins (ts-fb-ticks (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)) 0 pins)))
    (:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state
        (n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs))) (k 0)
        (prior (ts-lpos-launched-state rst rx prior))))
   :expand ((ts-mp-state-at 0 pins (ts-lpos-launched-state rst rx prior)))
   :in-theory (union-theories '(ts-lpos-launched-state ts-lpos-request-precursor-p ts-lpos-request-entry-p
         ts-lpos-request-limit ts-mp-env-at ts-tailframe-zero acl2::unicity-of-0 fix-of-number
         natp (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e zp) (:e binary-+) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
