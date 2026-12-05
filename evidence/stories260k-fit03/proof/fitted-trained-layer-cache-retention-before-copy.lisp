; Prove that the fitted layer prefix keeps all earlier cache pages through the copy boundary.
(in-package "SV")
(include-book "fitted-trained-first-position-sampled-result" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))


(defun-sk ts-kframe-interval-p (lo hi n pins prior)
 (forall i
  (implies (and (natp i) (< i n))
   (let ((pc (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
    (and (natp pc) (<= lo pc) (<= pc hi)))))
 :rewrite :direct)

(local (defthmd ts-kframe-body-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
  (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal))
  (theory 'minimal-theory))))))

(local (defthmd ts-kframe-range-is-disjoint
 (implies (and (natp pc) (<= lo pc) (<= pc hi) (< hi 256)
              (or (< hi 38) (< 39 lo)))
  (ts-kpage-away-p v pc))
 :hints (("Goal" :in-theory (enable ts-kpage-away-p unsigned-byte-p integer-range-p natp)))))

(local (defthmd ts-kframe-last-clock
 (implies (and (posp n) (ts-nc-live-window-p n pins prior)
               (ts-kframe-interval-p lo hi n pins prior) (< hi 256)
               (or (< hi 38) (< 39 lo)))
  (and (ts-qn-bits-p (nth (1- n) pins))
       (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) (ts-mp-env-at (1- n) pins prior)))
       (ts-kframe-interval-p lo hi (1- n) pins prior)))
 :hints (("Goal" :use (
   (:instance ts-kframe-interval-p-necc (i (1- n)))
   (:instance ts-kframe-interval-p-necc (i (ts-kframe-interval-p-witness lo hi (1- n) pins prior)))
   (:instance ts-kframe-range-is-disjoint (pc (svex-eval (ts-launch-observe :pc) (ts-mp-env-at (1- n) pins prior)))))
  :expand ((ts-nc-live-window-p n pins prior) (ts-kframe-interval-p lo hi (1- n) pins prior))
  :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-kframe-count (n)
 (if (zp n) 0 (1+ (ts-kframe-count (1- n))))))

(local (defthmd ts-kframe-no-write-span
 (implies (and (natp n) (ts-nc-live-window-p n pins prior)
               (ts-kframe-interval-p lo hi n pins prior) (< hi 256)
               (or (< hi 38) (< 39 lo)))
  (ts-kpage-span-p v n pins prior))
 :hints (("Goal" :induct (ts-kframe-count n)
    :in-theory (union-theories '((:induction ts-kframe-count) natp zp ts-nc-live-window-p) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-kframe-last-clock)
    :expand ((ts-kpage-span-p v n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-kpage-span-p v 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))

(defthmd ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
 (implies (and (natp n) (ts-nc-live-window-p n pins prior)
               (ts-kframe-interval-p lo hi n pins prior) (< hi 256)
               (or (< hi 38) (< 39 lo)) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (ts-kframe-no-write-span
                         ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction)
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))


(local (fgl::def-fgl-thm ts-kframe-rotary-coordinate-check
 (let ((i (loghead 14 i)))
 (implies (< i 14592)
  (and (natp (nth 2 (ts-rwalk-coordinate i ell pos limit)))
       (<= 22 (nth 2 (ts-rwalk-coordinate i ell pos limit)))
       (<= (nth 2 (ts-rwalk-coordinate i ell pos limit)) 37))))
 :rule-classes nil))

(local (defthmd ts-kframe-rotary-coordinate-is-before-copy
 (implies (and (natp i) (< i 14592))
  (and (natp (nth 2 (ts-rwalk-coordinate i ell pos limit)))
       (<= 22 (nth 2 (ts-rwalk-coordinate i ell pos limit)))
       (<= (nth 2 (ts-rwalk-coordinate i ell pos limit)) 37)))
 :hints (("Goal" :use (ts-kframe-rotary-coordinate-check)
    :in-theory (union-theories '(natp unsigned-byte-p integer-range-p acl2::loghead-identity
        (:e expt) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-rotary-live-pcs
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior))
  (ts-kframe-interval-p 22 37 14592 pins prior))
 :hints (("Goal" :use (
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n 14592) (i (ts-kframe-interval-p-witness 22 37 14592 pins prior)))
   (:instance ts-rwalk-one-rotary-entry-determines-every-clock-and-both-engine-schedules-through-cache-entry
      (n (ts-kframe-interval-p-witness 22 37 14592 pins prior)))
   (:instance ts-kframe-rotary-coordinate-is-before-copy
      (i (ts-kframe-interval-p-witness 22 37 14592 pins prior)))
   (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness 22 37 14592 pins prior) pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-rkeep-rotation-p ts-resreg-state-p ts-mp-env-at
    (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-rotary-sweep-preserves-every-cache-word
 (implies (and (ts-rkeep-rotation-p layer pos limit pins prior) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 14592 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-rotary-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo 22) (hi 37) (n 14592)))
  :in-theory (union-theories '(ts-rkeep-rotation-p (:e natp) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kframe-normalizer-coordinate-pcs
 (implies (and (natp i) (< i 656) (or (equal pc 2) (equal pc 59)))
   (and (natp (nth 2 (ts-midrms-coordinate pc i ell pos limit)))
        (<= pc (nth 2 (ts-midrms-coordinate pc i ell pos limit)))
        (<= (nth 2 (ts-midrms-coordinate pc i ell pos limit)) (+ 3 pc))))
 :hints (("Goal" :in-theory (e/d (ts-midrms-coordinate ts-nc-coordinate ts-rc-coordinate)
                                   (floor mod loghead logtail))))))

(local (defthmd ts-kframe-normalizer-live-pcs
 (let ((i (ts-kframe-interval-p-witness pc (+ pc 3) 656 pins prior)))
 (implies (and (ts-midrms-domain pc ell pos limit)
               (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
               (ts-nc-live-window-p 656 pins prior))
  (and (implies (and (natp i) (< i 656))
     (let ((at (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
      (and (natp at) (<= pc at) (<= at (+ pc 3)))))
       (ts-kframe-interval-p pc (+ pc 3) 656 pins prior))))
 :hints (("Goal" :use (
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n 656) (i (ts-kframe-interval-p-witness pc (+ pc 3) 656 pins prior)))
   (:instance ts-midrms-one-normalization-entry-controls-all-656-square-sum-and-root-edges
      (n (ts-kframe-interval-p-witness pc (+ pc 3) 656 pins prior)))
   (:instance ts-kframe-normalizer-coordinate-pcs
      (i (ts-kframe-interval-p-witness pc (+ pc 3) 656 pins prior)))
   (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness pc (+ pc 3) 656 pins prior) pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-midrms-domain ts-midrms-aligned-p ts-mp-env-at
     member-equal car-cons cdr-cons acl2::commutativity-of-+ (:e consp) (:e car) (:e cdr)
     (:e natp) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-square-sum-and-root-sweep-preserves-every-cache-word
 (implies (and (ts-midrms-domain pc layer pos limit) (booleanp v)
               (ts-midrms-aligned-p pc 0 layer pos limit (nth 0 pins) prior)
               (ts-nc-live-window-p 656 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 656 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-normalizer-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo pc) (hi (+ pc 3)) (n 656)))
  :in-theory (union-theories '(ts-midrms-domain member-equal car-cons cdr-cons
     (:e consp) (:e car) (:e cdr) (:e binary-+) (:e natp) (:e <))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kframe-query-coordinate-facts
 (implies (and (natp i) (< i 83968))
  (let* ((pc (if (< i 41984) 12 (if (< i 62976) 16 20)))
         (j (- i (ts-qwalk-offset pc)))
         (at (nth 2 (ts-qwalk-coordinate pc j ell pos limit))))
    (and (member-equal pc *ts-qv-dividers*) (natp j) (<= j (ts-qwalk-end pc))
         (equal (+ (ts-qwalk-offset pc) j) i)
         (natp at) (<= 10 at) (<= at 22))))
 :hints (("Goal" :in-theory (e/d (ts-qwalk-coordinate ts-qwalk-offset ts-qwalk-site ts-qwalk-end
       ts-qwalk-clear-end ts-qwalk-mac-end ts-qwalk-rows natp)
     (ts-qwalk-age ts-qwalk-row ts-qwalk-column floor mod logtail loghead))))))

(local (defthmd ts-kframe-query-clock-pc
 (let ((at (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
 (implies (and (natp i) (< i 83968) (ts-qwalk-domain 12 ell pos limit)
               (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 83968 pins prior))
  (and (natp at) (<= 10 at) (<= at 22))))
 :hints (("Goal" :use (
   ts-kframe-query-coordinate-facts
   (:instance ts-qwalk-the-single-pin-history-determines-every-clock-of-all-three-projections
     (pc (if (< i 41984) 12 (if (< i 62976) 16 20)))
     (n (- i (ts-qwalk-offset (if (< i 41984) 12 (if (< i 62976) 16 20))))))
   (:instance ts-kframe-body-pc (env (ts-mp-env-at i pins prior))))
  :in-theory (union-theories '(ts-resreg-state-p ts-mp-env-at) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-query-live-pcs
 (implies (and (ts-qwalk-domain 12 ell pos limit)
               (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 83968 pins prior))
  (ts-kframe-interval-p 10 22 83968 pins prior))
 :hints (("Goal" :use ((:instance ts-kframe-query-clock-pc
       (i (ts-kframe-interval-p-witness 10 22 83968 pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-trained-query-key-and-value-projections-hold-every-cache-word
 (implies (and (ts-qwalk-domain 12 layer pos limit) (booleanp v)
               (ts-resreg-state-p (ts-qwalk-coordinate 12 0 layer pos limit) (nth 0 pins) prior)
               (ts-nc-live-window-p 83968 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 83968 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-query-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo 10) (hi 22) (n 83968)))
  :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-kframe-gain-coordinate-pcs
 (implies (and (natp i) (< i 152) (member-equal base '(6 63)))
   (and (natp (nth 2 (ts-midslot-coordinate base i row ell pos limit)))
        (<= base (nth 2 (ts-midslot-coordinate base i row ell pos limit)))
        (<= (nth 2 (ts-midslot-coordinate base i row ell pos limit)) (+ base 3))))
 :hints (("Goal" :in-theory (enable ts-midslot-coordinate ts-midclock-coordinate
      ts-midslot-phase ts-midslot-age ts-midclock-length natp)))))

(local (defthmd ts-kframe-gain-row-live-pcs
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior)
               (ts-nc-live-window-p 152 pins prior))
   (ts-kframe-interval-p base (+ base 3) 152 pins prior))
 :hints (("Goal" :use (
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
      (n 152) (i (ts-kframe-interval-p-witness base (+ base 3) 152 pins prior)))
   (:instance ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule
      (n (ts-kframe-interval-p-witness base (+ base 3) 152 pins prior)))
   (:instance ts-kframe-gain-coordinate-pcs
      (i (ts-kframe-interval-p-witness base (+ base 3) 152 pins prior)))
   (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness base (+ base 3) 152 pins prior) pins prior))))
  :in-theory (union-theories '(ts-kframe-interval-p ts-midlive-entry-p ts-midslot-entry-p ts-midclock-domain
     ts-midlive-prefix ts-midslot-aligned-p acl2::commutativity-of-+ (:e natp) (:e equal) (:e <))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-one-gain-row-preserves-every-cache-word
 (implies (and (ts-midlive-entry-p base row layer pos limit pins prior) (booleanp v)
               (ts-nc-live-window-p 152 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 152 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-kframe-gain-row-live-pcs (ell layer))
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo base) (hi (+ base 3)) (n 152)))
  :in-theory (union-theories '(ts-midlive-entry-p ts-midslot-entry-p ts-midclock-domain
      member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e binary-+) (:e natp) (:e <))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-clock-count
 (implies (posp n)
  (and (natp (* 152 n)) (<= 152 (* 152 n)) (natp (1- n)) (natp (* 152 (1- n))) (equal (+ 152 (* 152 (1- n))) (* 152 n))))
 :hints (("Goal" :in-theory (enable posp natp)))))

(local (defthmd ts-midall-live-row
 (implies (and (posp n) (ts-nc-live-window-p (* 152 n) pins prior))
  (and (ts-nc-live-window-p 152 pins prior)
       (ts-nc-live-window-p (* 152 (1- n)) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-clock-count
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* 152 n)) (i 152))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 152) (n (* 152 (1- n)))))
   :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-step-state
 (equal (ts-row-replay (ts-midframe-pins (ts-midflat-record pins)) prior) (ts-mp-state-at 152 pins prior))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 152) (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midflat-the-row-record-replays-exactly-its-152-consecutive-original-pin-samples
          (:e zp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-end-coordinate
 (implies (and (member-equal base '(6 63)) (unsigned-byte-p 6 row))
   (iff (ts-midslot-aligned-p base 152 row ell pos limit env) (ts-midall-at base (1+ row) ell pos limit env)))
 :hints (("Goal" :cases ((equal row 63))
    :in-theory (union-theories '(ts-midslot-aligned-p ts-midall-at ts-midslot-coordinate ts-midclock-coordinate
       (:e ts-midslot-phase) (:e ts-midslot-age) (:e ts-midclock-length) ts-matrix-aligned-p ts-matrix-coordinate unsigned-byte-p integer-range-p
       acl2::unicity-of-0 fix commutativity-of-+ member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e acl2-numberp) (:e natp) (:e <) (:e integerp) (:e binary-+) (:e equal) (:e expt)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-legal-entry
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior))
   (ts-midlive-entry-p base row ell pos limit pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-midall-entry-p ts-midlive-entry-p ts-midslot-entry-p ts-midkeep-inputs-p ts-midall-at ts-midclock-domain unsigned-byte-p
       integer-range-p (:e expt) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-new-row
 (implies (and (unsigned-byte-p 6 row) (ts-midall-entry-p base row ell pos limit ram tape pins prior)
       (ts-nc-live-window-p 152 pins prior))
   (and (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)
     (ts-midall-entry-p base (1+ row) ell pos limit ram tape (nthcdr 152 pins) (ts-mp-state-at 152 pins prior))))
 :hints (("Goal" :use (ts-midall-legal-entry
    ts-midlive-the-live-row-establishes-all-the-controls-and-retains-the-next-entry-registers
    (:instance ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts (probe 0))
    (:instance ts-midall-end-coordinate (env (ts-mp-env-at 152 pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0) (k 152)))
   :in-theory (union-theories '(ts-midall-entry-p ts-midclock-domain ts-midkeep-inputs-p (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midall-index
 (implies (and (natp row) (posp n) (<= (+ row n) 64))
   (and (unsigned-byte-p 6 row) (natp (1+ row)) (natp (1- n)) (equal (+ (1+ row) (1- n)) (+ row n)) (<= (+ (1+ row) (1- n)) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))

(local (defun ts-kframe-gain-induct (n row pins prior)
 (if (zp n) (list row pins prior)
  (ts-kframe-gain-induct (1- n) (1+ row) (nthcdr 152 pins) (ts-mp-state-at 152 pins prior)))))

(defthmd ts-kframe-all-trained-gain-rows-preserve-every-cache-word
 (implies (and (natp n) (natp row) (<= (+ row n) 64) (booleanp v)
               (ts-midall-entry-p base row layer pos limit ram tape pins prior)
               (ts-nc-live-window-p (* 152 n) pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at (* 152 n) pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :induct (ts-kframe-gain-induct n row pins prior)
     :in-theory (union-theories '((:induction ts-kframe-gain-induct) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midall-index ts-midall-clock-count ts-midall-live-row
      (:instance ts-midall-new-row (ell layer))
      (:instance ts-midall-legal-entry (ell layer))
      ts-kframe-one-gain-row-preserves-every-cache-word
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 152) (j (* 152 (1- n)))))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(natp zp (:e binary-*) (:e zp) (:e equal)) (theory 'minimal-theory)))))

(local (defthmd ts-kframe-gain-sweep-entry
 (let ((after (ts-mp-state-at 656 pins prior)))
 (implies (and (ts-midrms-domain 2 ell pos limit)
               (ts-midrms-aligned-p 2 0 ell pos limit (nth 0 pins) prior)
               (ts-ref-x-ram-agrees-p prior ram tape)
               (ts-nc-live-window-p 656 pins prior))
  (ts-midall-entry-p 6 0 ell pos limit ram tape (nthcdr 656 pins) after)))
 :hints (("Goal" :use (
   (:instance ts-midrms-the-square-sum-and-root-deliver-the-first-gain-entry-with-its-actual-engines-flags-and-lookup (pc 2))
   (:instance ts-midhist-the-contiguous-656-clock-prefix-delivers-the-original-trained-activation-vector-and-rms-divisor (pc 2))
   (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 2)))
  :in-theory (union-theories '(ts-sumlatch-run-p ts-midall-entry-p ts-midslot-entry-p ts-midall-at ts-ff-frame-aux-p
    (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-10384-clock-attention-normalizer-preserves-every-cache-word
 (implies (and (ts-midrms-domain 2 layer pos limit) (booleanp v)
               (ts-midrms-aligned-p 2 0 layer pos limit (nth 0 pins) prior)
               (ts-ref-x-ram-agrees-p prior ram tape)
               (ts-nc-live-window-p 10384 pins prior))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 10384 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (
    (:instance ts-kframe-gain-sweep-entry (ell layer))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 656) (n 9728))
    (:instance ts-kframe-the-square-sum-and-root-sweep-preserves-every-cache-word (pc 2))
    (:instance ts-kframe-all-trained-gain-rows-preserve-every-cache-word
        (base 6) (row 0) (n 64) (pins (nthcdr 656 pins)) (prior (ts-mp-state-at 656 pins prior)))
    (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 656) (j 9728)))
  :in-theory (union-theories '((:e natp) (:e binary-+) (:e binary-*) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-lfront-rotation-entry
 (implies (ts-lfront-to-rotation-p ell pos limit pins prior ram tape)
  (ts-rkeep-rotation-p ell pos limit (nthcdr 94352 pins) (ts-mp-state-at 94352 pins prior)))
 :hints (("Goal" :use ((:instance ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections
                          (bank :q) (probe 0))
       (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 94352) (n 14592)))
  :in-theory (union-theories '(ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rkeep-rotation-p ts-rwalk-domain
     ts-rwalk-coordinate ts-rwalk-point acl2::nth-of-nthcdr (:e natp) (:e nfix) (:e binary-+) (:e ts-rwalk-site)
     (:e ts-rwalk-row) (:e ts-rwalk-age) (:e ts-qjoin-rows) member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e unsigned-byte-p) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-kframe-the-108944-trained-layer-clocks-before-cache-copy-preserve-every-cache-word
 (implies (and (ts-lfront-to-rotation-p layer pos limit pins prior ram tape) (booleanp v))
  (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 108944 pins prior))
         (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (
   (:instance ts-lfront-the-10384-attention-normalization-clocks-establish-the-trained-query-input-in-every-layer
      (ell layer))
   (:instance ts-lfront-rotation-entry (ell layer))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 94352) (i 10384))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 83968))
   (:instance ts-kframe-the-10384-clock-attention-normalizer-preserves-every-cache-word)
   (:instance ts-kframe-the-trained-query-key-and-value-projections-hold-every-cache-word
     (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior)))
   (:instance ts-kframe-the-rotary-sweep-preserves-every-cache-word
     (pins (nthcdr 94352 pins)) (prior (ts-mp-state-at 94352 pins prior)))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 10384) (j 83968))
   (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (k 94352) (j 14592)))
  :in-theory (union-theories '(ts-lfront-to-rotation-p ts-lfront-entry-p acl2::nth-of-nthcdr
    (:e natp) (:e nfix) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kframe-reference-before-copy-preserves-the-old-cache-word
 (equal (ts-latt-model-cache v head col inner ell (ts-fj-layer-state 15 layer pos ram tape) tape)
        (ts-latt-model-cache v head col inner ell ram tape))
 :hints (("Goal" :use (
   (:instance acl2::s14-cache-writes-occur-only-in-the-one-ingest-block
       (acl2::b (if v :vc :kc)) (acl2::ell layer) (acl2::pos pos))
   (:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
       (acl2::addr (list (if v :vc :kc) ell col (+ (* 8 (floor head 2)) inner)))
       (acl2::plan (take 15 (acl2::tp-layer layer pos)))
       (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(ts-latt-model-cache ts-fj-layer-state acl2::s14-m1-layer-state acl2::s14-cache-bank-p
    member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defun-sk ts-kframe-layer-entry-cache-agrees-p (ell pos prior ram tape)
 (forall (value head col inner)
  (implies (and (booleanp value) (ts-latt-point-p head col inner pos) (< col pos))
   (let ((ref (ts-latt-model-cache value head col inner ell ram tape)))
    (and (signed-byte-p 16 ref)
         (equal (ts-kbus-original value head col inner ell prior) (loghead 16 ref))))))
 :rewrite :direct)

(defthmd ts-kframe-the-executable-earlier-pages-at-layer-entry-suffice-for-the-trained-cache-copy
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape)
               (ts-kframe-layer-entry-cache-agrees-p ell pos prior ram tape))
   (ts-lcache-initial-pages-p ell pos limit pins prior ram tape))
 :hints (("Goal"
  :use (
   (:instance ts-kframe-layer-entry-cache-agrees-p-necc (value (mv-nth 0 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (head (mv-nth 1 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (col (mv-nth 2 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (inner (mv-nth 3 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))))
   (:instance ts-kframe-reference-before-copy-preserves-the-old-cache-word (v (mv-nth 0 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (layer ell) (head (mv-nth 1 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (col (mv-nth 2 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (inner (mv-nth 3 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))))
   (:instance ts-kframe-the-108944-trained-layer-clocks-before-cache-copy-preserve-every-cache-word (v (mv-nth 0 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (layer ell) (head (mv-nth 1 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (col (mv-nth 2 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape))) (inner (mv-nth 3 (ts-lcache-earlier-pages-agree-p-witness ell pos (ts-mp-state-at 108944 pins prior) ram tape)))))
  :expand ((ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
           (ts-lcache-earlier-pages-agree-p ell pos (ts-mp-state-at 108944 pins prior) ram tape))
  :in-theory (union-theories '(ts-lcache-origin-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
