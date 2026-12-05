; Preserve all query/key/value operands through the full score traversal and reduce every mapped MAC to the two entry factors and its current accumulator.
(in-package "SV")
(include-book "fitted-trained-attention-score-initialization" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

; All cursor, engine and memory controls here follow from one attention entry and its pins.
(local (defthmd ts-aframe-entry
 (let ((s (ts-awalk-point 40 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit) (and (ts-awalk-running-p s ell pos limit) (equal (ts-awalk-left s) (ts-awalk-span pos)) (natp (ts-awalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-awalk-point ts-awalk-running-p ts-awalk-active-p ts-awalk-left ts-awalk-remaining ts-awalk-span
   ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(local (defthmd ts-aframe-live
 (let ((s (ts-awalk-at i (ts-awalk-point 40 0 0 0 0 ell pos limit))))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp i) (< i (ts-awalk-span pos)))
   (and (ts-resreg-state-p s (nth i pins) (ts-mp-state-at i pins prior)) (ts-awalk-running-p s ell pos limit)
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))
 :hints (("Goal" :use (ts-aframe-entry (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-awalk-span pos)))
    (:instance ts-awalk-every-live-clock-follows-the-head-position-and-component-loops
      (start (ts-awalk-point 40 0 0 0 0 ell pos limit)) (n i)))
   :in-theory (union-theories '(ts-aslot-entry-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-field-ports
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-awalk-active-p pc age head col inner ell pos limit) (member-equal bank *ts-qa-banks*)
      (ts-resreg-state-p (ts-awalk-point pc age head col inner ell pos limit) pin prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
     (and (ts-qa-clock-p env) (not (ts-qa-write-p bank env)) (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-active-p ts-awalk-point ts-resreg-state-p ts-body-state ts-gain-row ts-qa-clock-p ts-kpage-away-p
     ts-qa-write-p ts-qa-writers acl2::cons-equal car-cons cdr-cons member-equal unsigned-byte-p integer-range-p (:e expt)
     (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-state-ports
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-awalk-running-p s ell pos limit) (member-equal bank *ts-qa-banks*) (ts-resreg-state-p s pin prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
    (and (ts-qa-clock-p env) (not (ts-qa-write-p bank env)) (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :use ((:instance ts-aframe-field-ports (pc (nth 2 s)) (age (nth 3 s)) (head (nth 4 s)) (col (nth 5 s)) (inner (nth 6 s))))
   :in-theory (union-theories '(ts-awalk-running-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-clock
 (let ((env (ts-mp-env-at i pins prior)) (p (nth i pins)) (st (ts-mp-state-at i pins prior)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp i) (< i (ts-awalk-span pos)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (and (equal (ts-fr-word bank probe (ts-row-state-after st p)) (ts-fr-word bank probe st)) (ts-qn-bits-p p)
        (ts-kpage-away-p v (svex-eval (ts-launch-observe :pc) env)))))
 :hints (("Goal" :use (ts-aframe-live (:instance ts-aframe-state-ports (s (ts-awalk-at i (ts-awalk-point 40 0 0 0 0 ell pos limit)))
        (prior (ts-mp-state-at i pins prior)) (pin (nth i pins)))
    (:instance ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result (prior (ts-mp-state-at i pins prior)) (p (nth i pins))))
   :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-prev
 (implies (and (posp n) (integerp span) (<= n span))
  (and (natp (1- n)) (<= (1- n) span) (< (1- n) span))) :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp n) (<= n (ts-awalk-span pos)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (and (equal (ts-fr-word bank probe (ts-mp-state-at n pins prior)) (ts-fr-word bank probe prior))
         (ts-kpage-span-p v n pins prior)))
 :hints (("Goal" :induct (ts-mp-state-at n pins prior) :in-theory (union-theories '((:induction ts-mp-state-at) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-aframe-prev (span (ts-awalk-span pos))) ts-aframe-entry (:instance ts-aframe-clock (i (1- n))))
    :expand ((ts-kpage-span-p v n pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-aslot-entry-p natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior) (ts-kpage-span-p v 0 pins prior))
    :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)))))
(defthmd ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (natp n) (<= n (ts-awalk-span pos)) (booleanp v))
    (equal (ts-kbus-original v head col inner ell (ts-mp-state-at n pins prior)) (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use ((:instance ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
        (bank :q) (probe 0)) ts-kpage-the-attention-cache-word-survives-any-history-without-its-copy-instruction)
   :in-theory (union-theories '((:e member-equal) (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-aframe-tape-prefix
 (implies (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-rbind-tape-entry-p pos limit pins prior tape))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109976) (i 109464)))
   :in-theory (union-theories '(ts-kwalk-tape-entry-p ts-rbind-tape-entry-p (:e natp) (:e <)) (theory 'minimal-theory))))))
(local (defthmd ts-aframe-pin-at-start
 (equal (nth 0 (nthcdr 109464 pins)) (nth 109464 pins))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-aframe-cache-suffix
 (implies (ts-kwalk-tape-entry-p pos limit pins prior tape)
   (ts-kwalk-entry-p 0 pos limit (nthcdr 109464 pins) (ts-mp-state-at 109464 pins prior)))
 :hints (("Goal" :use (ts-aframe-tape-prefix (:instance ts-rbind-the-first-109464-clocks-deliver-the-original-values-and-reach-the-cache-copy (probe 0) (ram nil))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109464) (n 512)))
   :in-theory (union-theories '(ts-kwalk-entry-p ts-kwalk-tape-entry-p ts-rwalk-domain ts-kwalk-coordinate ts-rwalk-point ts-aframe-pin-at-start
     (:e ts-kwalk-site) (:e ts-kwalk-age) (:e ts-kwalk-row) (:e natp) (:e unsigned-byte-p) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-query-lane
 (implies (unsigned-byte-p 6 row) (and (ts-rbind-lane-p :q row) (unsigned-byte-p 9 row)))
 :hints (("Goal" :in-theory (enable ts-rbind-lane-p unsigned-byte-p integer-range-p)))))
(local (defthmd ts-aframe-query-at-entry
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (unsigned-byte-p 6 row))
  (equal (ts-fr-word :q row (ts-mp-state-at 109976 pins prior)) (ts-kwalk-model-word :q row pos ram tape)))
 :hints (("Goal" :use (ts-aframe-query-lane ts-aframe-tape-prefix ts-aframe-cache-suffix
    (:instance ts-rbind-the-first-109464-clocks-deliver-the-original-trained-rotated-queries-and-keys-at-cache-entry (bank :q) (probe row))
    (:instance ts-kwalk-all-source-query-key-and-value-words-hold-through-the-cache-copy (ell 0) (n 512) (bank :q) (probe row)
     (pins (nthcdr 109464 pins)) (prior (ts-mp-state-at 109464 pins prior))))
   :in-theory (union-theories '(ts-kwalk-model-word ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e <)
      (:e binary-+) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aframe-query-width
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner)) (unsigned-byte-p 6 (logapp 3 inner head)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p-of-logapp)))))
(defthmd ts-aframe-the-trained-tape-supplies-every-rotated-query-and-same-history-cache-factor
 (let ((st (ts-mp-state-at (+ 109976 n) pins prior)) (row (logapp 3 inner head)))
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
     (natp n) (<= n (ts-awalk-span pos)) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner) (booleanp v))
    (and (equal (ts-fr-word :q row st) (ts-kwalk-model-word :q row pos ram tape))
         (equal (ts-kbus-original v head col inner 0 st) (ts-kpage-reference v head col inner pos ram tape pins prior)))))
 :hints (("Goal" :use (ts-aslot-the-traversal-entry-follows-from-the-original-trained-tape ts-aframe-query-width
      (:instance ts-aframe-query-lane (row (logapp 3 inner head))) (:instance ts-aframe-query-at-entry (row (logapp 3 inner head)))
      ts-kpage-the-first-attention-entry-contains-the-original-trained-key-or-value-for-each-head
      (:instance ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
       (bank :q) (probe (logapp 3 inner head)) (ell 0) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior)))
      (:instance ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words
       (ell 0) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior))))
   :in-theory (union-theories '(ts-kpage-reference ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e member-equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-aframe-query (head inner prior) (ts-fr-word :q (logapp 3 inner head) prior))
(defun ts-aframe-score (head col prior) (ts-ard-word :score (logapp 7 col head) prior))
(defun ts-aframe-signed-update (acc q key)
 (loghead 40 (+ acc (* (logext 40 q) (logext 16 key)))))
(local (defthm ts-aframe-low-sum
 (implies (and (unsigned-byte-p 40 acc) (integerp prod))
  (equal (loghead 40 (loghead 64 (+ (loghead 64 (logext 40 acc)) (loghead 64 prod)))) (loghead 40 (+ acc prod))))
 :rule-classes nil
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 64) (acl2::x (logext 40 acc)) (acl2::y prod))
    (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x (logext 40 acc)) (acl2::y prod))
    (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x acc) (acl2::y prod)))
   :in-theory (e/d (bitops::loghead-of-loghead-1 bitops::cancel-logext-under-loghead acl2::loghead-identity)
      (bitops::loghead-of-+-of-loghead-same logext loghead)) :do-not-induct t))))
(local (defthmd ts-aframe-map
 (and (equal (ts-adp-original nil nil head col inner st) (ts-aframe-query head inner st))
      (equal (ts-adp-original nil t head col inner st) (ts-aframe-score head col st))
      (equal (ts-awr-destination nil head col inner) (logapp 7 col head)))
 :hints (("Goal" :in-theory (union-theories '(ts-adp-original ts-aframe-query ts-aframe-score ts-ard-original-query-is-the-trained-rotary-row
    ts-awr-destination ts-ard-index (:e ts-krd-pc) (:e ts-aw-site) (:e ts-adp-bank) (:e ts-adp-site) (:e ts-ard-grid-p) (:e ts-ard-component-p)
    (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-aframe-arithmetic
 (implies (unsigned-byte-p 40 (ts-aframe-score head col st))
   (equal (loghead 40 (ts-asum-value nil head col inner ell st))
     (ts-aframe-signed-update (ts-aframe-score head col st) (ts-aframe-query head inner st) (ts-kbus-original nil head col inner ell st))))
 :hints (("Goal" :use ((:instance ts-aframe-low-sum (acc (ts-aframe-score head col st))
     (prod (* (logext 40 (ts-aframe-query head inner st)) (logext 16 (ts-kbus-original nil head col inner ell st))))))
   :in-theory (union-theories '(ts-asum-value ts-asum-accumulator ts-adp-product ts-aframe-map ts-aframe-signed-update
     (:e ts-adp-width)  (:t logext) ) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-aframe-slot-bits
 (let* ((head (loghead 3 h)) (col (loghead 7 j)) (inner (loghead 3 r)) (ell (loghead 3 l))
        (pos (loghead 7 p)) (limit (loghead 7 z)) (k (ts-aslot-start head col inner pos)))
  (implies (ts-aslot-dot-p head col inner ell pos limit) (and (natp k) (<= k (ts-awalk-span pos)) (unsigned-byte-p 9 (logapp 3 inner head)))))
 :rule-classes nil))
(local (defthmd ts-aframe-slot-index
 (let ((k (ts-aslot-start head col inner pos)))
  (implies (ts-aslot-dot-p head col inner ell pos limit)
    (and (natp k) (<= k (ts-awalk-span pos)) (unsigned-byte-p 9 (logapp 3 inner head)))))
 :hints (("Goal" :use ((:instance ts-aframe-slot-bits (h head) (j col) (r inner) (l ell) (p pos) (z limit)))
   :in-theory (union-theories '(ts-aslot-dot-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(defthmd ts-aframe-the-causal-score-update-uses-the-two-unchanged-factors-from-attention-entry
 (let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at k pins prior)) (q (ts-aframe-query head inner prior))
        (key (ts-kbus-original nil head col inner ell prior)) (acc (ts-aframe-score head col st)))
 (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit) (unsigned-byte-p 10 probe)
               (unsigned-byte-p 40 q) (unsigned-byte-p 16 key) (unsigned-byte-p 40 acc))
    (equal (ts-ard-word :score probe (ts-mp-state-at (+ k 8) pins prior))
       (if (equal (logapp 7 col head) probe) (ts-aframe-signed-update acc q key) (ts-ard-word :score probe st)))))
 :hints (("Goal" :use (ts-aframe-slot-index
     (:instance ts-aframe-arithmetic (st (ts-mp-state-at (ts-aslot-start head col inner pos) pins prior)))
     (:instance ts-aframe-every-score-loop-prefix-preserves-the-original-projections-and-excludes-every-cache-write
        (v nil) (bank :q) (probe (logapp 3 inner head)) (n (ts-aslot-start head col inner pos)))
     (:instance ts-aframe-every-score-loop-prefix-retains-the-original-key-and-value-cache-words (v nil) (n (ts-aslot-start head col inner pos)))
     ts-aslot-every-score-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows)
   :in-theory (union-theories '(ts-aslot-binary-words-p ts-aframe-map ts-aframe-query (:e member-equal) (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
