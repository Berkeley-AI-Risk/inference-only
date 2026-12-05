; Compose the exact fitted clock history of every trained transformer layer.
(in-package "SV")
(include-book "fitted-trained-layer-cache-to-score" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lfront-attention-plan-has-these-three-consecutive-parts
 (let ((plan (acl2::tp-attend ell pos)))
  (equal (append (take 2 plan) (take 3 (nthcdr 2 plan)) (nthcdr 5 plan)) plan))
 :hints (("Goal" :in-theory (enable acl2::tp-attend acl2::tp-block)))))

(local (defthmd ts-lfront-layer-ends-attention-at-block-24
 (equal (take 24 (acl2::tp-layer ell pos))
        (append (take 15 (acl2::tp-layer ell pos)) (acl2::tp-attend ell pos)))
 :hints (("Goal" :in-theory (enable acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block)))))

(local (defthmd ts-lfront-executable-attention-finishes-at-the-layer-projection-boundary
 (equal (ts-latt-reference-attention-output ell pos (ts-lcache-reference-score-entry ell pos ram tape) tape)
        (ts-fj-layer-state 24 ell pos ram tape))
 :hints (("Goal" :use (ts-lfront-attention-plan-has-these-three-consecutive-parts ts-lfront-layer-ends-attention-at-block-24
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 15 (acl2::tp-layer ell pos))) (acl2::q (acl2::tp-attend ell pos))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 2 (acl2::tp-attend ell pos)))
          (acl2::q (append (take 3 (nthcdr 2 (acl2::tp-attend ell pos))) (nthcdr 5 (acl2::tp-attend ell pos))))
          (acl2::ram (ts-fj-layer-state 15 ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 3 (nthcdr 2 (acl2::tp-attend ell pos)))) (acl2::q (nthcdr 5 (acl2::tp-attend ell pos)))
          (acl2::ram (ts-lcache-reference-score-entry ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-latt-reference-attention-output ts-lcache-reference-score-entry ts-lscale-reference-after
         ts-fj-layer-state acl2::s14-m1-layer-state) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-lfront-output-clock (pos) (+ 109456 (ts-latt-clock-span pos)))
(defun ts-lfront-layer-clock (pos) (+ (ts-lfront-output-clock pos) 410384))

(defun ts-lfront-complete-layer-entry-p (ell pos limit pins prior ram tape)
 (and (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
      (ts-nc-live-window-p (ts-lfront-layer-clock pos) pins prior)))

(local (defthmd ts-lfront-clock-lengths
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (ts-midrms-domain 59 ell pos limit)
       (natp (ts-awalk-span pos)) (natp (ts-scale-span pos)) (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))
       (natp (ts-lprob-layer-span pos)) (natp (ts-latt-clock-span pos)) (natp (ts-lfront-output-clock pos)) (natp (ts-lfront-layer-clock pos))
       (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-lprob-layer-span pos))
       (<= (ts-lprob-layer-span pos) (ts-latt-clock-span pos))
       (<= (ts-awalk-span pos) (ts-latt-clock-span pos)) (<= (+ (ts-awalk-span pos) (ts-scale-span pos)) (ts-latt-clock-span pos))
       (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :use (ts-lcache-geometry)
  :in-theory (e/d (ts-lfront-output-clock ts-lfront-layer-clock ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span
       ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span ts-rwalk-domain ts-midrms-domain natp unsigned-byte-p integer-range-p)
       (ts-lcache-origin-p))))))

(local (defthmd ts-lfront-reaching-score-entry-supplies-all-attention-conditions
 (let* ((k 109456) (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (and (ts-latt-from-score-p ell pos limit tail st entry tape) (ts-latt-reference-sums-zero-p entry tape)
        (ts-ref-x-ram-agrees-p st entry tape))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
    ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
    ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
    ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words ts-lcache-the-fitted-score-entry-retains-the-executable-residual
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock pos)) (i (ts-lfront-output-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109456) (n (ts-latt-clock-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-awalk-span pos)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (+ (ts-awalk-span pos) (ts-scale-span pos))))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-latt-clock-span pos)) (i (ts-lprob-layer-span pos)))
    (:instance ts-lprob-suffix-first-pin (n 109456)))
  :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-output-clock
       ts-latt-from-score-p ts-lprob-layer-origin-p ts-lscale-origin-p ts-aslot-entry-p ts-awalk-point
       (:e natp) (:e nfix) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary
 (let* ((end (ts-lfront-output-clock pos)) (out (ts-mp-state-at end pins prior))
        (model (ts-fj-layer-state 24 ell pos ram tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
    (and (ts-ref-x-ram-agrees-p out model tape) (ts-src-input-vector-agrees-p 55 out model tape)
         (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth end pins) out))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lfront-reaching-score-entry-supplies-all-attention-conditions
       ts-lfront-executable-attention-finishes-at-the-layer-projection-boundary
       (:instance ts-latt-the-complete-fitted-attention-span-delivers-the-reference-residual-and-the-whole-projection-vector
        (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior)) (ram (ts-lcache-reference-score-entry ell pos ram tape))))
   :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-output-clock
       acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e nfix) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer
 (let ((out (ts-mp-state-at (ts-lfront-layer-clock pos) pins prior))
       (model (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape)
   (and (ts-ref-x-ram-agrees-p out model tape) (ts-pv-output-agrees-p out model tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth (ts-lfront-layer-clock pos) pins) out))))
 :hints (("Goal" :use (ts-lfront-clock-lengths ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lfront-output-clock pos)) (n 410384))
   (:instance ts-layerend-the-410384-clock-tail-of-each-trained-layer-reaches-the-next-layer-position-or-final-normalization
    (pins (nthcdr (ts-lfront-output-clock pos) pins)) (prior (ts-mp-state-at (ts-lfront-output-clock pos) pins prior)))
   (:instance ts-lprob-suffix-first-pin (n (ts-lfront-output-clock pos))))
   :in-theory (union-theories '(ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p ts-lfront-layer-clock
       acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e nfix) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
