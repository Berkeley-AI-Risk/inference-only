; Run each trained layer tail on 410,384 consecutive clocks from its attention output.
(in-package "SV")
(include-book "fitted-trained-request-through-draw-protocol-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-layerend-coordinate (i ell pos limit)
 (if (< i 97280) (ts-outwalk-coordinate 86 i ell pos limit) (ts-resrow-coordinate 88 (- i 97280) ell pos limit)))
(local (defthmd ts-layerend-domains
 (implies (ts-midrms-domain 59 ell pos limit) (and (ts-ds-domain 86 0 ell pos limit) (ts-resrow-domain 88 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-ds-domain ts-resrow-domain ts-pc-site-p (:e member-equal) (:e unsigned-byte-p) (:e <) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-layerend-boundaries
 (and (equal (ts-outwalk-coordinate 86 97280 ell pos limit) (ts-resrow-coordinate 88 0 ell pos limit))
      (equal (ts-layerend-coordinate 98304 ell pos limit) (ts-pc-coordinate 89 8 63 ell pos limit))
      (equal (ts-layerend-coordinate 0 ell pos limit) (ts-mc-coordinate 84 0 0 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-outwalk-coordinate ts-resrow-coordinate ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       ts-layerend-coordinate ts-mc-coordinate (:e ts-outwalk-site) (:e ts-outwalk-age) (:e ts-outwalk-row) (:e ts-outwalk-column)
       (:e ts-resrow-pc) (:e member-equal) (:e loghead) (:e logtail) (:e binary-+) (:e unary--) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layerend-arithmetic
 (implies (and (natp i) (< i 98304))
  (and (implies (and (< i 97280) (not (< (1+ i) 97280))) (equal (1+ i) 97280))
       (implies (<= 97280 i) (and (unsigned-byte-p 10 (- i 97280))
               (not (< (1+ i) 97280)) (equal (- (1+ i) 97280) (1+ (- i 97280)))))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-layerend-ordinary-clock
 (implies (ts-resreg-ordinary-p s) (ts-outwalk-clock-p s))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-ordinary-p ts-outwalk-clock-p) (theory 'minimal-theory))))))
(defthmd ts-layerend-every-projection-and-residual-clock-follows-the-trained-layer-for-any-position
 (let ((s (ts-layerend-coordinate i ell pos limit)))
  (implies (and (natp i) (< i 98304) (ts-midrms-domain 59 ell pos limit))
   (and (ts-outwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-layerend-coordinate (1+ i) ell pos limit)))))
 :hints (("Goal" :cases ((< i 97280) (< (1+ i) 97280)) :use (ts-layerend-domains ts-layerend-arithmetic ts-layerend-boundaries
    (:instance ts-outwalk-every-output-projection-clock-has-the-next-reference-instruction-coordinate (pc 86) )
    (:instance ts-resrow-the-ordinary-clock-at-every-residual-age-has-the-next-trained-controller-coordinate (pc 88) (i (- i 97280)) ))
   :in-theory (union-theories '(ts-layerend-coordinate ts-layerend-ordinary-clock (:e ts-outwalk-end) (:e binary-+) (:e unary--) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-layerend-count (n) (if (zp n) 0 (1+ (ts-layerend-count (1- n))))))
(local (defthmd ts-layerend-previous
 (implies (and (posp n) (<= n 98304)) (and (natp (1- n)) (<= (1- n) 98304) (natp (1- n))
    (< (1- n) 98304) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-layerend-one-entry-determines-both-engines-through-the-complete-projection-and-residual
 (implies (and (natp n) (<= n 98304) (ts-midrms-domain 59 ell pos limit)
     (ts-tailroot-state-p (ts-layerend-coordinate 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-layerend-coordinate n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-layerend-count n) :in-theory (union-theories '((:induction ts-layerend-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-layerend-previous
       (:instance ts-layerend-every-projection-and-residual-clock-follows-the-trained-layer-for-any-position (i (1- n)))
       (:instance ts-tailout-a-projection-or-residual-clock-preserves-the-engines-and-faults-needed-for-final-normalization
         (s (ts-layerend-coordinate (1- n) ell pos limit)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-layerend-the-trained-gate-entry-delivers-the-engines-at-the-next-layer-or-position
 (let ((after (ts-mp-state-at 98304 pins prior)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 98304 pins prior)
      (ts-mc-aligned-p 84 0 0 0 ell pos limit (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior))
    (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 98304 pins) after)))
 :hints (("Goal" :use (ts-layerend-boundaries (:instance ts-layerend-one-entry-determines-both-engines-through-the-complete-projection-and-residual (n 98304))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth 0 pins))))
   :in-theory (union-theories '(ts-tailroot-state-p ts-mc-aligned-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-layerend-first-pin
 (equal (ts-ms-pin (ts-midhist-scan-rows 64 0 pins) q) (nth 0 pins))
 :hints (("Goal" :expand ((ts-midhist-scan-rows 64 0 pins) (ts-fb-ticks 8 0 pins))
    :in-theory (union-theories '(ts-ms-pin nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-layerend-one-reference-block
 (equal (acl2::tp-run-plan (list b) ram rom tape) (acl2::tp-run-block (acl2::tp-count b) b ram rom tape))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-run-plan car-cons cdr-cons (:e car) (:e cdr) (:e atom) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layerend-program
 (let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos)) (before (ts-fj-layer-state 39 ell pos ram tape)))
   (equal (acl2::tp-run-block (acl2::tp-count b) b (ts-pr-program-output 86 ell pos before tape) rom tape)
          (acl2::tp-run-plan (acl2::tp-layer ell pos) ram rom tape)))
 :hints (("Goal" :use ((:instance ts-pe-output-projections-run-the-corresponding-three-blocks-of-the-original-layer (pc 86))
       (:instance acl2::s14-layer-has-two-identical-residual-blocks (acl2::ell ell) (acl2::pos pos))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 42 (acl2::tp-layer ell pos))) (acl2::q (list (acl2::s14-residual-block ell pos)))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-fj-layer-state acl2::s14-m1-layer-state ts-layerend-one-reference-block (:e ts-pe-start-block) (:e ts-pe-end-block)
      (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layerend-site
 (implies (ts-midrms-domain 59 ell pos limit) (ts-mc-site-p 84 0 0 ell pos limit))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-mc-site-p (:e unsigned-byte-p) (:e member-equal) (:e ts-mc-columns)
       (:e <) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-layerend-the-98304-clocks-after-activation-produce-the-complete-trained-layer-for-every-layer-and-position
 (let ((after (ts-mp-state-at 98304 pins prior)) (out (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 98304 pins prior)
       (ts-tailgate-output-p ell pos limit (nth 0 pins) prior ram tape))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 98304 pins) after))))
 :hints (("Goal" :use (ts-layerend-site ts-layerend-program ts-layerend-domains
     ts-layerend-the-trained-gate-entry-delivers-the-engines-at-the-next-layer-or-position
     (:instance ts-outdat-the-matching-fitted-source-vector-implies-the-whole-reference-input-span (pc 86) (ram (ts-fj-layer-state 39 ell pos ram tape)))
     (:instance ts-outtail-the-final-projection-and-residual-records-all-come-from-the-98304-original-pin-samples (ram (ts-fj-layer-state 39 ell pos ram tape)))
     (:instance ts-px-a-complete-trained-output-projection-and-residual-match-the-executable-layer
       (ram (ts-fj-layer-state 39 ell pos ram tape)) (pc 86) (q (nth 98304 pins)) (clears (ts-midhist-scan-rows 64 0 pins))
       (rows (ts-outdat-rows 64 512 86 pins)) (scales (ts-outdat-scale-rows 64 88576 pins)) (records (ts-resrow-records 64 97280 pins))))
   :in-theory (union-theories '(ts-tailgate-output-p ts-layerend-first-pin (:e ts-wv-clear-pc) (:e member-equal) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "std/lists/nth" :dir :system))
(defthmd ts-layerend-the-410384-clock-tail-of-each-trained-layer-reaches-the-next-layer-position-or-final-normalization
 (let* ((before (ts-fj-layer-state 24 ell pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape))
        (after (ts-mp-state-at 410384 pins prior)))
  (implies (and (ts-midrms-domain 59 ell pos limit) (ts-nc-live-window-p 410384 pins prior)
    (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 55 prior before tape)
    (ts-resreg-state-p (ts-outwalk-coordinate 55 0 ell pos limit) (nth 0 pins) prior))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) (nth 410384 pins) after))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 410384) (i 312080))
   (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 312080) (n 98304))
   (:instance ts-tailgate-the-312080-clocks-from-any-trained-attention-output-deliver-the-trained-feedforward-gates (q (nth 312080 pins)))
   (:instance ts-layerend-the-98304-clocks-after-activation-produce-the-complete-trained-layer-for-every-layer-and-position
      (pins (nthcdr 312080 pins)) (prior (ts-mp-state-at 312080 pins prior))))
   :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
      (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
