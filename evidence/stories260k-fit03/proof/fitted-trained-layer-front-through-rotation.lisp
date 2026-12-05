; Follow the first normalization, three projections and rotary sweep of
; any trained layer to the exact fitted cache-copy entry.
(in-package "SV")
(include-book "fitted-trained-first-token-full-layer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-qjoin-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 7 plan) (append (take 4 plan) (ts-qjoin-plan 12 ell pos)))
       (equal (take 10 plan) (append (take 7 plan) (ts-qjoin-plan 16 ell pos)))
       (equal (take 13 plan) (append (take 10 plan) (ts-qjoin-plan 20 ell pos)))))
 :hints (("Goal" :in-theory (enable ts-qjoin-plan ts-qwalk-rows ts-matrix-div-bank ts-fr-weight-bank ts-wr-role ts-qv-divisor)))))
(local (defthmd ts-qjoin-first-states
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-fj-layer-state 7 ell pos ram tape) (ts-qmat-model-output 12 ell pos (ts-fj-layer-state 4 ell pos ram tape) tape))
      (equal (ts-fj-layer-state 10 ell pos ram tape) (ts-qmat-model-output 16 ell pos (ts-fj-layer-state 7 ell pos ram tape) tape))
      (equal (ts-fj-layer-state 13 ell pos ram tape) (ts-qmat-model-output 20 ell pos (ts-fj-layer-state 10 ell pos ram tape) tape)))
 :hints (("Goal" :in-theory (e/d (ts-qmat-model-output ts-qjoin-plan ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-qjoin-plan-cuts
       acl2::s14-splitting-a-reference-plan-preserves-execution)
      (acl2::tp-project acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom))) :do-not-induct t))))

(local (defthmd ts-lfront-ready-at-next-layer
 (implies (and (ts-midrms-domain 2 ell pos limit) (< ell 4)
               (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 ell pos limit) pin prior)
               (ts-dual-lut-ready-p prior))
  (ts-midrms-aligned-p 2 0 (1+ ell) pos limit pin prior))
 :hints (("Goal" :use ((:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p pin)))
  :in-theory (union-theories '(ts-tailroot-state-p ts-midrms-aligned-p ts-pc-coordinate ts-midrms-coordinate ts-nc-coordinate
       (:e member-equal) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lfront-join-entry
 (implies (and (ts-midrms-domain 2 ell pos limit)
       (ts-matrix-aligned-p 10 0 0 0 ell pos limit (ts-qn-env p st)) (ts-ff-frame-aux-p st) (ts-dual-lut-ready-p st))
   (and (ts-qwalk-domain 12 ell pos limit) (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) p st)))
 :hints (("Goal" :in-theory (union-theories '(ts-midrms-domain ts-qwalk-domain ts-matrix-div-domain ts-resreg-state-p ts-qwalk-coordinate
      ts-matrix-aligned-p ts-matrix-coordinate (:e ts-qwalk-site) (:e ts-qwalk-row) (:e ts-qwalk-age) (:e ts-qwalk-column)
      (:e ts-fr-width) (:e ts-matrix-div-bank) (:e unsigned-byte-p) (:e member-equal) (:e <) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-lfront-the-10384-attention-normalization-clocks-establish-the-trained-query-input-in-every-layer
 (let* ((after (ts-mp-state-at 10384 pins prior)) (model (ts-fj-layer-state 4 ell pos ram tape)))
  (implies (and (ts-midrms-domain 2 ell pos limit)
       (ts-midrms-aligned-p 2 0 ell pos limit (nth 0 pins) prior) (ts-nc-live-window-p 10384 pins prior)
       (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-qwalk-domain 12 ell pos limit)
       (ts-resreg-state-p (ts-qwalk-coordinate 12 0 ell pos limit) (nth 10384 pins) after))))
 :hints (("Goal" :use (ts-qjoin-first-states
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
       (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 2))
       (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual (pc 2))
       (:instance ts-lfront-join-entry (p (nth 10384 pins)) (st (ts-mp-state-at 10384 pins prior))))
   :in-theory (union-theories '(ts-sumlatch-run-p ts-mp-env-at (:e unsigned-byte-p) (:e natp) (:e <) (:e equal) (:e binary-+))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-lfront-entry-p (ell pos limit pins prior ram tape)
 (and (ts-midrms-domain 2 ell pos limit) (ts-midrms-aligned-p 2 0 ell pos limit (nth 0 pins) prior)
      (ts-nc-live-window-p 94352 pins prior) (ts-ref-x-ram-agrees-p prior ram tape)))

(defthmd ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections
 (let ((out (ts-mp-state-at 94352 pins prior)) (model (ts-fj-layer-state 13 ell pos ram tape)))
  (implies (and (ts-lfront-entry-p ell pos limit pins prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (< probe (ts-qjoin-rows bank)))
    (and (equal (ts-fr-word bank probe out) (loghead 40 (ts-rmodel-read bank probe model tape)))
         (ts-head-logit-frame-realizes-reference-normalization-p out model tape)
         (ts-ref-x-ram-agrees-p out model tape)
         (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 94352 pins) out))))
 :hints (("Goal" :use (ts-lfront-the-10384-attention-normalization-clocks-establish-the-trained-query-input-in-every-layer
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 94352) (i 10384))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 10384) (n 83968))
     (:instance ts-qjoin-the-three-complete-projections-on-one-clock-history-agree-with-the-original-layer-at-rotary-entry
          (pins (nthcdr 10384 pins)) (prior (ts-mp-state-at 10384 pins prior))))
   :in-theory (union-theories '(ts-lfront-entry-p ts-qjoin-entry-p ts-rmodel-read ts-mp-env-at acl2::nth-of-nthcdr
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e nfix) (:e binary-+) (:e <) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-rbind-layout-check
 (let ((p (loghead 9 probe)) (bank (if q :q :k))) (implies (ts-rbind-lane-p bank p) (ts-rbind-layout bank p))) :rule-classes nil))
(local (defthmd ts-rbind-geometry
 (implies (ts-rbind-lane-p bank probe) (ts-rbind-layout bank probe))
 :hints (("Goal" :use ((:instance ts-rbind-layout-check (q (equal bank :q))))
   :in-theory (union-theories '(ts-rbind-lane-p member-equal car-cons cdr-cons acl2::loghead-identity (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-original-probe-bounds
 (let* ((r (ts-rspan-row (ts-rbind-pair bank probe))) (a (* 2 r)) (b (+ 1 a)))
 (implies (ts-rbind-lane-p bank probe)
   (and (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 a) (unsigned-byte-p 9 b) (< a (ts-qjoin-rows bank)) (< b (ts-qjoin-rows bank)))))
 :hints (("Goal" :use (ts-rbind-geometry)
   :in-theory (union-theories '(ts-rbind-lane-p ts-rbind-layout member-equal car-cons cdr-cons natp unsigned-byte-p integer-range-p
    (:e expt) (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-lfront-to-rotation-p (ell pos limit pins prior ram tape)
 (and (ts-lfront-entry-p ell pos limit pins prior ram tape)
      (ts-nc-live-window-p 108944 pins prior)))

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

(local (defthmd ts-lfront-rotary-words
 (implies (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape) (ts-rbind-lane-p bank probe))
  (ts-rbind-inputs-p bank probe ell pos ram tape (ts-mp-state-at 94352 pins prior)))
 :hints (("Goal" :use (ts-rbind-original-probe-bounds
      (:instance ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections
           (probe (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))))
      (:instance ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections
           (probe (+ 1 (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))))))
   :in-theory (union-theories '(ts-lfront-to-rotation-p ts-rbind-start-word ts-rbind-inputs-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lfront-the-108944-layer-clocks-deliver-the-trained-rotated-query-and-key-vectors
 (implies (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape) (ts-rbind-lane-p bank probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at 108944 pins prior))
       (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape))))
 :hints (("Goal" :use (ts-lfront-rotation-entry ts-lfront-rotary-words
    (:instance ts-rbind-the-14592-clock-rotation-delivers-the-original-layer-program-at-cache-entry
         (pins (nthcdr 94352 pins)) (prior (ts-mp-state-at 94352 pins prior))))
    :in-theory (union-theories '(ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain acl2::unsigned-byte-p-forward natp
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lfront-rotation-residual
 (let ((out (ts-mp-state-at 108944 pins prior)) (model (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (ts-lfront-to-rotation-p ell pos limit pins prior ram tape)
   (ts-ref-x-ram-agrees-p out model tape)))
 :hints (("Goal" :use (ts-lfront-rotation-entry
       (:instance ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections (bank :q) (probe 0))
       (:instance ts-rspan-all-value-and-activation-cells-survive-the-complete-rotation
          (pins (nthcdr 94352 pins)) (prior (ts-mp-state-at 94352 pins prior))
          (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 108944 pins prior) (ts-fj-layer-state 15 ell pos ram tape) tape)))
       (:instance ts-ref-x-ram-agrees-p-necc (prior (ts-mp-state-at 94352 pins prior)) (ram (ts-fj-layer-state 13 ell pos ram tape))
          (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 108944 pins prior) (ts-fj-layer-state 15 ell pos ram tape) tape)))
       (:instance ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays
          (bank :x) (i (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 108944 pins prior) (ts-fj-layer-state 15 ell pos ram tape) tape))))
   :in-theory (union-theories '(ts-lfront-to-rotation-p ts-ref-x-ram-agrees-p ts-rmodel-read ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (:e ts-qjoin-rows) member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lfront-the-108944-layer-clocks-deliver-the-trained-value-vector-and-residual-at-cache-entry
 (let ((out (ts-mp-state-at 108944 pins prior)) (model (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape) (unsigned-byte-p 5 probe))
   (and (equal (ts-fr-word :v probe out) (loghead 40 (ts-rmodel-read :v probe model tape)))
        (ts-ref-x-ram-agrees-p out model tape)
        (ts-resreg-state-p (list 1 0 38 0 0 0 0 ell pos limit) (nth 108944 pins) out))))
 :hints (("Goal" :use (ts-lfront-rotation-entry ts-lfront-rotation-residual
       (:instance ts-lfront-the-94352-clocks-from-layer-entry-match-the-original-query-key-and-value-projections (bank :v))
       (:instance ts-rspan-all-value-and-activation-cells-survive-the-complete-rotation
          (pins (nthcdr 94352 pins)) (prior (ts-mp-state-at 94352 pins prior)))
       (:instance ts-rwalk-all-14592-clocks-reach-the-key-value-cache-copy
          (pins (nthcdr 94352 pins)) (prior (ts-mp-state-at 94352 pins prior)))
       (:instance ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays (bank :v) (i probe)))
   :in-theory (union-theories '(ts-lfront-to-rotation-p ts-rkeep-rotation-p ts-rwalk-coordinate ts-rwalk-point
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
     unsigned-byte-p integer-range-p (:e expt) (:e ts-qjoin-rows) member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e ts-rwalk-site) (:e ts-rwalk-age) (:e ts-rwalk-row)
     (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
