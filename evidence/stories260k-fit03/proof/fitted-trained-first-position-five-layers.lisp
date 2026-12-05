; Compose all five fitted layers for the first token, which has no earlier cache page.
(in-package "SV")
(include-book "fitted-trained-layer-lookup-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-lprob-suffix-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-ing-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ing-cursor-meets-the-input-type
 (implies (and (ts-midexp-cursor (ts-body-state env)) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-ing-cursor-fields ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-midexp-cursor ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lpos0-no-earlier-cache-page-exists
 (ts-lcache-earlier-pages-agree-p ell 0 prior ram tape)
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-earlier-pages-agree-p ts-latt-point-p
       unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-lpos0-entry-p (ell limit pins prior ram tape)
 (and (ts-midrms-domain 2 ell 0 limit)
      (ts-midrms-aligned-p 2 0 ell 0 limit (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior ram tape)))

(defthmd ts-lpos0-a-live-first-token-layer-needs-only-the-matching-activation-and-normalizer-entry
 (implies (and (ts-lpos0-entry-p ell limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lfront-layer-clock 0) pins prior))
   (ts-lfront-complete-layer-entry-p ell 0 limit pins prior ram tape))
 :hints (("Goal" :use (
    (:instance ts-lpos0-no-earlier-cache-page-exists (prior (ts-mp-state-at 108944 pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock 0)) (i 94352))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock 0)) (i 108944))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock 0)) (i 109456)))
   :in-theory (union-theories '(ts-lpos0-entry-p ts-lfront-complete-layer-entry-p ts-lcache-initial-pages-p
        ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p (:e ts-lfront-layer-clock) (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos0-a-reached-first-token-layer-supplies-the-next-executable-activation
 (let* ((clock (ts-lfront-layer-clock 0)) (out (ts-mp-state-at clock pins prior))
        (ref (acl2::tp-run-plan (acl2::tp-layer ell 0) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-lpos0-entry-p ell limit pins prior ram tape)
                (ts-nc-live-window-p clock pins prior) (< ell 4))
    (ts-lpos0-entry-p (1+ ell) limit (nthcdr clock pins) out ref tape)))
 :hints (("Goal" :use (ts-lpos0-a-live-first-token-layer-needs-only-the-matching-activation-and-normalizer-entry
   (:instance ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer (pos 0))
   (:instance ts-lready-a-completed-layer-delivers-the-next-normalizer-entry (pos 0))
   (:instance ts-lprob-suffix-first-pin (n (ts-lfront-layer-clock 0))))
   :in-theory (union-theories '(ts-lpos0-entry-p ts-midrms-domain unsigned-byte-p integer-range-p
       (:e ts-lfront-layer-clock) (:e binary-+) (:e expt) (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-lpos0-run-layers (n ell pins prior ram tape)
 (declare (xargs :measure (nfix n)))
 (if (zp n) (list ell pins prior ram tape)
  (let ((k (ts-lfront-layer-clock 0)))
   (ts-lpos0-run-layers (1- n) (1+ ell) (nthcdr k pins) (ts-mp-state-at k pins prior)
        (acl2::tp-run-plan (acl2::tp-layer ell 0) ram (acl2::stories260k-fixed-rom) tape) tape)))))

(local (defthmd ts-lpos0-layer-time
 (implies (and (natp ell) (natp n) (posp n) (< (+ ell n) 5))
  (let ((k (ts-lfront-layer-clock 0)))
   (and (< ell 4) (natp (* k (1- n))) (natp (1- n))
        (equal (+ k (* k (1- n))) (* k n)) (equal (+ (* k (1- n)) k) (* k n))
        (equal (+ (1+ ell) (1- n)) (+ ell n))
        (natp (* k n)) (<= k (* k n)) (< (+ (1+ ell) (1- n)) 5))))
 :hints (("Goal" :in-theory (enable natp posp)))))

(defthmd ts-lpos0-every-first-token-layer-prefix-agrees-with-the-executable-activation
 (let* ((k (* (ts-lfront-layer-clock 0) n))
        (logical (acl2::s14-run-layer-prefix n ell 0 ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (natp n) (natp ell) (< (+ ell n) 5)
                (ts-lpos0-entry-p ell limit pins prior ram tape) (ts-nc-live-window-p k pins prior))
   (ts-lpos0-entry-p (+ ell n) limit (nthcdr k pins) (ts-mp-state-at k pins prior) logical tape)))
 :hints (("Goal" :induct (ts-lpos0-run-layers n ell pins prior ram tape)
    :in-theory (union-theories '((:induction ts-lpos0-run-layers) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lpos0-layer-time ts-lpos0-a-reached-first-token-layer-supplies-the-next-executable-activation
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* (ts-lfront-layer-clock 0) n)) (i (ts-lfront-layer-clock 0)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lfront-layer-clock 0)) (n (* (ts-lfront-layer-clock 0) (1- n)))))
    :expand ((acl2::s14-run-layer-prefix n ell 0 ram (acl2::stories260k-fixed-rom) tape))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nthcdr-of-nthcdr
      acl2::nfix-when-natp acl2::nfix-when-not-natp natp posp zp (:e natp) (:e nfix) (:e ts-lfront-layer-clock)
       (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((acl2::s14-run-layer-prefix 0 ell 0 ram (acl2::stories260k-fixed-rom) tape)
                          (ts-mp-state-at 0 pins prior) (nthcdr 0 pins))
    :in-theory (union-theories '(natp zp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e ts-lfront-layer-clock) (:e zp) (:e binary-*) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-ing-no-lookup-bits
 (let ((i (loghead 10 i)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (< i 520) (ts-midexp-cursor (ts-ed-coordinate i pos limit)))) :rule-classes nil))
(local (defthmd ts-ing-lookup-previous
 (implies (and (posp n) (<= n 520))
    (and (natp (1- n)) (unsigned-byte-p 10 (1- n)) (< (1- n) 520) (<= (1- n) 520) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ing-lookup-step
 (implies (and (ts-ed-entry-p pos limit pins prior) (natp i) (< i 520) (<= i 520) (unsigned-byte-p 10 i)
       (ts-dual-lut-ready-p (ts-mp-state-at i pins prior)))
  (ts-dual-lut-ready-p (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :use (ts-ing-no-lookup-bits
      (:instance ts-ing-cursor-meets-the-input-type (env (ts-mp-env-at i pins prior)))
      (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks (n i))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 520))
      (:instance ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-ed-entry-p ts-tailroot-state-p ts-mp-env-at acl2::loghead-identity (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-ing-count (n) (if (zp n) 0 (1+ (ts-ing-count (1- n))))))
(local (defthmd ts-ing-lookup
 (implies (and (ts-ed-entry-p pos limit pins prior) (ts-dual-lut-ready-p prior) (natp n) (<= n 520))
   (ts-dual-lut-ready-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-ing-count n) :in-theory (union-theories '((:induction ts-ing-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ing-lookup-previous (:instance ts-ing-lookup-step (i (1- n))))
    :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ing-normalization-entry
 (implies (and (ts-ed-entry-p pos limit pins prior) (ts-dual-lut-ready-p prior))
   (ts-midrms-aligned-p 2 0 0 pos limit (nth 520 pins) (ts-mp-state-at 520 pins prior)))
 :hints (("Goal" :use ((:instance ts-ing-lookup (n 520))
    (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks (n 520))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth 520 pins)) (prior (ts-mp-state-at 520 pins prior))))
   :in-theory (union-theories '(ts-ed-entry-p ts-tailroot-state-p ts-ed-coordinate ts-midrms-aligned-p ts-midrms-coordinate ts-nc-coordinate
    (:e natp) (:e <) (:e binary-+) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos0-the-original-tape-reaches-the-first-matching-normalizer-in-520-clocks
 (let ((out (ts-mp-state-at 520 pins prior)) (embedded (ts-qjoin-embedded 0 ram tape)))
  (implies (and (ts-ed-entry-p 0 limit pins prior) (ts-dual-lut-ready-p prior)
           (unsigned-byte-p 9 (nth 0 tape)) (equal (ts-ti-word 0 prior) (nth 0 tape)))
   (ts-lpos0-entry-p 0 limit (nthcdr 520 pins) out embedded tape)))
 :hints (("Goal" :use ((:instance ts-ing-the-physical-embedding-memory-agrees-with-the-original-two-position-blocks (pos 0))
    (:instance ts-ing-normalization-entry (pos 0))
    (:instance ts-lprob-suffix-first-pin (n 520)))
   :in-theory (union-theories '(ts-qjoin-embedded ts-ed-entry-p ts-lpos0-entry-p ts-midrms-domain
       (:e member-equal) (:e natp) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-lpos0-fifth-layer-entry (ram tape)
 (acl2::s14-run-layer-prefix 4 0 0 (ts-qjoin-embedded 0 ram tape) (acl2::stories260k-fixed-rom) tape))
(defun ts-lpos0-fifth-normalizer-clock () (+ 520 (* 4 (ts-lfront-layer-clock 0))))
(defun ts-lpos0-fifth-projection-clock () (+ (ts-lpos0-fifth-normalizer-clock) (ts-lfront-output-clock 0)))

(defun ts-lpos0-tape-p (limit pins prior tape)
 (and (ts-ed-entry-p 0 limit pins prior) (ts-dual-lut-ready-p prior)
      (unsigned-byte-p 9 (nth 0 tape)) (equal (ts-ti-word 0 prior) (nth 0 tape))))

(local (defthmd ts-lpos0-tape-shift-pins
 (equal (nthcdr (* 4 (ts-lfront-layer-clock 0)) (nthcdr 520 pins))
        (nthcdr (ts-lpos0-fifth-normalizer-clock) pins))
 :hints (("Goal" :in-theory (e/d (ts-lpos0-fifth-normalizer-clock acl2::nthcdr-of-nthcdr)
   (nthcdr ts-lfront-layer-clock))))))

(defthmd ts-lpos0-the-original-tape-reaches-the-fifth-layer-with-the-executable-activation
 (let ((n (ts-lpos0-fifth-normalizer-clock)))
 (implies (and (ts-lpos0-tape-p limit pins prior tape) (ts-nc-live-window-p n pins prior))
   (ts-lpos0-entry-p 4 limit (nthcdr n pins) (ts-mp-state-at n pins prior) (ts-lpos0-fifth-layer-entry ram tape) tape)))
 :hints (("Goal" :use (ts-lpos0-tape-shift-pins ts-lpos0-the-original-tape-reaches-the-first-matching-normalizer-in-520-clocks
    (:instance ts-lpos0-every-first-token-layer-prefix-agrees-with-the-executable-activation
      (n 4) (ell 0) (pins (nthcdr 520 pins)) (prior (ts-mp-state-at 520 pins prior)) (ram (ts-qjoin-embedded 0 ram tape)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 520) (n (* 4 (ts-lfront-layer-clock 0)))))
   :in-theory (union-theories '(ts-lpos0-tape-p ts-lpos0-fifth-layer-entry
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e ts-lpos0-fifth-normalizer-clock)
       (:e ts-lfront-layer-clock) (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-lpos0-fifth-layer-end-clock () (+ (ts-lpos0-fifth-normalizer-clock) (ts-lfront-layer-clock 0)))

(defthmd ts-lpos0-the-first-token-reaches-the-fifth-projection-with-the-executable-input-vectors
 (let* ((when (ts-lpos0-fifth-projection-clock)) (out (ts-mp-state-at when pins prior))
        (ref (ts-fj-layer-state 24 4 0 (ts-lpos0-fifth-layer-entry ram tape) tape)))
  (implies (and (ts-lpos0-tape-p limit pins prior tape)
                (ts-nc-live-window-p (ts-lpos0-fifth-layer-end-clock) pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-src-input-vector-agrees-p 55 out ref tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 0 limit) (nth when pins) out))))
 :hints (("Goal" :use (
    ts-lpos0-the-original-tape-reaches-the-fifth-layer-with-the-executable-activation
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lpos0-fifth-layer-end-clock)) (i (ts-lpos0-fifth-normalizer-clock)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lpos0-fifth-normalizer-clock)) (n (ts-lfront-layer-clock 0)))
    (:instance ts-lpos0-a-live-first-token-layer-needs-only-the-matching-activation-and-normalizer-entry
        (ell 4) (pins (nthcdr (ts-lpos0-fifth-normalizer-clock) pins))
        (prior (ts-mp-state-at (ts-lpos0-fifth-normalizer-clock) pins prior)) (ram (ts-lpos0-fifth-layer-entry ram tape)))
    (:instance ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary (ell 4) (pos 0)
        (pins (nthcdr (ts-lpos0-fifth-normalizer-clock) pins))
        (prior (ts-mp-state-at (ts-lpos0-fifth-normalizer-clock) pins prior)) (ram (ts-lpos0-fifth-layer-entry ram tape))))
 :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr
     (:e ts-lpos0-fifth-normalizer-clock) (:e ts-lpos0-fifth-projection-clock) (:e ts-lpos0-fifth-layer-end-clock)
     (:e ts-lfront-layer-clock) (:e ts-lfront-output-clock) (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
