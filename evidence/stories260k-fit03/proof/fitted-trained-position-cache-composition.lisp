; Carry executable activation and cache agreement across all five fitted layers of any position.
(in-package "SV")
(include-book "fitted-trained-layer-cache-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kframe-body-pc
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons
  (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal))
  (theory 'minimal-theory))))))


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


(defun ts-lpos-entry-p (ell pos limit pins prior ram tape)
 (and (ts-midrms-domain 2 ell pos limit)
      (ts-midrms-aligned-p 2 0 ell pos limit (nth 0 pins) prior)
      (ts-ref-x-ram-agrees-p prior ram tape)
      (ts-kframe-cache-prefix-agrees-p pos ell prior ram tape)))

(local (defthmd ts-lpos-layer-clock-is-natural-and-covers-its-prefix
 (implies (unsigned-byte-p 7 pos)
  (and (natp (ts-lfront-layer-clock pos)) (natp (ts-lfront-output-clock pos))
       (<= 94352 (ts-lfront-layer-clock pos)) (<= 108944 (ts-lfront-layer-clock pos))
       (<= 109456 (ts-lfront-layer-clock pos)) (<= (ts-lfront-output-clock pos) (ts-lfront-layer-clock pos))))
 :hints (("Goal" :in-theory (enable ts-lfront-layer-clock ts-lfront-output-clock ts-latt-clock-span
        ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
        natp unsigned-byte-p integer-range-p)))))

(local (defthmd ts-lpos-entry-domains
 (implies (ts-lpos-entry-p ell pos limit pins prior ram tape)
    (and (unsigned-byte-p 3 ell) (< ell 5) (natp ell) (unsigned-byte-p 7 pos) (natp pos)
         (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-entry-p ts-midrms-domain acl2::unsigned-byte-p-forward natp
    (:e member-equal)) (theory 'minimal-theory))))))

(defthmd ts-lpos-the-activation-and-computed-cache-prefix-establish-a-complete-layer-entry
 (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lfront-layer-clock pos) pins prior))
   (ts-lfront-complete-layer-entry-p ell pos limit pins prior ram tape))
 :hints (("Goal" :use (
    ts-lpos-entry-domains ts-lpos-layer-clock-is-natural-and-covers-its-prefix
    ts-kframe-the-computed-cache-prefix-supplies-all-earlier-pages-of-the-next-layer
    ts-kframe-the-executable-earlier-pages-at-layer-entry-suffice-for-the-trained-cache-copy
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock pos)) (i 94352))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock pos)) (i 108944))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lfront-layer-clock pos)) (i 109456)))
   :in-theory (union-theories '(ts-lpos-entry-p ts-lfront-complete-layer-entry-p
        ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-a-completed-layer-supplies-the-next-executable-activation-and-cache
 (let* ((clock (ts-lfront-layer-clock pos)) (out (ts-mp-state-at clock pins prior))
        (ref (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-nc-live-window-p clock pins prior) (< ell 4))
    (ts-lpos-entry-p (1+ ell) pos limit (nthcdr clock pins) out ref tape)))
 :hints (("Goal" :use (
   ts-lpos-entry-domains ts-lpos-layer-clock-is-natural-and-covers-its-prefix
   ts-lpos-the-activation-and-computed-cache-prefix-establish-a-complete-layer-entry
   ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer
   ts-lready-a-completed-layer-delivers-the-next-normalizer-entry
   ts-kframe-the-complete-trained-layer-extends-the-computed-cache-prefix
   (:instance ts-lprob-suffix-first-pin (n (ts-lfront-layer-clock pos))))
   :in-theory (union-theories '(ts-lpos-entry-p ts-midrms-domain unsigned-byte-p integer-range-p
       (:e binary-+) (:e expt) (:e natp) (:e equal) (:e <) (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-lpos-run-layers (n ell pos pins prior ram tape)
 (declare (xargs :measure (nfix n)))
 (if (zp n) (list ell pins prior ram tape)
  (let ((k (ts-lfront-layer-clock pos)))
   (ts-lpos-run-layers (1- n) (1+ ell) pos (nthcdr k pins) (ts-mp-state-at k pins prior)
        (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape) tape)))))

(local (defthmd ts-lpos-layer-time
 (implies (and (unsigned-byte-p 7 pos) (natp ell) (natp n) (posp n) (< (+ ell n) 5))
  (let ((k (ts-lfront-layer-clock pos)))
   (and (< ell 4) (natp (* k (1- n))) (natp (1- n))
        (equal (+ k (* k (1- n))) (* k n)) (equal (+ (* k (1- n)) k) (* k n))
        (equal (+ (1+ ell) (1- n)) (+ ell n))
        (natp (* k n)) (<= k (* k n)) (< (+ (1+ ell) (1- n)) 5))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
    :in-theory (e/d (natp posp) (ts-lfront-layer-clock))))))

(defthmd ts-lpos-each-layer-prefix-agrees-on-its-executable-activation-and-cache
 (let* ((k (* (ts-lfront-layer-clock pos) n))
        (logical (acl2::s14-run-layer-prefix n ell pos ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (natp n) (natp ell) (< (+ ell n) 5)
                (ts-lpos-entry-p ell pos limit pins prior ram tape) (ts-nc-live-window-p k pins prior))
   (ts-lpos-entry-p (+ ell n) pos limit (nthcdr k pins) (ts-mp-state-at k pins prior) logical tape)))
 :hints (("Goal" :induct (ts-lpos-run-layers n ell pos pins prior ram tape)
    :in-theory (union-theories '((:induction ts-lpos-run-layers) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lpos-entry-domains ts-lpos-layer-time ts-lpos-layer-clock-is-natural-and-covers-its-prefix ts-lpos-a-completed-layer-supplies-the-next-executable-activation-and-cache
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (* (ts-lfront-layer-clock pos) n)) (i (ts-lfront-layer-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lfront-layer-clock pos)) (n (* (ts-lfront-layer-clock pos) (1- n)))))
    :expand ((acl2::s14-run-layer-prefix n ell pos ram (acl2::stories260k-fixed-rom) tape))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nthcdr-of-nthcdr
      acl2::nfix-when-natp acl2::nfix-when-not-natp natp posp zp (:e natp) (:e nfix)
       (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((acl2::s14-run-layer-prefix 0 ell pos ram (acl2::stories260k-fixed-rom) tape)
                          (ts-mp-state-at 0 pins prior) (nthcdr 0 pins))
    :in-theory (union-theories '(natp zp acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e zp) (:e binary-*) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



(defun ts-lpos-tape-p (pos limit pins prior ram tape)
 (and (ts-ed-entry-p pos limit pins prior) (ts-dual-lut-ready-p prior)
      (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape))
      (ts-kframe-cache-prefix-agrees-p pos 0 prior ram tape)))

(local (defthmd ts-kframe-embedding-coordinate-pcs
 (implies (and (natp i) (< i 520))
  (let ((pc (nth 2 (ts-ed-coordinate i pos limit))))
    (and (natp pc) (<= 0 pc) (<= pc 1))))
 :hints (("Goal" :in-theory (enable ts-ed-coordinate natp)))))

(local (defthmd ts-kframe-embedding-live-pcs
 (implies (ts-ed-entry-p pos limit pins prior)
   (ts-kframe-interval-p 0 1 520 pins prior))
 :hints (("Goal" :use (
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n 520) (i (ts-kframe-interval-p-witness 0 1 520 pins prior)))
    (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks
       (n (ts-kframe-interval-p-witness 0 1 520 pins prior)))
    (:instance ts-kframe-embedding-coordinate-pcs (i (ts-kframe-interval-p-witness 0 1 520 pins prior)))
    (:instance ts-kframe-body-pc (env (ts-mp-env-at (ts-kframe-interval-p-witness 0 1 520 pins prior) pins prior))))
   :in-theory (union-theories '(ts-kframe-interval-p ts-ed-entry-p ts-tailroot-state-p ts-mp-env-at (:e natp))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-embedding-preserves-each-cache-word
 (implies (and (ts-ed-entry-p pos limit pins prior) (booleanp v))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 520 pins prior))
          (ts-kbus-original v head col inner ell prior)))
 :hints (("Goal" :use (
   ts-kframe-embedding-live-pcs
   (:instance ts-kframe-a-live-interval-with-pcs-away-from-the-copy-preserves-every-cache-word
      (lo 0) (hi 1) (n 520)))
   :in-theory (union-theories '(ts-ed-entry-p (:e natp) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-reference-embedding-preserves-each-cache-word
 (equal (ts-latt-model-cache v head col inner ell (ts-qjoin-embedded pos ram tape) tape)
        (ts-latt-model-cache v head col inner ell ram tape))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
   (acl2::addr (list (if v :vc :kc) ell col (+ (* 8 (floor head 2)) inner)))
   (acl2::plan (take 2 (acl2::tp-position pos)))
   (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (e/d (ts-latt-model-cache ts-qjoin-embedded acl2::s14-plan-does-not-write-bank
        acl2::s14-body-does-not-write-bank acl2::tp-position acl2::tp-block)
      (acl2::tp-read acl2::tp-run-plan acl2::tp-layers floor acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kframe-embedding-preserves-the-computed-cache-prefix
 (implies (and (ts-ed-entry-p pos limit pins prior) (ts-kframe-cache-prefix-agrees-p pos 0 prior ram tape))
   (ts-kframe-cache-prefix-agrees-p pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))
 :hints (("Goal" :use (
    (:instance ts-kframe-cache-prefix-agrees-p-necc (progressed 0) (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))))
    (:instance ts-kframe-embedding-preserves-each-cache-word (v (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (ell (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))))
    (:instance ts-kframe-reference-embedding-preserves-each-cache-word (v (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (ell (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))) (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape)))))
   :expand ((ts-kframe-cache-prefix-agrees-p pos 0 (ts-mp-state-at 520 pins prior) (ts-qjoin-embedded pos ram tape) tape))
   :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-the-token-intake-delivers-the-executable-embedding-and-retains-the-computed-cache
 (let ((out (ts-mp-state-at 520 pins prior)) (embedded (ts-qjoin-embedded pos ram tape)))
  (implies (ts-lpos-tape-p pos limit pins prior ram tape)
   (ts-lpos-entry-p 0 pos limit (nthcdr 520 pins) out embedded tape)))
 :hints (("Goal" :use (
    ts-ing-the-physical-embedding-memory-agrees-with-the-original-two-position-blocks
    ts-ing-normalization-entry ts-kframe-embedding-preserves-the-computed-cache-prefix
    (:instance ts-lprob-suffix-first-pin (n 520)))
   :in-theory (union-theories '(ts-lpos-tape-p ts-qjoin-embedded ts-ed-entry-p ts-lpos-entry-p ts-midrms-domain
       (:e member-equal) (:e natp) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-lpos-fifth-layer-entry (pos ram tape)
 (acl2::s14-run-layer-prefix 4 0 pos (ts-qjoin-embedded pos ram tape) (acl2::stories260k-fixed-rom) tape))
(defun ts-lpos-fifth-normalizer-clock (pos) (+ 520 (* 4 (ts-lfront-layer-clock pos))))
(defun ts-lpos-fifth-projection-clock (pos) (+ (ts-lpos-fifth-normalizer-clock pos) (ts-lfront-output-clock pos)))
(defun ts-lpos-end-clock (pos) (+ (ts-lpos-fifth-normalizer-clock pos) (ts-lfront-layer-clock pos)))
(defun ts-lpos-model-output (pos ram tape)
 (acl2::tp-run-plan (acl2::tp-position pos) ram (acl2::stories260k-fixed-rom) tape))

(local (defthmd ts-lpos-tape-domain
 (implies (ts-lpos-tape-p pos limit pins prior ram tape)
  (and (unsigned-byte-p 7 pos) (natp pos) (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-tape-p ts-ed-entry-p natp acl2::unsigned-byte-p-forward)
     (theory 'minimal-theory))))))

(local (defthmd ts-lpos-clock-arithmetic
 (implies (unsigned-byte-p 7 pos)
  (let* ((clock (ts-lfront-layer-clock pos)) (normalizer (ts-lpos-fifth-normalizer-clock pos))
         (end (ts-lpos-end-clock pos)) (proj (ts-lpos-fifth-projection-clock pos)))
   (and (natp normalizer) (natp end) (natp proj) (natp (* 4 clock))
        (<= normalizer end) (<= proj end) (<= (ts-lfront-output-clock pos) clock))))
 :hints (("Goal" :use (ts-lpos-layer-clock-is-natural-and-covers-its-prefix)
   :in-theory (e/d (ts-lpos-fifth-normalizer-clock ts-lpos-end-clock ts-lpos-fifth-projection-clock natp)
                   (ts-lfront-layer-clock ts-lfront-output-clock))))))

(local (defthmd ts-lpos-executable-position-ends-with-the-fifth-layer
 (equal (ts-lpos-model-output pos ram tape)
    (acl2::tp-run-plan (acl2::tp-layer 4 pos) (ts-lpos-fifth-layer-entry pos ram tape)
                       (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :use ((:instance acl2::s14-position-executes-embedding-then-five-real-layers
         (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::ram ram) (acl2::tape tape) (acl2::pos pos)))
    :expand ((:free (ell st) (acl2::s14-run-layer-prefix 5 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 4 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 3 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 2 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 1 ell pos st (acl2::stories260k-fixed-rom) tape))
       (:free (ell st) (acl2::s14-run-layer-prefix 0 ell pos st (acl2::stories260k-fixed-rom) tape)))
    :in-theory (union-theories '(ts-lpos-model-output ts-lpos-fifth-layer-entry ts-qjoin-embedded
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-the-original-token-intake-reaches-the-fifth-layer-with-its-executable-activation-and-cache
 (let ((n (ts-lpos-fifth-normalizer-clock pos)))
 (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (ts-nc-live-window-p n pins prior))
   (ts-lpos-entry-p 4 pos limit (nthcdr n pins) (ts-mp-state-at n pins prior) (ts-lpos-fifth-layer-entry pos ram tape) tape)))
 :hints (("Goal" :use (ts-lpos-tape-domain ts-lpos-clock-arithmetic ts-lpos-the-token-intake-delivers-the-executable-embedding-and-retains-the-computed-cache
    (:instance ts-lpos-each-layer-prefix-agrees-on-its-executable-activation-and-cache
      (n 4) (ell 0) (pins (nthcdr 520 pins)) (prior (ts-mp-state-at 520 pins prior)) (ram (ts-qjoin-embedded pos ram tape)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 520) (n (* 4 (ts-lfront-layer-clock pos)))))
   :in-theory (union-theories '(ts-lpos-fifth-layer-entry ts-lpos-fifth-normalizer-clock
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nthcdr-of-nthcdr
       acl2::nfix-when-natp acl2::commutativity-of-* acl2::commutativity-of-+ (:e nfix) (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-the-reached-fifth-layer-meets-all-clock-and-cache-conditions
 (let* ((k (ts-lpos-fifth-normalizer-clock pos)) (entry (ts-mp-state-at k pins prior)))
 (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (ts-nc-live-window-p (ts-lpos-end-clock pos) pins prior))
   (ts-lfront-complete-layer-entry-p 4 pos limit (nthcdr k pins) entry (ts-lpos-fifth-layer-entry pos ram tape) tape)))
 :hints (("Goal" :use (
    ts-lpos-tape-domain ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix
    ts-lpos-the-original-token-intake-reaches-the-fifth-layer-with-its-executable-activation-and-cache
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lpos-end-clock pos)) (i (ts-lpos-fifth-normalizer-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lpos-fifth-normalizer-clock pos)) (n (ts-lfront-layer-clock pos)))
    (:instance ts-lpos-the-activation-and-computed-cache-prefix-establish-a-complete-layer-entry
       (ell 4) (pins (nthcdr (ts-lpos-fifth-normalizer-clock pos) pins))
       (prior (ts-mp-state-at (ts-lpos-fifth-normalizer-clock pos) pins prior)) (ram (ts-lpos-fifth-layer-entry pos ram tape))))
  :in-theory (union-theories '(ts-lpos-end-clock) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lpos-the-fifth-projection-receives-the-executable-vectors-at-every-position
 (let* ((when (ts-lpos-fifth-projection-clock pos)) (out (ts-mp-state-at when pins prior))
        (ref (ts-fj-layer-state 24 4 pos (ts-lpos-fifth-layer-entry pos ram tape) tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lpos-end-clock pos) pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-src-input-vector-agrees-p 55 out ref tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos limit) (nth when pins) out))))
 :hints (("Goal" :use (
    ts-lpos-tape-domain ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix
    ts-lpos-the-reached-fifth-layer-meets-all-clock-and-cache-conditions
    (:instance ts-lfront-the-layer-attention-prefix-delivers-the-executable-projection-boundary (ell 4)
        (pins (nthcdr (ts-lpos-fifth-normalizer-clock pos) pins))
        (prior (ts-mp-state-at (ts-lpos-fifth-normalizer-clock pos) pins prior)) (ram (ts-lpos-fifth-layer-entry pos ram tape))))
  :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+
       ts-lpos-fifth-projection-clock (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache
 (let* ((n (ts-lpos-end-clock pos)) (out (ts-mp-state-at n pins prior))
        (ref (ts-lpos-model-output pos ram tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (ts-nc-live-window-p n pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-kframe-cache-prefix-agrees-p pos 5 out ref tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 4 pos limit) (nth n pins) out)
        (ts-dual-lut-ready-p out))))
 :hints (("Goal" :use (
    ts-lpos-tape-domain ts-lpos-clock-arithmetic ts-lpos-layer-clock-is-natural-and-covers-its-prefix
    ts-lpos-the-reached-fifth-layer-meets-all-clock-and-cache-conditions
    ts-lpos-executable-position-ends-with-the-fifth-layer
    (:instance ts-lpos-the-original-token-intake-reaches-the-fifth-layer-with-its-executable-activation-and-cache)
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-lpos-end-clock pos)) (i (ts-lpos-fifth-normalizer-clock pos)))
    (:instance ts-lfront-the-complete-fitted-layer-agrees-with-the-executable-layer (ell 4)
        (pins (nthcdr (ts-lpos-fifth-normalizer-clock pos) pins))
        (prior (ts-mp-state-at (ts-lpos-fifth-normalizer-clock pos) pins prior)) (ram (ts-lpos-fifth-layer-entry pos ram tape)))
    (:instance ts-kframe-the-complete-trained-layer-extends-the-computed-cache-prefix (ell 4)
        (pins (nthcdr (ts-lpos-fifth-normalizer-clock pos) pins))
        (prior (ts-mp-state-at (ts-lpos-fifth-normalizer-clock pos) pins prior)) (ram (ts-lpos-fifth-layer-entry pos ram tape)))
    (:instance ts-lready-the-complete-trained-layer-restores-lookup-readiness (ell 4)
        (pins (nthcdr (ts-lpos-fifth-normalizer-clock pos) pins))
        (prior (ts-mp-state-at (ts-lpos-fifth-normalizer-clock pos) pins prior)) (ram (ts-lpos-fifth-layer-entry pos ram tape))))
  :in-theory (union-theories '(ts-lpos-entry-p ts-lpos-end-clock
    ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-+
    (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-lpos-next-position-address-was-computed
 (implies (and (natp pos) (ts-kframe-computed-address-p (1+ pos) 0 cache-layer cache-col head inner))
    (ts-kframe-computed-address-p pos 5 cache-layer cache-col head inner))
 :hints (("Goal" :in-theory (enable ts-kframe-computed-address-p unsigned-byte-p integer-range-p natp)))))

(defthmd ts-lpos-five-completed-layers-supply-the-cache-prefix-of-the-next-position
 (implies (and (natp pos) (ts-kframe-cache-prefix-agrees-p pos 5 prior ram tape))
   (ts-kframe-cache-prefix-agrees-p (1+ pos) 0 prior ram tape))
 :hints (("Goal" :use (
  (:instance ts-lpos-next-position-address-was-computed
     (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape))))
  (:instance ts-kframe-cache-prefix-agrees-p-necc (progressed 5)
     (value (mv-nth 0 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (cache-layer (mv-nth 1 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (cache-col (mv-nth 2 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (head (mv-nth 3 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))
     (inner (mv-nth 4 (ts-kframe-cache-prefix-agrees-p-witness (1+ pos) 0 prior ram tape)))))
  :expand ((ts-kframe-cache-prefix-agrees-p (1+ pos) 0 prior ram tape))
  :in-theory (theory 'minimal-theory)
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-position-zero-has-no-computed-cache-premise
 (ts-kframe-cache-prefix-agrees-p 0 0 prior ram tape)
 :hints (("Goal" :in-theory (union-theories '(ts-kframe-cache-prefix-agrees-p ts-kframe-computed-address-p
      unsigned-byte-p integer-range-p (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lpos-a-completed-position-supplies-the-next-tape-entry
 (let* ((k (ts-lpos-end-clock pos)) (after (ts-mp-state-at k pins prior)) (tail (nthcdr k pins))
        (model (ts-lpos-model-output pos ram tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (< pos limit)
       (ts-nc-live-window-p (+ k 520) pins prior)
       (unsigned-byte-p 9 (nth (1+ pos) tape)) (equal (ts-ti-word (1+ pos) after) (nth (1+ pos) tape)))
   (ts-lpos-tape-p (1+ pos) limit tail after model tape)))
 :hints (("Goal" :use (
    ts-lpos-tape-domain ts-lpos-clock-arithmetic
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ (ts-lpos-end-clock pos) 520)) (i (ts-lpos-end-clock pos)))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-lpos-end-clock pos)) (n 520))
    ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache
    (:instance ts-lpos-five-completed-layers-supply-the-cache-prefix-of-the-next-position
      (prior (ts-mp-state-at (ts-lpos-end-clock pos) pins prior)) (ram (ts-lpos-model-output pos ram tape)))
    (:instance ts-lprob-suffix-first-pin (n (ts-lpos-end-clock pos))))
  :in-theory (union-theories '(ts-lpos-tape-p ts-ed-entry-p ts-pc-coordinate ts-ed-coordinate
     unsigned-byte-p integer-range-p natp (:e expt) (:e natp) (:e <) (:e member-equal) (:e equal))
     (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
