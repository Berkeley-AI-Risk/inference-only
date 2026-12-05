; From the original token on the tape, follow the first 109,464 clocks to the trained model Q/K/V frame and the first cache-copy instruction.
(in-package "SV")
(include-book "fitted-trained-rotary-original-model-meaning" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-rbind-pair (bank probe) (+ (if (eq bank :q) 0 32) (logtail 1 probe)))
(defun ts-rbind-lane-p (bank probe)
 (and (member-equal bank '(:q :k)) (unsigned-byte-p 9 probe) (< probe (ts-qjoin-rows bank))))
(defun ts-rbind-layout (bank probe)
 (let* ((want (ts-rbind-pair bank probe)) (r (ts-rspan-row want)) (bit (loghead 1 probe)))
 (and (natp want) (< want 48) (equal (ts-rspan-bank want) bank) (natp r) (bitp bit) (equal (ts-rspan-index want bit) probe)
    (equal (ts-rspan-index want 0) (* 2 r)) (equal (ts-rspan-index want 1) (+ 1 (* 2 r)))
    (natp (* 2 r)) (natp (+ 1 (* 2 r))) (< r (acl2::s14-rope-pair-count bank))
    (< (* 2 r) (* 2 (acl2::s14-rope-pair-count bank))) (< (+ 1 (* 2 r)) (* 2 (acl2::s14-rope-pair-count bank)))
    (unsigned-byte-p 9 (* 2 r)) (unsigned-byte-p 9 (+ 1 (* 2 r))) (< (* 2 r) (ts-qjoin-rows bank)) (< (+ 1 (* 2 r)) (ts-qjoin-rows bank))
    (equal probe (if (equal bit 1) (+ 1 (* 2 r)) (* 2 r))))))
(local (fgl::def-fgl-thm ts-rbind-layout-check
 (let ((p (loghead 9 probe)) (bank (if q :q :k))) (implies (ts-rbind-lane-p bank p) (ts-rbind-layout bank p))) :rule-classes nil))
(local (defthmd ts-rbind-geometry
 (implies (ts-rbind-lane-p bank probe) (ts-rbind-layout bank probe))
 :hints (("Goal" :use ((:instance ts-rbind-layout-check (q (equal bank :q))))
   :in-theory (union-theories '(ts-rbind-lane-p member-equal car-cons cdr-cons acl2::loghead-identity (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-rbind-start-word (bank i ell pos ram tape)
   (ts-rmodel-read bank i (ts-fj-layer-state 13 ell pos ram tape) tape))
(local (defthmd ts-rbind-start-type
 (implies (and (member-equal bank '(:q :k)) (natp i) (< i (* 2 (acl2::s14-rope-pair-count bank))) (natp ell))
   (signed-byte-p 16 (ts-rbind-start-word bank i ell pos ram tape)))
 :hints (("Goal" :use ((:instance acl2::s14-original-q-and-k-at-each-rotary-entry-are-the-saturated-projection-words
       (acl2::src bank) (acl2::i i) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape) (acl2::rom (acl2::stories260k-fixed-rom)))
       (:instance acl2::s14-q-rotation-preserves-the-k-source-vector (acl2::i i) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape) (acl2::rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(ts-rbind-start-word ts-rmodel-read ts-fj-layer-state acl2::s14-rope-start-block member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-mod (implies (natp row) (equal (loghead 2 row) (mod row 4)))
 :hints (("Goal" :in-theory (enable loghead acl2::imod natp)))))
(local (defthmd ts-rbind-coeff
 (implies (natp row)
   (equal (ts-rpair-coefficient sine pos row lookup tape)
          (acl2::s14-rotary-word (if sine :sin :cos) pos row (acl2::stories260k-fixed-rom))))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-coefficient ts-rbind-mod acl2::s14-rotary-word acl2::tp-read nth car-cons cdr-cons
     (:e zp) (:e endp) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rbind-word-width (unsigned-byte-p 40 (loghead 40 x)) :hints (("Goal" :in-theory (enable unsigned-byte-p-of-loghead)))))
(local (defthmd ts-rbind-start (equal (ts-rspan-cell 0 bank i pins prior) (ts-fr-word bank i prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-rspan-cell (:e binary-*) (:e zp)) (theory 'minimal-theory))))))
(defun ts-rbind-inputs-p (bank probe ell pos ram tape prior)
 (let* ((r (ts-rspan-row (ts-rbind-pair bank probe))) (even (* 2 r)) (odd (+ 1 even)))
   (and (equal (ts-fr-word bank even prior) (loghead 40 (ts-rbind-start-word bank even ell pos ram tape)))
        (equal (ts-fr-word bank odd prior) (loghead 40 (ts-rbind-start-word bank odd ell pos ram tape))))))
(local (defthmd ts-rbind-pair-typed
 (implies (and (ts-rbind-lane-p bank probe) (ts-rbind-inputs-p bank probe ell pos ram tape prior))
   (ts-rspan-inputs-p (ts-rbind-pair bank probe) pins prior))
 :hints (("Goal" :use (ts-rbind-geometry)
   :in-theory (union-theories '(ts-rbind-layout ts-rspan-inputs-p ts-rbind-inputs-p ts-rbind-start ts-rbind-word-width) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rbind-source-layout
 (let* ((want (ts-rbind-pair bank probe)) (r (ts-rspan-row want)) (e (* 2 r)) (o (+ 1 e)))
 (implies (ts-rbind-lane-p bank probe)
    (and (natp r) (equal (ts-rspan-bank want) bank) (equal (ts-rspan-index want 0) e) (equal (ts-rspan-index want 1) o)
      (natp e) (natp o) (< e (* 2 (acl2::s14-rope-pair-count bank))) (< o (* 2 (acl2::s14-rope-pair-count bank))))))
 :hints (("Goal" :use (ts-rbind-geometry) :in-theory (union-theories '(ts-rbind-layout natp unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-original-reference-pair
 (let* ((want (ts-rbind-pair bank probe)) (r (ts-rspan-row want)) (odd (equal (loghead 1 probe) 1))
        (pair (ts-rmodel-start-pair bank r ell pos ram tape)))
 (implies (and (ts-rbind-lane-p bank probe) (natp ell) (ts-rbind-inputs-p bank probe ell pos ram tape prior))
    (equal (ts-rspan-original-result want (loghead 1 probe) pos pins prior lookup tape)
           (loghead 40 (if odd (cadr pair) (car pair))))))
 :hints (("Goal" :use (ts-rbind-source-layout
      (:instance ts-rbind-start-type (i (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))))
      (:instance ts-rbind-start-type (i (+ 1 (* 2 (ts-rspan-row (ts-rbind-pair bank probe))))))
      (:instance acl2::s14-trained-rotary-reads-fit-signed16 (acl2::pos pos) (acl2::i (ts-rspan-row (ts-rbind-pair bank probe))))
      (:instance ts-rmodel-the-physical-pair-formula-is-the-original-reference-rotation
         (odd (equal (loghead 1 probe) 1))
         (x (ts-rbind-start-word bank (* 2 (ts-rspan-row (ts-rbind-pair bank probe))) ell pos ram tape))
         (y (ts-rbind-start-word bank (+ 1 (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))) ell pos ram tape))
         (sine (acl2::s14-rotary-word :sin pos (ts-rspan-row (ts-rbind-pair bank probe)) (acl2::stories260k-fixed-rom)))
         (cosine (acl2::s14-rotary-word :cos pos (ts-rspan-row (ts-rbind-pair bank probe)) (acl2::stories260k-fixed-rom)))))
   :in-theory (union-theories '(ts-rbind-layout ts-rbind-lane-p ts-rbind-inputs-p ts-rspan-original-result ts-rbind-start ts-rbind-coeff ts-rmodel-start-pair
      ts-rbind-start-word (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-probe-value
 (let* ((r (ts-rspan-row (ts-rbind-pair bank probe))) (pair (ts-rmodel-start-pair bank r ell pos ram tape)))
 (implies (and (ts-rbind-lane-p bank probe) (natp pos))
    (equal (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape)
        (if (equal (loghead 1 probe) 1) (cadr pair) (car pair)))))
 :hints (("Goal" :use (ts-rbind-geometry
      (:instance ts-rmodel-both-original-rope-blocks-give-the-two-rotated-elements-at-layer-block-15 (row (ts-rspan-row (ts-rbind-pair bank probe)))))
    :cases ((equal (loghead 1 probe) 1))
    :in-theory (union-theories '(ts-rbind-lane-p ts-rbind-layout (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-rbind-target-check
 (let* ((p (loghead 9 probe)) (bank (if q :q :k)) (want (ts-rbind-pair bank p)) (bit (loghead 1 p)))
  (implies (ts-rbind-lane-p bank p) (and (natp want) (< want 48) (bitp bit) (equal (ts-rspan-bank want) bank) (equal (ts-rspan-index want bit) p))))
 :rule-classes nil))
(local (defthmd ts-rbind-target
 (let ((want (ts-rbind-pair bank probe)) (bit (loghead 1 probe)))
  (implies (ts-rbind-lane-p bank probe) (and (natp want) (< want 48) (bitp bit) (equal (ts-rspan-bank want) bank) (equal (ts-rspan-index want bit) probe))))
 :hints (("Goal" :use ((:instance ts-rbind-target-check (q (equal bank :q))))
   :in-theory (union-theories '(ts-rbind-lane-p member-equal car-cons cdr-cons acl2::loghead-identity (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rbind-the-14592-clock-rotation-delivers-the-original-layer-program-at-cache-entry
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (natp ell) (natp pos) (ts-rbind-lane-p bank probe)
          (ts-rbind-inputs-p bank probe ell pos ram tape prior))
  (equal (ts-fr-word bank probe (ts-mp-state-at 14592 pins prior))
     (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape))))
 :hints (("Goal" :use (ts-rbind-target ts-rbind-pair-typed ts-rbind-probe-value
       (:instance ts-rbind-original-reference-pair (lookup ram))
       (:instance ts-rspan-all-96-query-and-key-cells-at-cache-entry-are-rotations-of-the-original-projections
            (want (ts-rbind-pair bank probe)) (parity (loghead 1 probe))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rbind-tape-entry-p (pos limit pins prior tape)
 (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
       (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-dual-lut-ready-p prior)
       (ts-nc-live-window-p 109464 pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape))))
(local (defthmd ts-rbind-projection-prefix
 (implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (< probe (ts-qjoin-rows bank)))
  (and (equal (ts-fr-word bank probe (ts-mp-state-at 94872 pins prior)) (loghead 40 (ts-rbind-start-word bank probe 0 pos (ts-qjoin-embedded pos ram tape) tape)))
       (ts-resreg-state-p (list 1 0 22 0 0 0 0 0 pos limit) (nth 94872 pins) (ts-mp-state-at 94872 pins prior))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109464) (i 94872))
         ts-qjoin-the-94872-clocks-from-tape-intake-to-rotary-entry-establish-all-three-trained-projections)
   :in-theory (union-theories '(ts-rbind-tape-entry-p ts-rbind-start-word ts-rmodel-read (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-rbind-shifted-zero
 (equal (nth 0 (nthcdr 94872 pins)) (nth 94872 pins))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr) (nth nthcdr))))))
(local (defthmd ts-rbind-rotary-zero
 (equal (ts-rwalk-coordinate 0 0 pos limit) (list 1 0 22 0 0 0 0 0 pos limit))
 :hints (("Goal" :in-theory (union-theories '(ts-rwalk-coordinate ts-rwalk-point (:e ts-rwalk-site) (:e ts-rwalk-row) (:e ts-rwalk-age)) (theory 'minimal-theory))))))
(local (defthmd ts-rbind-shifted-entry
 (implies (ts-rbind-tape-entry-p pos limit pins prior tape)
   (ts-rkeep-rotation-p 0 pos limit (nthcdr 94872 pins) (ts-mp-state-at 94872 pins prior)))
 :hints (("Goal" :use ((:instance ts-rbind-projection-prefix (bank :q) (probe 0) (ram nil))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 94872) (n 14592)))
   :in-theory (union-theories '(ts-rbind-tape-entry-p ts-rkeep-rotation-p ts-rwalk-domain ts-rbind-rotary-zero ts-rbind-shifted-zero
     (:e member-equal) (:e ts-qjoin-rows) (:e unsigned-byte-p) (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-original-probe-bounds
 (let* ((r (ts-rspan-row (ts-rbind-pair bank probe))) (a (* 2 r)) (b (+ 1 a)))
 (implies (ts-rbind-lane-p bank probe)
   (and (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 a) (unsigned-byte-p 9 b) (< a (ts-qjoin-rows bank)) (< b (ts-qjoin-rows bank)))))
 :hints (("Goal" :use (ts-rbind-geometry)
   :in-theory (union-theories '(ts-rbind-lane-p ts-rbind-layout member-equal car-cons cdr-cons natp unsigned-byte-p integer-range-p
    (:e expt) (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rbind-shifted-words
 (implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (ts-rbind-lane-p bank probe))
   (ts-rbind-inputs-p bank probe 0 pos (ts-qjoin-embedded pos ram tape) tape (ts-mp-state-at 94872 pins prior)))
 :hints (("Goal" :use (ts-rbind-original-probe-bounds
      (:instance ts-rbind-projection-prefix (probe (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))))
      (:instance ts-rbind-projection-prefix (probe (+ 1 (* 2 (ts-rspan-row (ts-rbind-pair bank probe)))))))
   :in-theory (union-theories '(ts-rbind-inputs-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rbind-the-first-109464-clocks-deliver-the-original-trained-rotated-queries-and-keys-at-cache-entry
 (implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (ts-rbind-lane-p bank probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at 109464 pins prior))
       (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 0 pos (ts-qjoin-embedded pos ram tape) tape) tape))))
 :hints (("Goal" :use (ts-rbind-shifted-entry ts-rbind-shifted-words
    (:instance ts-rbind-the-14592-clock-rotation-delivers-the-original-layer-program-at-cache-entry
         (pins (nthcdr 94872 pins)) (prior (ts-mp-state-at 94872 pins prior)) (ell 0) (ram (ts-qjoin-embedded pos ram tape))))
    :in-theory (union-theories '(ts-rbind-tape-entry-p acl2::unsigned-byte-p-forward natp
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rbind-rope-preserves-other-array
 (implies (and (member-equal src '(:q :k)) (member-equal bank '(:v :x :n)))
   (equal (acl2::tp-read (list bank i) (acl2::tp-run-plan (acl2::tp-rope src pairs ell pos) model-ram rom tape) rom tape)
          (acl2::tp-read (list bank i) model-ram rom tape)))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan (acl2::addr (list bank i))
       (acl2::plan (acl2::tp-rope src pairs ell pos)) (acl2::ram model-ram) (acl2::rom rom) (acl2::tape tape)))
   :in-theory (e/d (acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank acl2::tp-rope acl2::tp-block member-equal)
       (acl2::tp-run-plan acl2::tp-read acl2::s14-any-unwritten-array-survives-a-real-m1-plan)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays
 (implies (member-equal bank '(:v :x :n))
   (equal (ts-rmodel-read bank i (ts-fj-layer-state 15 ell pos ram tape) tape)
          (ts-rmodel-read bank i (ts-fj-layer-state 13 ell pos ram tape) tape)))
 :hints (("Goal" :in-theory (union-theories '(ts-rmodel-read ts-fj-layer-state acl2::s14-m1-layer-state
     acl2::s14-q-and-k-rotations-are-layer-blocks-13-and-14 acl2::s14-splitting-a-reference-plan-preserves-execution
     ts-rbind-rope-preserves-other-array (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rbind-shifted-index
 (equal (nth 14592 (nthcdr 94872 pins)) (nth 109464 pins))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr) (nth nthcdr))))))
(defthmd ts-rbind-the-first-109464-clocks-deliver-the-original-values-and-reach-the-cache-copy
 (let ((out (ts-mp-state-at 109464 pins prior)) (layer-ram (ts-qjoin-embedded pos ram tape)))
 (implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (unsigned-byte-p 5 probe))
   (and (equal (ts-fr-word :v probe out) (loghead 40 (ts-rmodel-read :v probe (ts-fj-layer-state 15 0 pos layer-ram tape) tape)))
        (ts-resreg-state-p (list 1 0 38 0 0 0 0 0 pos limit) (nth 109464 pins) out))))
 :hints (("Goal" :use (ts-rbind-shifted-entry
        (:instance ts-rbind-projection-prefix (bank :v))
        (:instance ts-rspan-all-value-and-activation-cells-survive-the-complete-rotation (ell 0) (pins (nthcdr 94872 pins)) (prior (ts-mp-state-at 94872 pins prior)))
        (:instance ts-rwalk-all-14592-clocks-reach-the-key-value-cache-copy (ell 0) (pins (nthcdr 94872 pins)) (prior (ts-mp-state-at 94872 pins prior)))
        (:instance ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays (bank :v) (i probe) (ell 0) (ram (ts-qjoin-embedded pos ram tape))))
   :in-theory (union-theories '(ts-rkeep-rotation-p ts-rbind-start-word ts-rbind-rotary-zero ts-rbind-shifted-index
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state unsigned-byte-p integer-range-p (:e expt) (:e ts-qjoin-rows) (:e <)
     (:e member-equal) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
