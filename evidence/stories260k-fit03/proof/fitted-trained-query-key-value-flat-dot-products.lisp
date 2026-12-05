; Accumulate the trained 64-term attention projection dots on the original clock and input histories.
(in-package "SV")
(include-book "fitted-trained-query-key-value-flat-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-qdata-entry-p (pc ell pos limit pins prior)
 (and (ts-qwalk-domain pc ell pos limit)
      (ts-resreg-state-p (ts-qwalk-coordinate pc 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-qwalk-end pc) pins prior)))
(local (defthmd ts-qdata-time-is-natural (natp (ts-qwalk-end pc))
 :hints (("Goal" :in-theory (enable ts-qwalk-end ts-qwalk-rows)))))
(local (defthmd ts-qdata-control
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp i) (<= i (ts-qwalk-end pc)))
  (ts-resreg-state-p (ts-qwalk-coordinate pc i ell pos limit) (nth i pins) (ts-mp-state-at i pins prior)))
 :hints (("Goal" :use (ts-qdata-time-is-natural (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-qwalk-end pc)))
       (:instance ts-qwalk-one-entry-determines-every-cursor-and-both-engine-schedules-through-the-last-projection-row (n i)))
   :in-theory (union-theories '(ts-qdata-entry-p (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-cursor
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory))))))
(local (defthmd ts-qdata-sites
 (implies (ts-qwalk-clock-p s)
   (and (unsigned-byte-p 8 (nth 2 s)) (not (member-equal (nth 2 s) *ts-fw-norm-writers*))
        (not (member-equal (nth 2 s) *ts-ret-x-writers*))))
 :hints (("Goal" :in-theory (union-theories '(ts-qwalk-clock-p ts-midexp-cursor member-equal car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e equal) (:e unsigned-byte-p)) (theory 'minimal-theory))))))
(local (defthmd ts-qdata-after
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand (ts-mp-state-at (1+ i) pins prior) :in-theory (e/d (natp zp) (ts-mp-state-at ts-row-state-after))))))
(local (defthmd ts-qdata-input-edge
 (let ((st (ts-mp-state-at i pins prior)) (next (ts-mp-state-at (1+ i) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp i) (< i (ts-qwalk-end pc)) (unsigned-byte-p 6 probe))
   (and (equal (ts-head-activation-column-word probe next) (ts-head-activation-column-word probe st))
        (equal (ts-x-word probe next) (ts-x-word probe st)))))
 :hints (("Goal" :use (ts-qdata-control ts-qdata-time-is-natural
     ts-qwalk-every-projection-clock-has-the-next-reference-instruction-coordinate
     (:instance ts-qdata-sites (s (ts-qwalk-coordinate pc i ell pos limit)))
     (:instance ts-qdata-cursor (env (ts-qn-env (nth i pins) (ts-mp-state-at i pins prior))))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-qwalk-end pc)))
     (:instance ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     (:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-qdata-entry-p ts-resreg-state-p ts-qdata-after (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-qdata-count (n) (if (zp n) 0 (1+ (ts-qdata-count (1- n))))))
(local (defthmd ts-qdata-prev
 (implies (and (posp n) (<= n m)) (and (natp (1- n)) (< (1- n) m) (<= (1- n) m) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defthmd ts-qdata-all-attention-projection-clocks-preserve-the-original-normalized-and-residual-vectors
 (let ((next (ts-mp-state-at n pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-end pc)) (unsigned-byte-p 6 probe))
   (and (equal (ts-head-activation-column-word probe next) (ts-head-activation-column-word probe prior))
        (equal (ts-x-word probe next) (ts-x-word probe prior)))))
 :hints (("Goal" :induct (ts-qdata-count n) :in-theory (union-theories '((:induction ts-qdata-count) zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-qdata-prev (m (ts-qwalk-end pc))) (:instance ts-qdata-input-edge (i (1- n))))
     :in-theory (union-theories '(zp posp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(zp natp (:e zp)) (theory 'minimal-theory)))))

(defun ts-qdata-mac-start (pc row col) (+ (ts-qwalk-clear-end pc) (* 512 row) (* 8 col)))
(defun ts-qdata-scale-start (pc row) (+ (ts-qwalk-mac-end pc) (* 136 row)))
(defun ts-qdata-address-p (pc row) (and (unsigned-byte-p 6 row) (< row (ts-qwalk-rows pc))))
(defun ts-qdata-short-start (mac pc row col) (if mac (ts-qdata-mac-start pc row col) (* 8 row)))
(defun ts-qdata-short-site (mac pc) (if mac (1- pc) (- pc 2)))
(defun ts-qdata-samples (pc row col ell pos limit)
 (let ((scale (ts-qdata-scale-start pc row)))
  (and (natp scale) (natp (+ 136 scale)) (<= (+ 136 scale) (ts-qwalk-end pc)) (<= scale (ts-qwalk-end pc))
       (ts-matrix-div-domain pc row ell pos limit)
       (equal (ts-qwalk-coordinate pc scale ell pos limit) (ts-ds-coordinate pc 0 row ell pos limit))
       (let* ((site (1- pc)) (i (ts-qdata-mac-start pc row col)))
         (and (member-equal site '(11 15 19)) (member-equal site *ts-qm-sites*) (natp i) (<= i (ts-qwalk-end pc))
           (natp (+ 8 i)) (<= (+ 8 i) (ts-qwalk-end pc)) (ts-matrix-site-p site row col ell pos limit)
           (equal (ts-qwalk-coordinate pc i ell pos limit) (ts-matrix-coordinate site 0 row col ell pos limit))))
       (let* ((site (- pc 2)) (i (* 8 row)))
         (and (ts-qs-sites-p site) (not (ts-qs-clip-p site)) (member-equal site *ts-qm-sites*) (natp i) (<= i (ts-qwalk-end pc))
           (natp (+ 8 i)) (<= (+ 8 i) (ts-qwalk-end pc)) (ts-matrix-site-p site row 0 ell pos limit)
           (equal (ts-qwalk-coordinate pc i ell pos limit) (ts-matrix-coordinate site 0 row 0 ell pos limit)))))))
(defmacro ts-qdata-check-samples (site name)
 `(local (fgl::def-fgl-thm ,name
    (let ((r (loghead 6 row)) (c (loghead 6 col)) (e (loghead 3 ell)) (p (loghead 7 pos)) (l (loghead 7 limit)))
      (implies (and (ts-qwalk-domain ,site e p l) (ts-qdata-address-p ,site r)) (ts-qdata-samples ,site r c e p l)))
      :rule-classes nil)))
(ts-qdata-check-samples 12 ts-qdata-query-samples)
(ts-qdata-check-samples 16 ts-qdata-key-samples)
(ts-qdata-check-samples 20 ts-qdata-value-samples)
(local (defthmd ts-qdata-checked-samples
 (implies (and (ts-qwalk-domain pc ell pos limit) (ts-qdata-address-p pc row) (unsigned-byte-p 6 col))
    (ts-qdata-samples pc row col ell pos limit))
 :hints (("Goal" :use (ts-qdata-query-samples ts-qdata-key-samples ts-qdata-value-samples)
     :in-theory (union-theories '(ts-qwalk-domain ts-matrix-div-domain ts-qdata-address-p acl2::loghead-identity
       member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-window
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp i) (natp n) (natp (+ i n))
       (<= (+ i n) (ts-qwalk-end pc)))
    (ts-nc-live-window-p n (nthcdr i pins) (ts-mp-state-at i pins prior)))
 :hints (("Goal" :use (ts-qdata-time-is-natural (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-qwalk-end pc)) (i (+ i n)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k i)))
     :in-theory (union-theories '(ts-qdata-entry-p (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-indexed-env
 (implies (natp i) (equal (ts-mp-env-at 0 (nthcdr i pins) (ts-mp-state-at i pins prior))
        (ts-qn-env (nth i pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (k i) (j 0)))
    :in-theory (union-theories '(ts-mp-env-at acl2::commutativity-of-+ acl2::unicity-of-0 fix natp (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qdata-plus-eight (implies (natp i) (and (natp (+ 8 i)) (natp (+ i 8)))) :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-qdata-short-slot
 (let* ((i (ts-qdata-short-start mac pc row col)) (site (ts-qdata-short-site mac pc)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (unsigned-byte-p 6 col))
   (ts-qm-entry-p site row (if mac col 0) ell pos limit (nthcdr i pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :cases (mac)
       :use ((:instance ts-qdata-plus-eight (i (ts-qdata-short-start mac pc row col))) ts-qdata-checked-samples (:instance ts-qdata-control (i (ts-qdata-short-start mac pc row col)))
             (:instance ts-qdata-window (n 8) (i (ts-qdata-short-start mac pc row col))))
       :in-theory (union-theories '(ts-qdata-entry-p ts-qdata-short-start ts-qdata-short-site ts-qdata-samples
          ts-qm-entry-p ts-matrix-aligned-p ts-resreg-state-p ts-qdata-indexed-env acl2::commutativity-of-+ (:e natp) (:e equal))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qdata-known-sizes
 (implies (ts-fu-coordinate-p pc ell row col pins prior) (unsigned-byte-p 6 col))
 :hints (("Goal" :in-theory (union-theories '(ts-fu-coordinate-p ts-fu-domain-p) (theory 'minimal-theory))))))
(local (defthmd ts-qdata-truncation
 (implies (and (integerp acc) (integerp term))
    (equal (loghead 40 (+ (loghead 40 acc) term)) (loghead 40 (+ acc term))))
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x acc) (acl2::y term))
                (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 40) (acl2::x (loghead 40 acc)) (acl2::y term)))
   :in-theory (disable loghead bitops::loghead-of-+-of-loghead-same) :do-not-induct t))))
(local (defthmd ts-qdata-term-at-the-start
 (let ((w (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape))
       (x (acl2::tp-read (list :n col) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-fu-coordinate-p pc ell row col pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (integerp w) (integerp x) (unsigned-byte-p 16 (ts-head-activation-column-word col prior))
        (equal (ts-fw-increment pc ell row col ram tape prior) (* w x)))))
 :hints (("Goal" :use (ts-qdata-known-sizes ts-fu-the-five-layer-projections-fetch-their-trained-weight-normalized-input-and-old-accumulator
      (:instance ts-head-logit-frame-realizes-reference-normalization-p-necc (column col) (frame prior) (normalized ram)))
   :in-theory (union-theories '(ts-fw-increment acl2::logext-type) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-multiply-add
 (equal (acl2::s14-m1-op :mac acc w x) (+ acc (* w x)))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value)))))
(local (defthmd ts-qdata-reference-step
 (implies (and (posp n) (ts-fu-coordinate-p pc ell row col pins prior) (integerp acc)
     (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
  (and (integerp (ts-fq-acc acc pc ell row col ram tape))
       (equal (loghead 40 (+ (loghead 40 acc) (ts-fw-increment pc ell row col ram tape prior)))
              (loghead 40 (ts-fq-acc acc pc ell row col ram tape)))
       (equal (acl2::s14-dot-scan (ts-fq-terms n pc ell row col ram tape) acc)
           (acl2::s14-dot-scan (ts-fq-terms (1- n) pc ell row (1+ col) ram tape) (ts-fq-acc acc pc ell row col ram tape)))))
 :hints (("Goal" :use (ts-qdata-term-at-the-start
    (:instance ts-qdata-truncation (term (ts-fw-increment pc ell row col ram tape prior))))
    :expand ((:free (w r) (acl2::s14-project-terms n col w :n ell row ram r tape))
             (:free (a b) (acl2::s14-dot-scan (cons a b) acc)))
    :in-theory (union-theories '(ts-fq-terms ts-fq-acc ts-qdata-multiply-add car-cons cdr-cons natp posp zp endp
      (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-norm-frame
 (let ((st (ts-mp-state-at n pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-end pc))
      (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (ts-head-logit-frame-realizes-reference-normalization-p st ram tape)))
 :hints (("Goal" :use ((:instance ts-qdata-all-attention-projection-clocks-preserve-the-original-normalized-and-residual-vectors
       (probe (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-mp-state-at n pins prior) ram tape)))
    (:instance ts-head-logit-frame-realizes-reference-normalization-p-necc (frame prior) (normalized ram)
       (column (ts-head-logit-frame-realizes-reference-normalization-p-witness (ts-mp-state-at n pins prior) ram tape))))
    :expand ((ts-head-logit-frame-realizes-reference-normalization-p (ts-mp-state-at n pins prior) ram tape))
    :in-theory (union-theories '((:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-banks
 (implies (ts-qwalk-domain pc ell pos limit)
   (and (equal (ts-qm-bank (1- pc)) (ts-matrix-div-bank pc)) (equal (ts-qm-bank (- pc 2)) (ts-matrix-div-bank pc))
        (member-equal (ts-matrix-div-bank pc) *ts-qa-banks*) (member-equal (1- pc) '(11 15 19 68 72)) (member-equal (1- pc) '(11 15 19))))
 :hints (("Goal" :in-theory (enable ts-qwalk-domain ts-qm-bank ts-matrix-div-bank ts-fr-weight-bank member-equal)))))
(local (defthmd ts-qdata-next-column
 (equal (+ 8 (ts-qdata-mac-start pc row col)) (ts-qdata-mac-start pc row (1+ col)))
 :hints (("Goal" :in-theory (enable ts-qdata-mac-start)))))
(local (defthmd ts-qdata-fetch
 (let* ((at (ts-qdata-mac-start pc row col)) (st (ts-mp-state-at at pins prior)) (tail (nthcdr at pins)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (unsigned-byte-p 6 col))
     (ts-fu-coordinate-p (1- pc) ell row col tail st)))
 :hints (("Goal" :use (ts-qdata-banks (:instance ts-qdata-short-slot (mac t))
      (:instance ts-matrix-each-of-the-five-multiply-instructions-fetches-its-trained-coefficient-and-normalized-column
       (pc (1- pc)) (column col) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))))
    :in-theory (union-theories '(ts-qdata-entry-p ts-qdata-short-site ts-qdata-short-start ts-qm-entry-p (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qdata-address-bounds
 (implies (ts-qdata-address-p pc row) (and (unsigned-byte-p 9 row) (natp row)))
 :hints (("Goal" :in-theory (enable ts-qdata-address-p unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-qdata-single-trained-product
 (let* ((slot (ts-qdata-mac-start pc row col)) (st (ts-mp-state-at slot pins prior))
        (next (ts-mp-state-at (ts-qdata-mac-start pc row (1+ col)) pins prior))
        (site (1- pc)) (dst (ts-matrix-div-bank pc)) (new (ts-fq-acc acc site ell row col ram tape)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (unsigned-byte-p 6 col)
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape) (integerp acc) (posp n)
       (equal (ts-fr-word dst row st) (loghead 40 acc)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (and (integerp new) (equal (ts-fr-word dst row next) (loghead 40 new))
         (equal (ts-fr-word bank probe next)
                (if (and (equal bank dst) (equal probe row)) (loghead 40 new) (ts-fr-word bank probe st)))
         (equal (acl2::s14-dot-scan (ts-fq-terms n site ell row col ram tape) acc)
                (acl2::s14-dot-scan (ts-fq-terms (1- n) site ell row (1+ col) ram tape) new)))))
 :hints (("Goal" :use (ts-qdata-banks ts-qdata-fetch ts-qdata-checked-samples ts-qdata-address-bounds (:instance ts-qdata-short-slot (mac t))
       (:instance ts-qdata-norm-frame (n (ts-qdata-mac-start pc row col)))
       (:instance ts-qdata-term-at-the-start (pc (1- pc)) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior)))
       (:instance ts-qdata-reference-step (pc (1- pc)) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior)))
       (:instance ts-qm-each-query-key-and-value-mac-stores-its-trained-dot-product-step-and-preserves-all-other-cells
        (pc (1- pc)) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior)))
       (:instance ts-qm-each-query-key-and-value-mac-stores-its-trained-dot-product-step-and-preserves-all-other-cells
        (pc (1- pc)) (bank (ts-matrix-div-bank pc)) (probe row) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))))
     :in-theory (union-theories '(ts-qdata-entry-p ts-qdata-samples ts-qdata-short-start ts-qdata-short-site ts-qdata-next-column
        ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::commutativity-of-+ bitops::unsigned-byte-p-of-loghead
        (:e <) (:e nfix) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qdata-column-bounds
 (implies (and (posp n) (natp col) (<= (+ col n) 64))
  (and (unsigned-byte-p 6 col) (natp (1+ col)) (natp (1- n)) (<= (+ (1+ col) (1- n)) 64)
       (equal (+ (1+ col) (1- n)) (+ col n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-qdata-empty-dot
 (equal (acl2::s14-dot-scan (ts-fq-terms 0 pc ell row col ram tape) acc) acc)
 :hints (("Goal" :expand ((:free (j w src e r m rom tp) (acl2::s14-project-terms 0 j w src e r m rom tp))
           (acl2::s14-dot-scan nil acc)) :in-theory (union-theories '(ts-fq-terms (:e zp) (:e endp)) (theory 'minimal-theory))))))
(local (defun ts-qdata-dot-induct (n pc ell row col ram tape acc)
 (if (zp n) acc (ts-qdata-dot-induct (1- n) pc ell row (1+ col) ram tape (ts-fq-acc acc (1- pc) ell row col ram tape)))))
(defthmd ts-qdata-a-contiguous-row-of-products-accumulates-the-trained-dot-on-the-original-normalized-source
 (let* ((start (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))
        (after (ts-mp-state-at (ts-qdata-mac-start pc row (+ col n)) pins prior))
        (dst (ts-matrix-div-bank pc)) (dot (acl2::s14-dot-scan (ts-fq-terms n (1- pc) ell row col ram tape) acc)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (natp col) (natp n) (<= (+ col n) 64) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
       (integerp acc) (equal (ts-fr-word dst row start) (loghead 40 acc)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe after)
     (if (and (equal bank dst) (equal probe row)) (loghead 40 dot) (ts-fr-word bank probe start)))))
 :hints (("Goal" :induct (ts-qdata-dot-induct n pc ell row col ram tape acc)
        :in-theory (union-theories '((:induction ts-qdata-dot-induct) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-qdata-column-bounds ts-qdata-single-trained-product)
     :cases ((and (equal bank (ts-matrix-div-bank pc)) (equal probe row)))
     :in-theory (union-theories '(ts-qdata-column-bounds posp natp zp acl2::associativity-of-+ acl2::commutativity-of-+
       acl2::unicity-of-0 fix (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-qdata-empty-dot natp zp acl2::commutativity-of-+ acl2::unicity-of-0 fix (:e equal))
       (theory 'minimal-theory)))))
(defthmd ts-qdata-after-512-multiply-clocks-the-query-key-or-value-row-contains-its-complete-trained-dot
 (let* ((start (ts-mp-state-at (ts-qdata-mac-start pc row 0) pins prior))
        (after (ts-mp-state-at (ts-qdata-mac-start pc row 64) pins prior)) (dst (ts-matrix-div-bank pc)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape) (equal (ts-fr-word dst row start) 0)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe after)
       (if (and (equal bank dst) (equal probe row)) (loghead 40 (ts-fq-dot (1- pc) ell row ram tape)) (ts-fr-word bank probe start)))))
 :hints (("Goal" :use ((:instance ts-qdata-a-contiguous-row-of-products-accumulates-the-trained-dot-on-the-original-normalized-source
       (n 64) (col 0) (acc 0)))
   :in-theory (union-theories '(ts-fq-dot (:e loghead) (:e natp) (:e integerp) (:e binary-+) (:e <) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-qdata-next-clear
 (equal (+ 8 (* 8 row)) (* 8 (1+ row))) :hints (("Goal" :in-theory (enable acl2::distributivity)))))
(defthmd ts-qdata-every-clear-on-the-original-history-zeros-its-row-and-preserves-all-other-cells
 (let* ((dst (ts-matrix-div-bank pc)) (at (* 8 row)) (start (ts-mp-state-at at pins prior))
        (after (ts-mp-state-at (* 8 (1+ row)) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe after)
        (if (and (equal bank dst) (equal probe row)) 0 (ts-fr-word bank probe start)))))
 :hints (("Goal" :use (ts-qdata-banks (:instance ts-qdata-checked-samples (col 0)) (:instance ts-qdata-short-slot (mac nil) (col 0))
      (:instance ts-qs-query-key-and-value-initializers-and-clippers-store-the-program-result
       (pc (- pc 2)) (col 0) (pins (nthcdr (* 8 row) pins)) (prior (ts-mp-state-at (* 8 row) pins prior))))
   :in-theory (union-theories '(ts-qdata-entry-p ts-qdata-samples ts-qdata-short-start ts-qdata-short-site ts-qs-operand ts-qs-result
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::commutativity-of-+ ts-qdata-next-clear (:e unsigned-byte-p) (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-qdata-other-cell
 (let* ((at (ts-qdata-mac-start pc row col)) (start (ts-mp-state-at at pins prior))
        (after (ts-mp-state-at (ts-qdata-mac-start pc row (1+ col)) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (unsigned-byte-p 6 col)
       (or (not (equal bank (ts-matrix-div-bank pc))) (not (equal row probe)))
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe after) (ts-fr-word bank probe start))))
 :hints (("Goal" :use (ts-qdata-banks ts-qdata-checked-samples (:instance ts-qdata-short-slot (mac t))
      (:instance ts-qm-nine-projection-instructions-update-only-one-row-on-the-eighth-edge
       (pc (1- pc)) (pins (nthcdr (ts-qdata-mac-start pc row col) pins)) (prior (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))))
   :in-theory (union-theories '(ts-qdata-entry-p ts-qdata-samples ts-qdata-short-start ts-qdata-short-site ts-qdata-next-column
       ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::commutativity-of-+ (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qdata-earlier-column
 (implies (and (posp col) (<= col 64)) (and (unsigned-byte-p 6 (1- col)) (natp (1- col)) (<= (1- col) 64) (equal (1+ (1- col)) col)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-qdata-other-query-key-and-value-cells-retain-their-starting-contents-through-a-dot
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (natp col) (<= col 64)
       (or (not (equal bank (ts-matrix-div-bank pc))) (not (equal row probe)))
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))
           (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc row 0) pins prior))))
 :hints (("Goal" :induct (ts-qdata-count col) :in-theory (union-theories '((:induction ts-qdata-count) zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-qdata-earlier-column (:instance ts-qdata-other-cell (col (1- col))))
       :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(zp natp) (theory 'minimal-theory)))))
