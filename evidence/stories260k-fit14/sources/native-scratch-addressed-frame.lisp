; Independently decode every routed macro lane and every visible result bit.
; A selected in-range address receives that word; every other logical row
; retains its original value, including four-valued RAM from power-up.
(in-package "SV")

(include-book "native-scratch-port-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-vector-look-through-plane-truncation
 (implies (and (natp cap) (natp addr) (< addr cap))
  (equal (s14-scratch-vector-bit cap addr plane)
         (4vec (logbit addr (4vec->upper plane)) (logbit addr (4vec->lower plane)))))
 :hints (("Goal" :in-theory (enable s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                    4vec-concat 2vec-p 2vec->val logbit bitops::logbitp-of-loghead-split)
                :do-not-induct t))))

(local (defthm s14-scratch-vector-low-bit (equal (loghead 1 x) (acl2::bool->bit (logbitp 0 x)))
 :hints (("Goal" :use ((:instance bitops::loghead-1-of-logtail (n 0))) :in-theory (enable logbit)))))

(local (defthmd s14-scratch-vector-one-physical-bit-after-writing-or-framing
 (implies (and (natp cap) (and (natp addr) (< addr cap)) (and (natp write) (< write cap)))
  (equal (s14-scratch-vector-bit cap addr (if enabled (4vec-part-install write 1 old di) old))
   (if (and enabled (equal addr write)) (4vec-concat 1 di 0) (s14-scratch-vector-bit cap addr old))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-vector-look-through-plane-truncation 4vec-concat 4vec-part-install
                                    4vec-rsh 4vec-shift-core 4vec-zero-ext 2vec-p 2vec->val logbit
        bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                                  (s14-scratch-vector-bit (acl2::tau-system)))
                :do-not-induct t))))

(local (defthmd s14-scratch-vector-bound-ram-bit
 (implies (and (natp cap) (natp addr) (< addr cap))
  (equal (s14-scratch-vector-bit cap addr (4vec-concat cap old 0)) (s14-scratch-vector-bit cap addr old)))
 :hints (("Goal" :in-theory (e/d (s14-scratch-vector-look-through-plane-truncation 4vec-concat logbit
                   bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split) (s14-scratch-vector-bit))))))

(local (defthm s14-scratch-bank-size-positive
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*))) (implies r (and (natp (cadddr r)) (posp (caddr r)))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e natp) (:e posp))
                          (theory 'minimal-theory))))))

(local (defthmd s14-scratch-runtime-cell-limit-natp (natp (s14-native-scratch-cell-limit w))
 :hints (("Goal" :in-theory (enable s14-native-scratch-cell-limit)))))

(local (defthmd s14-scratch-replay-of-extracted-lanes
 (equal (s14-scratch-replay-lane-values n w base (s14-scratch-ordered-lane-values n w lanes env) old)
        (s14-scratch-applied-write-values n w base lanes old env))
 :hints (("Goal" :induct (s14-scratch-applied-write-values n w base lanes old env)
 :in-theory (e/d (s14-scratch-ordered-lane-values s14-scratch-replay-lane-values s14-scratch-applied-write-values)
  (s14-scratch-lane-offset s14-scratch-address-plus-offset svex-eval 4vec-part-install))))))

(defun s14-scratch-block-widthp (w) (or (equal w 16) (equal w 32)))

(defun s14-scratch-logical-rowp (w row)
 (and (natp row) (case w (4 (< row 16)) (16 (< row 1024)) (32 (< row 512)) (otherwise nil))))

(defun s14-scratch-row-base (w row) (if (equal w 4) row (* w row)))

(defun s14-scratch-word-address (w row off) (+ (s14-scratch-row-base w row) (if (equal w 4) 0 off)))

(local (defthmd s14-scratch-supported-row-arithmetic
 (implies (and (s14-scratch-logical-rowp w row) (natp off) (< off w))
  (and (natp (s14-scratch-word-address w row off))
       (< (s14-scratch-word-address w row off) (s14-native-scratch-cell-limit w))
       (unsigned-byte-p 32 (s14-scratch-word-address w row off))))
 :hints (("Goal" :in-theory (enable s14-scratch-logical-rowp s14-scratch-row-base s14-scratch-word-address s14-native-scratch-cell-limit unsigned-byte-p)))))

(local (defthmd s14-scratch-numeric-index-exact
 (implies (and (natp base) (natp off) (unsigned-byte-p 32 (+ base off)))
  (equal (s14-scratch-address-plus-offset base off) (+ base off)))
 :hints (("Goal" :in-theory (enable s14-scratch-address-plus-offset 4vec-concat 4vec-plus 4vec-p 2vec-p 2vec->val)))))

(local (defthmd s14-scratch-row-index-exact
 (implies (and (s14-scratch-logical-rowp w row) (natp off) (< off w))
  (equal (s14-scratch-address-plus-offset (s14-scratch-row-base w row) (if (equal w 4) 0 off))
         (s14-scratch-word-address w row off)))
 :hints (("Goal" :use (s14-scratch-supported-row-arithmetic
    (:instance s14-scratch-numeric-index-exact (base (s14-scratch-row-base w row)) (off (if (equal w 4) 0 off))))
    :in-theory (e/d (s14-scratch-logical-rowp s14-scratch-row-base s14-scratch-word-address)
                     (s14-scratch-address-plus-offset unsigned-byte-p)) :do-not-induct t))))

(local (defthmd s14-scratch-block-address-separates-all-rows-and-bits
 (implies (and (s14-scratch-block-widthp w) (s14-scratch-logical-rowp w slot) (s14-scratch-logical-rowp w probe)
               (natp p) (< p w) (natp q) (< q w))
  (equal (equal (s14-scratch-word-address w slot p) (s14-scratch-word-address w probe q))
         (and (equal probe slot) (equal p q))))
 :hints (("Goal" :cases ((< probe slot) (< slot probe))
 :in-theory (enable s14-scratch-word-address s14-scratch-block-widthp s14-scratch-logical-rowp s14-scratch-row-base)))))

(defun s14-scratch-lane-validp (n w)
 (if (zp n) t (and (natp (s14-scratch-lane-offset w n)) (< (s14-scratch-lane-offset w n) w)
                    (s14-scratch-lane-validp (1- n) w))))

(defun s14-scratch-contains-offset (n w off)
 (if (zp n) nil (or (equal off (s14-scratch-lane-offset w n)) (s14-scratch-contains-offset (1- n) w off))))

(defun s14-scratch-contains-each-offset (k n w)
 (if (zp k) t (and (s14-scratch-contains-offset n w (1- k)) (s14-scratch-contains-each-offset (1- k) n w))))

(local (defthmd s14-scratch-contains-any-enumerated-offset
 (implies (and (s14-scratch-contains-each-offset k n w) (natp off) (natp k) (< off k))
  (s14-scratch-contains-offset n w off))
 :hints (("Goal" :induct (s14-scratch-contains-each-offset k n w)
   :in-theory (e/d (s14-scratch-contains-each-offset) (s14-scratch-contains-offset))))))

(local (defthmd s14-scratch-actual-two-block-widths-visit-all-lanes
 (implies (and (s14-scratch-block-widthp w) (natp off) (< off w))
    (and (s14-scratch-lane-validp w w) (s14-scratch-contains-offset w w off)))
 :hints (("Goal" :use ((:instance s14-scratch-contains-any-enumerated-offset (k w) (n w)))
    :in-theory (union-theories '(s14-scratch-block-widthp (:e natp) (:e equal)
                (:e s14-scratch-lane-validp) (:e s14-scratch-contains-each-offset))
               (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-selected-block-addresses-are-in-native-vector
 (implies (and (s14-scratch-block-widthp w) (s14-scratch-logical-rowp w slot) (s14-scratch-lane-validp n w))
  (s14-scratch-lanes-in-bounds n w (s14-scratch-row-base w slot) (s14-native-scratch-cell-limit w)))
 :hints (("Goal" :induct (s14-scratch-lane-validp n w)
 :in-theory (e/d (s14-scratch-lanes-in-bounds s14-scratch-lane-validp s14-scratch-block-widthp)
    (s14-scratch-row-base s14-scratch-lane-offset s14-scratch-logical-rowp s14-scratch-address-plus-offset s14-native-scratch-cell-limit)))
 ("Subgoal *1/2" :use ((:instance s14-scratch-supported-row-arithmetic (off (s14-scratch-lane-offset w n)) (row slot))
  (:instance s14-scratch-row-index-exact (off (s14-scratch-lane-offset w n)) (row slot)))))))

(local (defthmd s14-scratch-at-winning-lane
 (implies (and (s14-scratch-block-widthp w) (s14-scratch-logical-rowp w slot) (s14-scratch-logical-rowp w probe)
          (natp off) (< off w) (s14-scratch-lane-validp n w))
  (equal (s14-scratch-lane-value-at n w (s14-scratch-row-base w slot)
             (s14-scratch-word-address w probe off) lanes held env)
       (if (and (equal probe slot) (s14-scratch-contains-offset n w off))
           (4vec-concat 1 (svex-eval (nth off lanes) env) 0) held)))
 :hints (("Goal" :induct (s14-scratch-lane-validp n w)
 :in-theory (e/d (s14-scratch-lane-value-at s14-scratch-lane-validp s14-scratch-contains-offset)
   (s14-scratch-block-widthp s14-scratch-logical-rowp s14-scratch-row-base s14-scratch-word-address
    s14-scratch-address-plus-offset s14-scratch-lane-offset 4vec-concat svex-eval)))
  ("Subgoal *1/2" :use ((:instance s14-scratch-block-address-separates-all-rows-and-bits
       (p (s14-scratch-lane-offset w n)) (q off))
    (:instance s14-scratch-row-index-exact (row slot) (off (s14-scratch-lane-offset w n))))
      :in-theory (e/d (s14-scratch-lane-value-at s14-scratch-lane-validp s14-scratch-contains-offset s14-scratch-block-widthp)
    (s14-scratch-logical-rowp s14-scratch-row-base s14-scratch-word-address s14-scratch-address-plus-offset
     s14-scratch-lane-offset 4vec-concat svex-eval))))))

(defthmd s14-any-native-block-write-changes-only-its-own-address-at-every-lane
 (let ((cap (s14-native-scratch-cell-limit w)) (idx (s14-scratch-word-address w probe off)))
 (implies (and (s14-scratch-block-widthp w) (s14-scratch-logical-rowp w slot) (s14-scratch-logical-rowp w probe)
          (natp off) (< off w))
  (equal (s14-scratch-vector-bit cap idx (s14-scratch-applied-write-values w w (s14-scratch-row-base w slot) lanes raw env))
     (if (equal probe slot) (4vec-concat 1 (svex-eval (nth off lanes) env) 0) (s14-scratch-vector-bit cap idx raw)))))
 :hints (("Goal" :use (s14-scratch-actual-two-block-widths-visit-all-lanes
   (:instance s14-scratch-selected-block-addresses-are-in-native-vector (n w))
   (:instance s14-scratch-supported-row-arithmetic (row probe))
   (:instance s14-scratch-at-winning-lane (n w)
     (held (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) (s14-scratch-word-address w probe off) raw)))
   (:instance s14-reading-a-physical-scratch-update-changes-only-the-written-lanes
    (n w) (old raw) (cap (s14-native-scratch-cell-limit w)) (base (s14-scratch-row-base w slot))
    (probe (s14-scratch-word-address w probe off))))
 :in-theory (union-theories '(s14-scratch-runtime-cell-limit-natp) (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-scratch-fourvalue-write-control
 (implies (bitp ce) (equal (4vec-?* ce a b) (if (equal ce 1) (4vec-fix a) (4vec-fix b))))
 :hints (("Goal" :in-theory (enable bitp 4vec-?* 3vec-?*)))))

(local (defthmd s14-scratch-plane-preserves-vector-equal
 (equal (s14-scratch-vector-bit cap addr (4vec-fix raw)) (s14-scratch-vector-bit cap addr raw))
 :hints (("Goal" :in-theory (enable s14-scratch-vector-bit)))))

(local (defthmd s14-scratch-plane-selected-write-zero
 (implies (and (equal (car command) 0) (natp addr) (< addr (s14-native-scratch-cell-limit w)))
 (equal (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) addr (s14-scratch-state-after-port w command old))
        (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) addr old)))
 :hints (("Goal" :use ((:instance s14-scratch-vector-bound-ram-bit
       (cap (s14-native-scratch-cell-limit w)) (old (4vec-fix old))))
   :in-theory (union-theories '(s14-scratch-state-after-port s14-scratch-fourvalue-write-control
    s14-scratch-runtime-cell-limit-natp s14-scratch-plane-preserves-vector-equal (:e bitp) (:e equal))
      (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-plane-selected-write-one
 (implies (and (equal (car command) 1) (natp addr) (< addr (s14-native-scratch-cell-limit w)))
 (equal (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) addr (s14-scratch-state-after-port w command old))
        (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) addr
         (if (equal w 4) (4vec-part-install (cadr command) 1 old (car (caddr command)))
             (s14-scratch-replay-lane-values w w (cadr command) (caddr command) old)))))
 :hints (("Goal" :use ((:instance s14-scratch-vector-bound-ram-bit (cap (s14-native-scratch-cell-limit w))
       (old (4vec-fix (if (equal w 4) (4vec-part-install (cadr command) 1 old (car (caddr command)))
             (s14-scratch-replay-lane-values w w (cadr command) (caddr command) old))))))
   :in-theory (union-theories '(s14-scratch-state-after-port s14-scratch-fourvalue-write-control
    s14-scratch-runtime-cell-limit-natp s14-scratch-plane-preserves-vector-equal (:e bitp) (:e equal))
      (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-probe-cell-bit (bank cell w plane off row physical)
 (s14-scratch-vector-bit (s14-native-scratch-cell-limit w) (s14-scratch-word-address w row off)
                        (s14-scratch-memory-register bank cell w plane physical)))

(defun s14-scratch-cell-data-bit (bank cell w off prior rx)
 (4vec-concat 1 (svex-eval (nth off (s14-scratch-cell-lanes bank w cell nil)) (s14-public-native-base 1 rx prior)) 0))

(local (defthmd s14-scratch-four-wide-row-canonical
 (implies (s14-scratch-logical-rowp 4 row)
  (and (natp row) (< row 16) (equal (s14-scratch-word-address 4 row off) row)
       (equal (s14-scratch-row-base 4 row) row)))
 :hints (("Goal" :in-theory (enable s14-scratch-word-address s14-scratch-row-base s14-scratch-logical-rowp)))))

(local (defthmd s14-scratch-all-valid-block-or-plane
 (implies (s14-scratch-logical-rowp w row) (or (equal w 4) (s14-scratch-block-widthp w)))
 :hints (("Goal" :in-theory (enable s14-scratch-logical-rowp s14-scratch-block-widthp)))))

(defthmd s14-raw-fitted-scratch-probe-changes-only-at-its-own-selected-address
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (enable (s14-scratch-write-physical-enable bank prior rx))
        (wa (s14-scratch-write-physical-address bank w prior rx)))
 (implies (and (bitp rx) (s14-scratch-layout-cell-ok bank cell plane)
          (s14-scratch-logical-rowp w probe) (natp off) (< off w) (or (not (equal w 4)) (equal off plane))
          (bitp enable) (or (equal enable 0) (and (s14-scratch-logical-rowp w slot) (equal wa (s14-scratch-row-base w slot)))))
  (equal (s14-scratch-probe-cell-bit bank cell w plane off probe (s14-public-native-high prior 1 rx))
     (if (and (equal enable 1) (equal probe slot)) (s14-scratch-cell-data-bit bank cell w off prior rx)
                       (s14-scratch-probe-cell-bit bank cell w plane off probe prior)))))
 :hints (("Goal" :cases ((equal (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) 4))
  :use (s14-every-fitted-scratch-memory-vector-executes-its-sampled-native-port
   (:instance s14-scratch-supported-row-arithmetic (row probe) (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   (:instance s14-scratch-all-valid-block-or-plane (row probe) (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   (:instance s14-scratch-plane-selected-write-zero (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
    (addr (s14-scratch-word-address (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) probe off))
    (command (s14-scratch-cell-write-inputs bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior rx))
    (old (s14-scratch-memory-register bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior)))
   (:instance s14-scratch-plane-selected-write-one (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
    (addr (s14-scratch-word-address (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) probe off))
    (command (s14-scratch-cell-write-inputs bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior rx))
    (old (s14-scratch-memory-register bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior)))
   (:instance s14-scratch-vector-one-physical-bit-after-writing-or-framing
      (cap 16) (addr probe) (write slot) (enabled t)
      (old (s14-scratch-memory-register bank cell 4 plane prior))
      (di (svex-eval (nth off (s14-scratch-cell-lanes bank 4 cell nil)) (s14-public-native-base 1 rx prior))))
   (:instance s14-any-native-block-write-changes-only-its-own-address-at-every-lane
       (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
       (lanes (s14-scratch-cell-lanes bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) cell nil))
       (env (s14-public-native-base 1 rx prior))
       (raw (s14-scratch-memory-register bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior))))
 :in-theory (union-theories '(s14-scratch-probe-cell-bit s14-scratch-cell-data-bit s14-scratch-cell-write-inputs
   s14-scratch-replay-of-extracted-lanes s14-scratch-four-wide-row-canonical bitp (:e natp) (:e <) (:e equal)
   (:e s14-native-scratch-cell-limit) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-two-counters (n k)
 (if (or (zp n) (zp k)) t (s14-scratch-two-counters (1- n) (1- k))))

(local (defthmd s14-scratch-block-lane-is-the-original-labelled-pin
 (implies (and (not (eql width 4)) (natp n) (natp k) (< k n))
  (equal (nth k (s14-native-scratch-ordered-di bank cell width plane n nil))
         (s14-native-scratch-direct-data bank (+ (* width cell) (- width n) k))))
 :hints (("Goal" :induct (s14-scratch-two-counters n k)
   :expand ((s14-native-scratch-ordered-di bank cell width plane n nil))
   :in-theory (e/d (s14-scratch-two-counters s14-native-scratch-ordered-di nth)
    (s14-native-scratch-cell-reg s14-native-scratch-form s14-native-scratch-write-parts s14-native-scratch-part-find
     s14-native-scratch-direct-data))))))

(local (defthmd s14-scratch-plane-lane-is-the-original-labelled-pin
 (implies (and (natp p) (< p 4))
  (equal (nth p (s14-scratch-cell-lanes bank 4 cell nil)) (s14-native-scratch-direct-data bank (+ (* 4 cell) p))))
 :hints (("Goal" :cases ((equal p 0) (equal p 1) (equal p 2) (equal p 3))
 :in-theory (e/d (s14-scratch-cell-lanes s14-native-scratch-ordered-di nth)
    (s14-native-scratch-cell-reg s14-native-scratch-form s14-native-scratch-write-parts s14-native-scratch-part-find
     s14-native-scratch-direct-data)) :do-not-induct t))))

(local (defthmd s14-scratch-direct-pin-of-every-cell
 (implies (and (natp w) (natp off) (< off w))
   (equal (nth off (s14-scratch-cell-lanes bank w cell nil)) (s14-native-scratch-direct-data bank (+ (* w cell) off))))
 :hints (("Goal" :use ((:instance s14-scratch-block-lane-is-the-original-labelled-pin
        (width w) (n w) (k off) (plane 0)) (:instance s14-scratch-plane-lane-is-the-original-labelled-pin (p off)))
    :in-theory (e/d (s14-scratch-cell-lanes) (s14-native-scratch-ordered-di s14-native-scratch-direct-data)) :do-not-induct t))))

(defun s14-scratch-bank-cell-index (w bit) (floor (nfix bit) w))

(defun s14-scratch-bank-plane-index (w bit) (if (eql w 4) (mod bit 4) 0))

(defun s14-scratch-bank-bit-index (w bit) (mod bit w))

(defun s14-scratch-logical-data-bit (bank bit prior rx)
 (4vec-concat 1 (svex-eval (s14-native-scratch-direct-data bank bit) (s14-public-native-base 1 rx prior)) 0))

(defun s14-scratch-visible-index-binding (bank w bit)
 (let ((cell (s14-scratch-bank-cell-index w bit)) (plane (s14-scratch-bank-plane-index w bit))
       (off (s14-scratch-bank-bit-index w bit)))
 (and (s14-scratch-layout-cell-ok bank cell plane) (natp off) (< off w) (or (not (eql w 4)) (equal plane off))
  (natp w) (equal (+ (* w cell) off) bit))))

(defun s14-scratch-visible-index-bindings (bank w n)
 (if (zp n) t
  (and (s14-scratch-visible-index-binding bank w (1- n)) (s14-scratch-visible-index-bindings bank w (1- n)))))

(defun s14-scratch-visible-index-table (rows)
 (if (endp rows) t (and (s14-scratch-visible-index-bindings (caar rows) (caddar rows) (cadddr (car rows)))
                         (s14-scratch-visible-index-table (cdr rows)))))

(assert-event (s14-scratch-visible-index-table acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-bound-visible-bit
 (implies (and (natp bit) (natp n) (< bit n) (s14-scratch-visible-index-bindings bank w n))
          (s14-scratch-visible-index-binding bank w bit))
 :hints (("Goal" :induct (s14-scratch-visible-index-bindings bank w n)
   :in-theory (e/d (s14-scratch-visible-index-bindings) (s14-scratch-visible-index-binding))))))

(local (defthmd s14-scratch-bound-visible-bank
 (let ((r (assoc-eq bank rows))) (implies (and (s14-scratch-visible-index-table rows) r)
   (s14-scratch-visible-index-bindings bank (caddr r) (cadddr r))))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-visible-index-table assoc-equal)
  (s14-scratch-visible-index-bindings))))))

(local (defthmd s14-scratch-qualified-physical-data-lane
 (let ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
 (implies (s14-scratch-visible-bitp bank bit) (s14-scratch-visible-index-binding bank w bit)))
 :hints (("Goal" :use ((:instance s14-scratch-bound-visible-bank (rows acl2::*s14-scratch-layout*))
      (:instance s14-scratch-bound-visible-bit (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
                 (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
   :in-theory (union-theories '(s14-scratch-visible-bitp s14-scratch-bank-size-positive (:e s14-scratch-visible-index-table))
                (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-probe-cell-is-the-visible-bit
 (let ((c (s14-scratch-bank-cell-index w bit)) (p (s14-scratch-bank-plane-index w bit)) (off (s14-scratch-bank-bit-index w bit)))
  (implies (and (s14-scratch-logical-rowp w row) (s14-scratch-visible-index-binding bank w bit))
   (equal (s14-scratch-visible-stored-bit bank w bit (s14-scratch-row-base w row) physical)
          (s14-scratch-probe-cell-bit bank c w p off row physical))))
 :hints (("Goal" :use ((:instance s14-scratch-row-index-exact (off (s14-scratch-bank-bit-index w bit))))
  :in-theory (union-theories '(s14-scratch-visible-stored-bit s14-scratch-selected-old-memory-bit
     s14-scratch-probe-cell-bit s14-scratch-vector-bit s14-scratch-visible-index-binding s14-scratch-bank-cell-index
     s14-scratch-bank-plane-index s14-scratch-bank-bit-index) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-native-scratch-stores-one-named-result-bit-and-frames-every-other-row
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (en (s14-scratch-write-physical-enable bank prior rx))
        (wa (s14-scratch-write-physical-address bank w prior rx)) (base (s14-scratch-row-base w probe)))
 (implies (and (s14-scratch-visible-bitp bank bit) (bitp rx) (s14-scratch-logical-rowp w probe) (bitp en)
   (or (equal en 0) (and (s14-scratch-logical-rowp w slot) (equal wa (s14-scratch-row-base w slot)))))
  (equal (s14-scratch-visible-stored-bit bank w bit base (s14-public-native-high prior 1 rx))
   (if (and (equal en 1) (equal probe slot)) (s14-scratch-logical-data-bit bank bit prior rx)
      (s14-scratch-visible-stored-bit bank w bit base prior)))))
 :hints (("Goal" :use (s14-scratch-qualified-physical-data-lane
     (:instance s14-scratch-direct-pin-of-every-cell (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
       (cell (s14-scratch-bank-cell-index (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))
       (off (s14-scratch-bank-bit-index (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit)))
     (:instance s14-scratch-probe-cell-is-the-visible-bit (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (row probe) (physical prior))
     (:instance s14-scratch-probe-cell-is-the-visible-bit (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (row probe)
       (physical (s14-public-native-high prior 1 rx)))
     (:instance s14-raw-fitted-scratch-probe-changes-only-at-its-own-selected-address
       (cell (s14-scratch-bank-cell-index (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))
       (plane (s14-scratch-bank-plane-index (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))
       (off (s14-scratch-bank-bit-index (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))))
   :in-theory (union-theories '(s14-scratch-visible-index-binding s14-scratch-logical-data-bit s14-scratch-cell-data-bit hons-equal (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-logical-write-word (bank n prior rx)
 (if (zp n) 0 (let ((i (1- n))) (4vec-concat i (s14-scratch-logical-write-word bank i prior rx)
                                             (s14-scratch-logical-data-bit bank i prior rx)))))

(local (defthmd s14-scratch-every-written-visible-bit-lifts-to-a-full-word
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr r)) (en (s14-scratch-write-physical-enable bank prior rx))
        (wa (s14-scratch-write-physical-address bank w prior rx)) (base (s14-scratch-row-base w probe)))
 (implies (and r (natp n) (<= n (cadddr r)) (bitp rx) (s14-scratch-logical-rowp w probe) (bitp en)
   (or (equal en 0) (and (s14-scratch-logical-rowp w slot) (equal wa (s14-scratch-row-base w slot)))))
  (equal (s14-scratch-visible-word bank w n t base (s14-public-native-high prior 1 rx))
   (if (and (equal en 1) (equal probe slot)) (s14-scratch-logical-write-word bank n prior rx)
      (s14-scratch-visible-word bank w n t base prior)))))
 :hints (("Goal" :induct (s14-scratch-logical-write-word bank n prior rx)
      :in-theory (e/d (s14-scratch-visible-word s14-scratch-logical-write-word s14-scratch-visible-bitp)
  (s14-scratch-visible-stored-bit s14-scratch-registered-output-bit s14-scratch-logical-data-bit
    s14-scratch-logical-rowp s14-scratch-write-physical-enable s14-scratch-write-physical-address s14-scratch-row-base
    s14-public-native-high 4vec-concat)))
   ("Subgoal *1/2" :use ((:instance s14-native-scratch-stores-one-named-result-bit-and-frames-every-other-row (bit (1- n))))))))

(defthmd s14-all-fourteen-native-scratch-memories-write-the-selected-word-and-preserve-every-other-row
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr r)) (n (cadddr r)) (en (s14-scratch-write-physical-enable bank prior rx))
        (wa (s14-scratch-write-physical-address bank w prior rx)) (base (s14-scratch-row-base w probe)))
 (implies (and r (bitp rx) (s14-scratch-logical-rowp w probe) (bitp en)
   (or (equal en 0) (and (s14-scratch-logical-rowp w slot) (equal wa (s14-scratch-row-base w slot)))))
  (equal (s14-scratch-visible-word bank w n t base (s14-public-native-high prior 1 rx))
   (if (and (equal en 1) (equal probe slot)) (s14-scratch-logical-write-word bank n prior rx)
      (s14-scratch-visible-word bank w n t base prior)))))
 :hints (("Goal" :use ((:instance s14-scratch-every-written-visible-bit-lifts-to-a-full-word (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
 :in-theory (union-theories '(s14-scratch-bank-size-positive) (theory 'minimal-theory)) :do-not-induct t)))
