(in-package "SV")
(include-book "source-scratch-memory" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Prove old-data reads and disjoint-word preservation for arbitrary X/Z
; data, even if an accessed word has never been initialized. Address bounds
; are needed only for ports whose enables are asserted.

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthmd s260-read-under-high-extension
  (implies (and (natp offset) (natp width) (natp bits) (<= (+ offset width) bits))
    (equal (4vec-part-select offset width (4vec-concat bits mem high)) (4vec-part-select offset width mem)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 4vec->upper 4vec->lower natp))
          (bitops::logbitp-reasoning :prune-examples nil)))
(defthmd s260-word-below-or-above-write
  (implies (and (natp offset) (natp write-offset) (natp width)
                (or (<= (+ offset width) write-offset) (<= (+ write-offset width) offset)))
    (equal (4vec-part-select offset width (4vec-part-install write-offset width mem data))
           (4vec-part-select offset width mem)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-part-install 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 4vec->upper 4vec->lower natp))
          (bitops::logbitp-reasoning :prune-examples nil)))
(defthmd s260-word-at-write
  (implies (and (natp offset) (natp width))
    (equal (4vec-part-select offset width (4vec-part-install offset width mem data)) (4vec-zero-ext width data)))
  :hints (("Goal" :use ((:instance 4vec-part-select-of-install (lsb offset) (in mem) (val data)))
           :in-theory (enable 2vec-p 2vec->val 4vec->upper 4vec->lower natp))))
(defthmd s260-crop-is-zero-extension
  (implies (natp width) (equal (4vec-concat width x 0) (4vec-zero-ext width x)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-zero-ext 2vec-p 2vec->val natp 4vec->upper 4vec->lower))))
(defthmd s260-two-state-enable
  (implies (bitp bit)
     (equal (4vec-?* (4vec-concat 1 bit 0) then else) (if (equal bit 1) (4vec-fix then) (4vec-fix else))))
  :hints (("Goal" :cases ((equal bit 1)) :in-theory (enable bitp 4vec-?* 3vec-?* 3vec-fix))))
(defthmd s260-ordinary-word-offset
  (implies (and (posp width) (posp depth) (natp abits) (unsigned-byte-p abits address))
    (equal (s260-array-offset width depth abits address) (* width (- (1- depth) address))))
  :hints (("Goal" :in-theory (enable s260-array-offset s260-array-address 4vec-concat 4vec-minus 4vec-times 4vec-p-when-integerp 4vec->upper 4vec->lower posp natp 2vec-p 2vec->val))))
(defund s260-memory-word (width depth pos mem)
  (4vec-part-select (* width (- (1- depth) pos)) width mem))
(defthm s260-array-layout-arithmetic
  (implies (and (posp w) (posp depth) (natp i) (< i depth) (natp j) (< j depth))
    (let ((a (* w (- (1- depth) i))) (b (* w (- (1- depth) j))))
      (and (natp a) (natp b) (natp (* w depth)) (<= (+ a w) (* w depth))
           (implies (< i j) (<= (+ b w) a))
           (implies (< j i) (<= (+ a w) b)))))
  :hints (("Goal" :nonlinearp t :in-theory (enable natp posp))) :rule-classes nil)
(defthmd s260-array-write-same-or-different
  (implies (and (posp w) (posp depth) (natp i) (< i depth) (natp j) (< j depth))
    (equal (s260-memory-word w depth i (4vec-part-install (* w (- (1- depth) j)) w mem data))
           (if (equal i j) (4vec-zero-ext w data) (s260-memory-word w depth i mem))))
  :hints (("Goal" :cases ((equal i j) (< i j)) :use (s260-array-layout-arithmetic)
           :in-theory (e/d (s260-memory-word s260-word-below-or-above-write s260-word-at-write posp natp)
                           (4vec-part-install 4vec-part-select 4vec-zero-ext)))))
(defthmd s260-array-word-with-high-extension
  (implies (and (posp w) (posp depth) (natp i) (< i depth))
    (equal (s260-memory-word w depth i (4vec-concat (* w depth) mem high)) (s260-memory-word w depth i mem)))
  :hints (("Goal" :use ((:instance s260-array-layout-arithmetic (j i))
                         (:instance s260-read-under-high-extension (offset (* w (- (1- depth) i)))
                            (width w) (bits (* w depth))))
           :in-theory (e/d (s260-memory-word posp natp) (4vec-concat 4vec-part-select)))))
(defthmd s260-part-select-already-width
  (implies (and (natp off) (natp w))
           (equal (4vec-concat w (4vec-part-select off w m) 0) (4vec-part-select off w m)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                     2vec-p 2vec->val natp 4vec->upper 4vec->lower))
          (bitops::logbitp-reasoning :prune-examples nil)))
(defthmd s260-choice-constant
  (and (equal (4vec-?* 0 a b) (4vec-fix b)) (equal (4vec-?* 1 a b) (4vec-fix a)))
  :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 3vec-fix))))
(defthmd s260-array-store-form
  (implies (and (posp w) (posp depth) (natp abits) (bitp we)
                (implies (equal we 1) (unsigned-byte-p abits wa)))
    (equal (car (s260-array-transition w depth abits m q re ra we wa d))
           (4vec-concat (* w depth) (if (equal we 1) (4vec-part-install (* w (- (1- depth) wa)) w m d) m) 0)))
  :hints (("Goal" :cases ((equal we 1)) :in-theory (e/d (s260-array-transition s260-choice-constant
                             s260-ordinary-word-offset bitp natp posp) (4vec-concat 4vec-part-install 4vec-?* s260-array-offset unsigned-byte-p))
           :do-not-induct t)))
(defthmd s260-array-read-form
  (implies (and (posp w) (posp depth) (natp abits) (bitp re)
                (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth))))
    (equal (cadr (s260-array-transition w depth abits m q re ra we wa d))
           (if (equal re 1) (s260-memory-word w depth ra m) (4vec-zero-ext w q))))
  :hints (("Goal" :cases ((equal re 1))
           :use ((:instance s260-array-layout-arithmetic (i ra) (j ra))
                 (:instance s260-read-under-high-extension (offset (* w (- (1- depth) ra))) (width w)
                   (bits (* w depth)) (mem m) (high (4vec-x)))
                 (:instance s260-part-select-already-width (off (* w (- (1- depth) ra))))
                 (:instance s260-crop-is-zero-extension (width w) (x q)))
           :in-theory (e/d (s260-array-transition s260-memory-word s260-choice-constant s260-ordinary-word-offset
                             bitp natp posp) (4vec-concat 4vec-part-install 4vec-part-select 4vec-?* s260-array-offset 4vec-zero-ext unsigned-byte-p))
           :do-not-induct t)))
(defthm s260-array-binary-read-write-and-frame
  (implies (and (posp w) (posp depth) (natp abits) (bitp re) (bitp we) (natp probe) (< probe depth)
                (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
                (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
    (let ((next (s260-array-transition w depth abits m q re ra we wa d)))
      (and (equal (s260-memory-word w depth probe (car next))
                  (if (and (equal we 1) (equal probe wa)) (4vec-zero-ext w d) (s260-memory-word w depth probe m)))
           (equal (cadr next) (if (equal re 1) (s260-memory-word w depth ra m) (4vec-zero-ext w q))))))
  :hints (("Goal" :cases ((equal we 1)) :use (s260-array-store-form s260-array-read-form
               (:instance s260-array-word-with-high-extension (mem m) (high 0) (i probe))
               (:instance s260-array-word-with-high-extension (mem (4vec-part-install (* w (- (1- depth) wa)) w m d)) (high 0) (i probe))
               (:instance s260-array-write-same-or-different (i probe) (j wa) (mem m) (data d)))
           :in-theory (union-theories '(natp unsigned-byte-p integer-range-p) (theory 'minimal-theory)) :do-not-induct t))
  :rule-classes nil)

(defthmd s260-approved-scratch-geometry
  (implies (member-equal row *s260-local-arrays*)
    (and (posp (cadr row)) (posp (caddr row)) (natp (cadddr row))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e posp) (:e natp)) (theory 'minimal-theory)))))
(defthm s260-observed-array-word-inference
  (b* (((list q re ra we wa d) ports) (before (4vec-concat (* (nfix w) (nfix depth)) memory 0)))
    (implies (and (equal (list after result) (s260-evaluate-array-inputs w depth abits (cons before ports)))
                  (posp w) (posp depth) (natp abits) (bitp re) (bitp we) (natp probe) (< probe depth)
                  (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
                  (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
       (and (equal (s260-memory-word w depth probe after)
                   (if (and (equal we 1) (equal probe wa)) (4vec-zero-ext w d) (s260-memory-word w depth probe memory)))
            (equal result (if (equal re 1) (s260-memory-word w depth ra memory) (4vec-zero-ext w q))))))
  :hints (("Goal" :use ((:instance s260-array-binary-read-write-and-frame (m (4vec-concat (* (nfix w) (nfix depth)) memory 0))
                         (q (car ports)) (re (cadr ports)) (ra (caddr ports)) (we (cadddr ports)) (wa (car (cddddr ports))) (d (cadr (cddddr ports))))
                        (:instance s260-array-word-with-high-extension (i probe) (mem memory) (high 0))
                        (:instance s260-array-word-with-high-extension (i (caddr ports)) (mem memory) (high 0)))
           :in-theory (union-theories '(s260-evaluate-array-inputs s260-equal-conses posp natp nfix
                               car-cons cdr-cons unsigned-byte-p integer-range-p) (theory 'minimal-theory))))
  :rule-classes nil)
(defthm stories260k-rtl-scratch-reads-the-old-word-and-writes-only-the-selected-word
  (b* (((list name w depth abits) row) (key (s260-array-memory-key name))
       (edge (s260-service-rise prior pins fixed)) (pre (mv-nth 1 edge))
       ((list q re ra we wa data) (s260-port-values (s260-array-port-paths name) pre))
       (previous (svex-env-lookup key prior)) (updated (svex-env-lookup key (mv-nth 0 edge)))
       (output (svex-env-lookup (s260-array-q-key name) (mv-nth 2 edge))))
    (implies (and (member-equal row *s260-local-arrays*) (bitp re) (bitp we) (natp probe) (< probe depth)
                  (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
                  (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
       (and (equal (s260-memory-word w depth probe updated)
                   (if (and (equal we 1) (equal probe wa)) (4vec-zero-ext w data) (s260-memory-word w depth probe previous)))
            (equal output (if (equal re 1) (s260-memory-word w depth ra previous) (4vec-zero-ext w q))))))
  :hints (("Goal" :use (stories260k-rtl-all-fourteen-scratch-memories-follow-their-observed-read-and-write-ports
               s260-approved-scratch-geometry
               (:instance s260-observed-array-word-inference (w (cadr row)) (depth (caddr row)) (abits (cadddr row))
                          (ports (s260-port-values (s260-array-port-paths (car row)) (mv-nth 1 (s260-service-rise prior pins fixed))))
                          (memory (svex-env-lookup (s260-array-memory-key (car row)) prior))
                          (after (svex-env-lookup (s260-array-memory-key (car row)) (mv-nth 0 (s260-service-rise prior pins fixed))))
                          (result (svex-env-lookup (s260-array-q-key (car row)) (mv-nth 2 (s260-service-rise prior pins fixed))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
