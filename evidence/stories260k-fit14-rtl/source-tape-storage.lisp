(in-package "SV")
(include-book "source-design" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "kestrel/arithmetic-light/minus" :dir :system))

; Apply the generic SDPX9B proof from the released tape-port and tape-storage books
; directly to the tape_ram instance in the full source board. The service clock
; and all externally driven pins are checked below. The fixed primitive widths
; used in this transition are the 9-bit mode (11 significant word-address bits).

(defun s260-tape-primitive-proj (name w env)
  (with-fast-alist env (svex-rewrite-top (svex-compose (s14-module-driver name w (car *s260-memory-modules*)) env))))
(defun s260-tape-settle (fields env)
 (if (endp fields) env (s260-tape-settle (cdr fields) (acons (caar fields) (s260-tape-primitive-proj (caar fields) (cadar fields) env) env))))
(defun s260-tape-delays (env)
 (if (endp env) nil (acons (make-svar :name (caar env) :delay 1) (cdar env) (s260-tape-delays (cdr env)))))
(defconst *s260-tape-pre*
 (s260-tape-settle '(("grstn" 1) ("bs_ena" 1) ("bs_enb" 1) ("pcea" 1) ("pceb" 1)
                    ("addr_a" 15) ("addr_b" 15) ("mem_b" 9))
 `(("CLKA" . 0) ("CLKB" . 0) ("RESET" . 0) ("OCE" . 0) ("BLKSELA" . 0) ("BLKSELB" . 0)
   ("bit_width_d0" . ,(nth 0 (caddr *s260-memory-modules*)))
   ("bit_width_d1" . ,(nth 1 (caddr *s260-memory-modules*)))
   ("bit_width_a0" . ,(nth 2 (caddr *s260-memory-modules*)))
   ("bit_width_a1" . ,(nth 3 (caddr *s260-memory-modules*)))
   ("CEA" . "we") ("CEB" . "re") ("ADA" . (concat 3 0 (concat 8 "slot" 0)))
   ("ADB" . (concat 3 0 (concat 7 "pos" 0))) ("DI" . (concat 9 "d" 0))
   ("bp_reg_sync" . "old") ("ram_MEM" . "ram"))))
(defconst *s260-tape-edge-env* (acons "grstn" 1 (acons "CLKA" 1 (acons "CLKB" 1 (s260-tape-delays *s260-tape-pre*)))))
(defconst *s260-tape-next-q*
 (let* ((q (s260-tape-primitive-proj "bp_reg_sync" 36 *s260-tape-edge-env*))
        (after (s260-tape-settle '(("bp_reg" 36) ("DO" 36)) (list (cons "bp_reg_sync" q)))))
    (svex-rewrite-top (svex-call 'concat (list 9 (cdr (assoc-equal "DO" after)) 0)))))
(defconst *s260-tape-next-memory* (s260-tape-primitive-proj "ram_MEM" 18432 *s260-tape-edge-env*))

(defthmd s260-integer-svex-eval
 (implies (integerp x) (equal (svex-eval x env) x))
 :hints (("Goal" :expand ((svex-eval x env)) :in-theory (enable svex-kind svex-quote->val 4vec-fix))))

; Check each possible native port pin address against the literal vendor process.
; Writes replace nine individual bits, including the parity lane of SDPX9B.
(defun s260-tape-word (slot ram) (loghead 9 (logtail (* 9 (nfix slot)) ram)))
(defun s260-normalize-tape (x env)
  (with-fast-alist env (svex-rewrite-top (svex-compose x env))))
(defthmd s260-tape-bitfield-extract
 (implies (and (natp base) (integerp ram) (natp n))
   (equal (loghead (1+ n) (logtail base ram))
          (logcons (logbit base ram) (loghead n (logtail (1+ base) ram)))))
 :hints (("Goal" :in-theory (enable bitops::loghead** bitops::logtail** logbit))))
(defun s260-tape-shift-name (n name)
 (if (zp n) name (svex-call 'rsh (list (nfix n) name))))
(defun s260-tape-lanes (n lane start)
 (if (zp n) "ram"
    (svex-call 'partinst (list (+ (nfix start) (nfix lane)) 1
        (s260-tape-lanes (1- n) (1+ (nfix lane)) start) (s260-tape-shift-name lane "d")))))
(defun s260-tape-native-rhs (writep en slot)
 (s260-normalize-tape (if writep *s260-tape-next-memory* *s260-tape-next-q*)
  (if writep (list (cons "we" en) (cons "slot" slot))
             (list (cons "re" en) (cons "pos" slot)))))
(defun s260-tape-expected-rhs (writep en slot)
 (let ((start (* 9 (nfix slot))))
  (if writep
      (svex-call 'concat (list 18432 (if (equal en 1) (s260-tape-lanes 9 0 start) "ram") 0))
      (svex-call 'concat (list 9 (if (equal en 1) (s260-tape-shift-name start "ram") "old") 0)))))
(defun s260-tape-shape-at (w a)
 (and (equal (s260-tape-native-rhs w 0 a) (s260-tape-expected-rhs w 0 a))
      (equal (s260-tape-native-rhs w 1 a) (s260-tape-expected-rhs w 1 a))))
(defun s260-tape-all-shapes (w n)
 (declare (xargs :measure (nfix n) :hints (("Goal" :in-theory (disable s260-tape-shape-at)))))
 (if (zp n) t (and (s260-tape-shape-at w (1- n)) (s260-tape-all-shapes w (1- n)))))
(defthmd s260-tape-shape-member
 (implies (and (natp n) (natp a) (< a n) (s260-tape-all-shapes w n)) (s260-tape-shape-at w a))
 :hints (("Goal" :induct (s260-tape-all-shapes w n) :in-theory (disable s260-tape-shape-at))))
(assert-event (and (s260-tape-all-shapes t 256) (s260-tape-all-shapes nil 128)))
(defthmd s260-tape-rhs-denotes-nine-lanes
 (implies (and (booleanp w) (bitp en) (if w (unsigned-byte-p 8 slot) (unsigned-byte-p 7 slot)))
  (equal (s260-tape-native-rhs w en slot) (s260-tape-expected-rhs w en slot)))
 :hints (("Goal" :cases (w (equal en 1))
          :use ((:instance s260-tape-shape-member (n 128) (w nil) (a slot))
                (:instance s260-tape-shape-member (n 256) (w t) (a slot)))
          :in-theory (e/d (s260-tape-shape-at bitp unsigned-byte-p integer-range-p)
                          (s260-tape-all-shapes s260-tape-native-rhs s260-tape-expected-rhs)))))
(defun s260-tape-installed-bits (n lane start d ram)
 (if (zp n) (ifix ram)
  (let* ((index (+ (nfix start) (nfix lane)))
         (prev (s260-tape-installed-bits (1- n) (1+ (nfix lane)) start d ram)))
    (logapp index prev (logapp 1 (logtail lane d) (logtail (+ index 1) prev))))))
(defthmd s260-tape-env-shift-denotes
 (implies (and (natp n) (member-equal name '("ram" "d" "old")) (integerp (svex-env-lookup name env)))
  (equal (svex-eval (s260-tape-shift-name n name) env) (logtail n (svex-env-lookup name env))))
 :hints (("Goal" :cases ((equal name "ram") (equal name "d")) :in-theory (enable s260-tape-shift-name svex-apply 4vec-rsh 4vec-shift-core 4vec->upper
                   4vec->lower 4vec 2vec-p 2vec->val 2vec s260-integer-svex-eval svex-eval))))
(defthmd s260-tape-lanes-denote
 (implies (and (natp lane) (natp start) (integerp (svex-env-lookup "d" env)) (integerp (svex-env-lookup "ram" env)))
   (equal (svex-eval (s260-tape-lanes n lane start) env)
          (s260-tape-installed-bits n lane start (svex-env-lookup "d" env) (svex-env-lookup "ram" env))))
 :hints (("Goal" :induct (s260-tape-lanes n lane start)
          :in-theory (e/d (s260-tape-env-shift-denotes s260-integer-svex-eval svex-apply 4vec-part-install
                    4vec-concat 4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec)
                    (s260-tape-shift-name svex-env-lookup))))
)

(defthmd s260-tape-cancel-base
 (implies (and (integerp a) (integerp i)) (equal (+ a (- a) i) i))
 :hints (("Goal" :use ((:instance associativity-of-+ (x a) (y (- a)) (z i)))
          :in-theory (disable associativity-of-+))))
(defthmd s260-tape-change-one-lane
 (implies (and (natp i) (natp a) (integerp x) (integerp old))
   (equal (logbit i (logapp a old (logapp 1 x (logtail (1+ a) old))))
          (if (equal i a) (logbit 0 x) (logbit i old))))
 :hints (("Goal" :cases ((< i a) (equal i a)) :in-theory (enable s260-tape-cancel-base logbit bitops::logbitp-of-logapp-split))))
(defthmd s260-lane-read-shift
 (implies (natp lane) (equal (logbit 0 (logtail lane x)) (logbit lane x)))
 :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logtail))))
(defthmd s260-tape-written-bits-frame
 (implies (and (natp start) (natp lane) (natp i) (natp n) (integerp d) (integerp ram))
  (equal (logbit i (s260-tape-installed-bits n lane start d ram))
         (if (and (<= (+ start lane) i) (< i (+ start lane n)))
             (logbit (- i start) d) (logbit i ram))))
 :hints (("Goal" :induct (s260-tape-installed-bits n lane start d ram)
            :in-theory (e/d (s260-tape-change-one-lane s260-lane-read-shift)
                           (logbit logapp logtail bitops::logbit-to-logbitp)))))
(defun s260-tape-word-bits (n ptr ram)
 (if (zp n) 0 (logcons (logbit (nfix ptr) ram) (s260-tape-word-bits (1- n) (1+ (nfix ptr)) ram))))
(defthmd s260-tape-word-assembled
 (implies (and (natp ptr) (natp n) (integerp ram))
          (equal (s260-tape-word-bits n ptr ram) (loghead n (logtail ptr ram))))
 :hints (("Goal" :induct (s260-tape-word-bits n ptr ram) :in-theory (disable s260-tape-bitfield-extract))
         ("Subgoal *1/2" :use ((:instance s260-tape-bitfield-extract (n (1- n)) (base ptr))))))

(defun s260-tape-vendor-edge (we re slot pos d old ram)
 (let ((env (list (cons "d" d) (cons "ram" ram) (cons "old" old))))
  (with-fast-alist env (list (svex-eval (s260-tape-native-rhs nil re pos) env)
                             (svex-eval (s260-tape-native-rhs t we slot) env)))))
(defthmd s260-tape-vendor-edge-denotes
 (implies (and (bitp we) (bitp re) (unsigned-byte-p 8 slot) (unsigned-byte-p 7 pos)
               (integerp d) (integerp old) (integerp ram))
  (equal (s260-tape-vendor-edge we re slot pos d old ram)
   (list (if (equal re 1) (s260-tape-word pos ram) (loghead 9 old))
         (loghead 18432 (if (equal we 1) (s260-tape-installed-bits 9 0 (* 9 slot) d ram) ram)))))
 :hints (("Goal"  :cases ((equal we 1) (equal re 1))
           :use ((:instance s260-tape-env-shift-denotes (n (* 9 pos)) (name "ram")
                   (env (list (cons "d" d) (cons "ram" ram) (cons "old" old))))
                 (:instance s260-tape-lanes-denote (n 9) (lane 0) (start (* 9 slot))
                   (env (list (cons "d" d) (cons "ram" ram) (cons "old" old)))))
           :in-theory (e/d (s260-tape-rhs-denotes-nine-lanes s260-tape-word s260-tape-vendor-edge s260-tape-expected-rhs
                    s260-tape-lanes-denote s260-tape-env-shift-denotes svex-env-lookup svex-apply 4vec-concat
                     4vec-fix 4vec-p 4vec-zero-ext 4vec->lower 4vec->upper 4vec 2vec-p 2vec->val 2vec)
                    (s260-tape-lanes s260-tape-installed-bits s260-tape-native-rhs s260-tape-shift-name)))))
(defthm stories260k-rtl-tape-rising-edge-and-every-storage-bit
 (implies (and (bitp we) (bitp re) (unsigned-byte-p 8 slot) (unsigned-byte-p 7 pos)
               (unsigned-byte-p 9 d) (unsigned-byte-p 9 old) (integerp ram) (natp i) (< i 18432))
   (let* ((edge (s260-tape-vendor-edge we re slot pos d old ram)) (start (* 9 slot)))
      (and (equal (car edge) (if (equal re 1) (s260-tape-word pos ram) old))
           (equal (logbit i (cadr edge))
                  (if (and (equal we 1) (<= start i) (< i (+ start 9))) (logbit (- i start) d) (logbit i ram))))))
 :hints (("Goal" :cases ((equal we 1))
          :use ((:instance s260-tape-written-bits-frame (n 9) (lane 0) (start (* 9 slot))))
          :in-theory (e/d (s260-tape-vendor-edge-denotes logbit bitops::logbitp-of-loghead-split)
                      (s260-tape-vendor-edge s260-tape-word s260-tape-installed-bits)))))

(defthmd s260-tape-observed-bit
 (implies (and (bitp we) (bitp re) (unsigned-byte-p 8 slot) (unsigned-byte-p 7 pos)
               (unsigned-byte-p 9 d) (unsigned-byte-p 9 old) (integerp ram) (unsigned-byte-p 11 probe)
               (natp b) (< b 9))
  (equal (logbit (+ b (* 9 probe)) (cadr (s260-tape-vendor-edge we re slot pos d old ram)))
         (if (and (equal we 1) (equal slot probe)) (logbit b d) (logbit (+ b (* 9 probe)) ram))))
 :hints (("Goal" :cases ((< slot probe) (equal slot probe))
          :use ((:instance stories260k-rtl-tape-rising-edge-and-every-storage-bit (i (+ b (* 9 probe)))))
          :in-theory (disable s260-tape-vendor-edge s260-tape-word logbit bitops::logbit-to-logbitp))))
(defthmd s260-tape-stored-integer
 (implies (and (bitp we) (bitp re) (unsigned-byte-p 8 slot) (unsigned-byte-p 7 pos)
               (integerp d) (integerp old) (integerp ram))
          (integerp (cadr (s260-tape-vendor-edge we re slot pos d old ram))))
 :hints (("Goal" :use s260-tape-vendor-edge-denotes
          :in-theory (disable s260-tape-vendor-edge s260-tape-installed-bits s260-tape-word))))
(defthm stories260k-rtl-tape-word-update-and-frame
 (implies (and (bitp we) (bitp re) (unsigned-byte-p 8 slot) (unsigned-byte-p 7 pos)
               (unsigned-byte-p 9 d) (unsigned-byte-p 9 old) (integerp ram) (unsigned-byte-p 11 probe))
  (equal (s260-tape-word probe (cadr (s260-tape-vendor-edge we re slot pos d old ram)))
         (if (and (equal we 1) (equal probe slot)) d (s260-tape-word probe ram))))
 :hints (("Goal" :use ((:instance s260-tape-word-assembled (n 9) (ptr (* 9 probe)) (ram (cadr (s260-tape-vendor-edge we re slot pos d old ram))))
                       (:instance s260-tape-word-assembled (n 9) (ptr (* 9 probe)))
                       (:instance s260-tape-word-assembled (n 9) (ptr 0) (ram d)))
          :expand ((:free (ptr x) (s260-tape-word-bits 0 ptr x)) (:free (ptr x) (s260-tape-word-bits 1 ptr x)) (:free (ptr x) (s260-tape-word-bits 2 ptr x)) (:free (ptr x) (s260-tape-word-bits 3 ptr x)) (:free (ptr x) (s260-tape-word-bits 4 ptr x)) (:free (ptr x) (s260-tape-word-bits 5 ptr x)) (:free (ptr x) (s260-tape-word-bits 6 ptr x)) (:free (ptr x) (s260-tape-word-bits 7 ptr x)) (:free (ptr x) (s260-tape-word-bits 8 ptr x)) (:free (ptr x) (s260-tape-word-bits 9 ptr x)))
          :in-theory (e/d (s260-tape-stored-integer s260-tape-word s260-tape-word-bits s260-tape-observed-bit)
                          (s260-tape-vendor-edge logbit bitops::logbit-to-logbitp)))))


; Trace the data, read address, mode and clocks across both instance boundaries.
(assert-event
 (and (subsetp-equal
       (list (s14-instance-wire "tape_ram" "CLKA" "clk" 1)
             (s14-instance-wire "tape_ram" "CLKB" "clk" 1)
             (s14-instance-wire "tape_ram" "CEB" "tape_read" 1)
             (s14-instance-wire "tape_ram" "DO" "tape_word" 36)
             (s14-instance-wire "core" "tape_read" "tape_read" 1)
             (s14-instance-wire "core" "tape_addr" "tape_addr" 7)
             (s14-instance-wire "core" "tape_data" "tape_data" 10))
       (module->aliaspairs *s14-service*))
      (equal (svex-rewrite-top (s260-rtl-tape-input "BLKSELA" 3)) 0)
      (equal (svex-rewrite-top (s260-rtl-tape-input "BLKSELB" 3)) 0)
      (equal (svex-rewrite-top (s260-rtl-tape-input "OCE" 1)) 0)
      (equal (svex-rewrite-top (s260-rtl-tape-input "RESET" 1)) 0)
      (equal (svex-rewrite-top (s260-rtl-tape-input "ADB" 14))
             '(concat 3 0 (concat 7 "tape_addr" 0)))
      (equal (svex-rewrite-top (s14-module-driver "tape_addr" 7 *pc-mod*))
             '(concat 7 "pos" 0))
      (equal (cdr (assoc-equal "tape_data" (s14-service-settle '(("tape_data" 10)) nil)))
             '(concat 9 "tape_word" 0))))

(defconst *s260-tape-read-inputs* '("rst_n" "busy" "cancel" "fault" "age" "pc"))
(defconst *s260-tape-read-request*
  (cdr (assoc-equal "tape_read" (s260-rtl-core-signal
       '("live" "tape_read") (s14-symbolic-wires *s260-tape-read-inputs*)))))
(assert-event (subsetp-equal (svex-vars *s260-tape-read-request*) *s260-tape-read-inputs*))

(defun s260-tape-read-enable (rst busy cancel fault age pc)
  (svex-eval *s260-tape-read-request*
             (pairlis$ *s260-tape-read-inputs* (list rst busy cancel fault age pc))))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-rtl-tape-read-only-on-first-live-fetch
  (implies (and (bitp rst) (bitp busy) (bitp cancel) (bitp fault)
                (unsigned-byte-p 7 age) (unsigned-byte-p 8 pc))
    (equal (s260-tape-read-enable rst busy cancel fault age pc)
           (if (and (equal rst 1) (equal busy 1) (equal cancel 0)
                    (equal fault 0) (equal age 0) (equal pc 0)) 1 0)))
  :rule-classes nil)

(defun s260-tape-service-edge
    (idx op low high checksum valid byte rst sending busy fault
     scalar-op age pc ii ni length winner pos old ram)
  (let* ((clear (nth 3 (s260-rtl-tape-write-pins idx op low high checksum valid byte
                                                rst sending busy 0 length winner)))
         (write (s260-rtl-tape-write-from-core idx op low high checksum valid byte
                     rst sending busy fault scalar-op age pc ii ni length winner))
         (read-enable (s260-tape-read-enable rst busy clear fault age pc)))
    (s260-tape-vendor-edge (car write) read-enable (logtail 3 (cadr write))
                           pos (caddr write) old ram)))

(local
 (defthm s260-terminal-tape-read-disabled
   (equal (s260-tape-read-enable 1 1 cancel 0 7 103) 0)
   :hints (("Goal" :in-theory (enable s260-tape-read-enable svex-eval svex-apply
                                      svex-env-lookup 4vec-bitand 3vec-bitand
                                      4vec->upper 4vec->lower 4vec 3vec-fix)))))

(defthm stories260k-rtl-terminal-edge-stores-winner-in-slot-128-and-frames-other-words
  (implies (and (unsigned-byte-p 3 idx) (unsigned-byte-p 8 op)
                (unsigned-byte-p 8 low) (unsigned-byte-p 8 high)
                (unsigned-byte-p 8 checksum) (unsigned-byte-p 8 byte)
                (bitp valid) (bitp sending) (unsigned-byte-p 9 winner)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 9 old)
                (integerp ram) (unsigned-byte-p 11 probe)
                (not (and (equal idx 4) (equal op 2) (equal valid 1)
                          (equal sending 0) (equal low 0) (equal high 0)
                          (equal checksum byte))))
    (let ((out (s260-tape-service-edge idx op low high checksum valid byte 1 sending 1
                           0 12 7 103 511 512 128 winner pos old ram)))
      (and (equal (car out) old)
           (equal (s260-tape-word probe (cadr out))
                  (if (equal probe 128) winner (s260-tape-word probe ram))))))
  :hints (("Goal"
           :use (stories260k-rtl-terminal-tape-write-retains-slot-128
                 (:instance stories260k-rtl-tape-word-update-and-frame
                            (we 1) (re 0) (slot 128) (d winner))
                 (:instance stories260k-rtl-tape-rising-edge-and-every-storage-bit
                            (we 1) (re 0) (slot 128) (d winner) (i 0)))
           :in-theory (e/d (s260-tape-service-edge s260-terminal-tape-read-disabled)
                           (s260-tape-vendor-edge s260-tape-read-enable s260-rtl-tape-write-from-core
                            s260-rtl-tape-write-pins s260-tape-word))))
  :rule-classes nil)
