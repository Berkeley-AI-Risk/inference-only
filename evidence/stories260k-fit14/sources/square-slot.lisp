(in-package "SV")
(include-book "program" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "centaur/vl/loader/top" :dir :system)
(include-book "centaur/sv/vl/top" :dir :system)
(include-book "oslib/ls" :dir :system)
(include-book "centaur/sv/svex/rewrite-rules" :dir :system)
(include-book "centaur/bitops/ihsext-basics" :dir :system)
(defconsts (*pc-core* state)
 (b* (((mv (vl::vl-loadresult src) state)
        (vl::vl-load (vl::make-vl-loadconfig :start-files '("core.sv" "cluster-mul.sv" "board0_exact_rne_div_signed64_iterative.sv" "board0_exact_isqrt_u45_iterative.sv" "board1_fixed_attention_exp_lut_sync.sv" "macro-interfaces.sv")
                   :include-dirs '(".") :search-path '(".") :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
       ((mv err design & &) (vl::vl-design->sv-design "stories260k_core" src.design (vl::make-vl-simpconfig))))
       (and err (er hard? 'pc-core "Elaboration failed: ~@0" err))
       (mv design state)))
(defconst *pc-mod* (cdr (assoc-equal "stories260k_core" (design->modalist *pc-core*))))
(defun s14-driver (name width)
 (let* ((key (list (if (equal width 1) name (cons width name))))
        (hit (assoc-equal key (module->assigns *pc-mod*))))
  (if hit (driver->value (cdr hit)) (er hard? 's14-driver "Missing full driver ~x0" key))))
(defun s14-mod (name) (cdr (assoc-equal name (design->modalist *pc-core*))))
(defun s14-child-pin (name)
  (list (make-svar :name (cons "fetch_reg" name))))
(defun s14-parent-lhs (name bit)
  (let ((s (make-svar :name (list :address name nil 2))))
    (list (if (zp bit) s (cons s bit)))))
(defun s14-bind-ss-bits (remaining)
  (if (zp remaining) t
    (let* ((bit (1- remaining))
           (parent '("stories260k_core" :genarray "ss_operand_bit"))
           (id (append parent (list :genblock bit)))
           (child (s14-mod id))
           (assigns (module->assigns child))
           (aliases (module->aliaspairs child)))
      (and (equal id (cdr (assoc-equal bit (module->insts (s14-mod parent)))))
           (equal (module->insts child) '(("fetch_reg" . "DFFRE")))
           (equal aliases
                  (list (cons (s14-child-pin "D") (s14-parent-lhs "ss_q" bit))
                        (cons (s14-child-pin "CLK") (s14-parent-lhs "clk" 0))
                        (cons (s14-child-pin "CE") (s14-parent-lhs "ss_fetch" 0))
                        (cons (s14-child-pin "Q") (s14-parent-lhs "ss_operand" bit))))
           (equal (strip-cars assigns) (list (s14-child-pin "RESET")))
           (equal (svex-rewrite-top
                    (svex-call 'concat (list 1 (driver->value (cdar assigns)) 0))) 0)
           (s14-bind-ss-bits bit)))))
(assert-event
 (and (equal (cdr (assoc-equal "ss_operand_bit" (module->insts *pc-mod*)))
             '("stories260k_core" :genarray "ss_operand_bit"))
      (s14-bind-ss-bits 48)))
(defconst *s14-ff*
  (svex-call 'concat
     (list 1 (driver->value (cdr (assoc-equal '("Q") (module->assigns (s14-mod "DFFRE"))))) 0)))
(defun s14-bit-next (ce data old)
  (let ((env (list (cons "CLK" 1) (cons (make-svar :name "CLK" :delay 1) 0)
                   (cons (make-svar :name "RESET" :delay 1) 0)
                   (cons (make-svar :name "CE" :delay 1) ce)
                   (cons (make-svar :name "D" :delay 1) data)
                   (cons (make-svar :name "Q" :delay 1) old))))
    (with-fast-alist env (svex-eval *s14-ff* env))))
(defthm s14-ff-captures-its-input-only-when-enabled
  (implies (and (bitp ce) (bitp data) (bitp old))
           (equal (s14-bit-next ce data old) (if (eql ce 1) data old)))
  :hints (("Goal" :cases ((equal ce 1) (equal data 1) (equal old 1))
           :in-theory (e/d (bitp (:e s14-bit-next)) ((:definition s14-bit-next))))))
(defun s14-word-next (width ce data old)
  (if (zp width) 0
    (logcons (s14-bit-next ce (logcar data) (logcar old))
             (s14-word-next (1- width) ce (logcdr data) (logcdr old)))))
(defthm s14-word-capture
  (implies (bitp ce)
           (equal (s14-word-next width ce data old)
                  (loghead width (if (eql ce 1) data old))))
  :hints (("Goal" :induct (s14-word-next width ce data old)
                  :in-theory (enable bitops::loghead**))))

(defun s14-capture-expr (ce data old)
  (svex-rewrite-top
   (svex-call 'concat (list 48 (svex-call '? (list ce data old)) 0))))
(defthm s14-composed-operand-is-the-48-flop-bank
  (let ((bit (svex-eval ce env)) (d (svex-eval data env)) (q (svex-eval old env)))
    (implies (and (bitp bit) (integerp d) (integerp q))
             (equal (svex-eval (s14-capture-expr ce data old) env)
                    (s14-word-next 48 bit d q))))
  :hints (("Goal" :in-theory (e/d (s14-capture-expr svex-apply 4vec-? 3vec-?
                  4vec-concat 4vec->lower 4vec->upper 4vec 2vec-p 2vec->val 2vec bitp)
                 (s14-word-next svex-rewrite-top (:e s14-word-next)))
           :cases ((equal (svex-eval ce env) 0))))
  :rule-classes nil)

(defun s14-net-driver (name n)
  (svex-call 'concat (list (svex-quote n) (s14-driver name n) 0)))
(defun s14-node (name n env)
  (with-fast-alist env (svex-rewrite-top (svex-compose (s14-net-driver name n) env))))
; Substitute in dependency order. Preserve external symbols whenever the driver
; depends on a wire outside this projection. The closed-expression checks
; detect unbound data, memory outputs or handshakes in the result.
(defun s14-settle (fields env)
  (if (endp fields) env
    (s14-settle (cdr fields)
                (acons (caar fields) (s14-node (caar fields) (cadar fields) env) env))))
(defun s14-delay (env)
  (if (endp env) nil
    (acons (make-svar :name (caar env) :delay 1) (cdar env) (s14-delay (cdr env)))))
(defun s14-regs (fields pre)
  (if (endp fields) nil
    (acons (caar fields) (s14-node (caar fields) (cadar fields) pre)
           (s14-regs (cdr fields) pre))))
(defconst *pc3-comb*
 '(("live" 1) ("op" 4) ("block_first" 8) ("block_last" 1)
   ("ni" 10) ("nj" 10) ("nk" 10) ("use_w10" 1) ("slow" 1) ("final_age" 1)
   ("issue" 1) ("store" 1) ("ss_fetch" 1) ("x_re" 1) ("x_ra" 6)
   ("arg0" 64) ("arg1" 64) ("arg2" 64) ("arg3" 64) ("multiply" 1)
   ("bad_issue" 1) ("bad_result" 1) ("result" 64)))
(defconst *pc3-regs*
 '(("busy" 1) ("fault" 1) ("pc" 8) ("age" 7) ("ii" 10) ("jj" 10) ("kk" 10)
   ("ell" 3) ("pos" 7) ("last_q" 7)
   ("x_q" 16) ("ss_q" 48) ("mul_a" 47) ("mul_b" 33)
   ("accumulator" 64) ("product" 64) ("mac_value" 64)))
; Each rising edge uses old values for nonblocking RHSs. The 48 DFFRE
; instances above implement the operand hold/capture mux on two-valued words.
(defun s14-pc3-cycle (st reset cancel)
  (let* ((now (append (list (cons "clk" 0) (cons "rst_n" reset)
                            (cons "cancel" cancel) (cons "start" 0)) st))
         (comb (s14-settle *pc3-comb* now))
         (pre (cons (cons "clk" 1) (s14-delay comb)))
         (regs (s14-regs *pc3-regs* pre))
         (ss-fetch (cdr (assoc-equal "ss_fetch" comb)))
         (operand (s14-capture-expr ss-fetch (cdr (assoc-equal "ss_q" st))
                                    (cdr (assoc-equal "ss_operand" st)))))
    (mv (list (cdr (assoc-equal "x_re" comb)) ss-fetch
              (cdr (assoc-equal "issue" comb)) (cdr (assoc-equal "store" comb)))
        (acons "ss_operand" operand (append regs st)))))
(defun s14-pc3-run (n cuts st)
  (if (zp n) (mv nil st)
    (mv-let (signals next) (s14-pc3-cycle st 1 (if (logbitp 0 cuts) 1 0))
      (mv-let (tail final) (s14-pc3-run (1- n) (ash cuts -1) next)
        (mv (cons signals tail) final)))))
; Control describes the first lane at entry; arbitrary earlier payloads
; are distinct symbols. VL packs ascending unpacked RAM index 0 at the MSB.
(defconst *pc3-start*
 '(("busy" . 1) ("fault" . 0) ("pc" . 3) ("age" . 0)
   ("ii" . 0) ("jj" . 0) ("kk" . 0) ("ell" . 0) ("pos" . 0) ("last_q" . 0)
   ("x_mem" . "cold-x-ram") ("ss_q" . "old-ss")
   ("ss_operand" . "old-operand") ("x_q" . "old-x")
   ("mul_a" . "old-a") ("mul_b" . "old-b")
   ("accumulator" . "old-acc") ("product" . "old-product") ("mac_value" . "old-mac")))
(include-book "centaur/bitops/ihsext-basics" :dir :system)
(include-book "centaur/bitops/signed-byte-p" :dir :system)
(defconst *pc3-out* (mv-let (sig st) (s14-pc3-run 8 0 *pc3-start*)
                      (declare (ignore sig)) (cdr (assoc-equal "ss_q" st))))
(defthm s14-symbolic-square-word
 (let* ((x (logext 16 (logtail 1008 ram))) (acc (logext 48 old)))
   (implies (and (integerp ram) (integerp old))
            (equal (svex-eval *pc3-out* (list (cons "cold-x-ram" ram) (cons "old-ss" old)))
                   (loghead 48 (+ acc (* x x))))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
             svex-env-lookup 4vec-plus 4vec-times 4vec-sign-ext 4vec-rsh
             4vec->lower 4vec->upper 4vec 4vec-shift-core 4vec-concat 2vec-p 2vec->val 2vec)
         :do-not-induct t))
 :rule-classes nil)
(defun s14-expected-pulses (age mask)
  (declare (xargs :measure (nfix (- 8 (nfix age)))))
  (if (zp (- 8 (nfix age))) nil
    (let ((live (equal (loghead (1+ (nfix age)) mask) 0)))
      (cons (list (if (and live (eql age 0)) 1 0)
                  (if (and live (eql age 0)) 1 0)
                  (if (and live (eql age 2)) 1 0)
                  (if (and live (eql age 7)) 1 0))
            (s14-expected-pulses (1+ (nfix age)) mask)))))
(defun s14-slot-okp (mask)
  (mv-let (signals st) (s14-pc3-run 8 mask *pc3-start*)
    (and (equal signals (s14-expected-pulses 0 mask))
         (equal (cdr (assoc-equal "fault" st)) 0)
         (equal (cdr (assoc-equal "age" st)) 0)
         (if (zp mask)
             (and (equal (cdr (assoc-equal "ii" st)) 1)
                  (equal (cdr (assoc-equal "pc" st)) 3)
                  (equal (cdr (assoc-equal "busy" st)) 1))
           (and (equal (cdr (assoc-equal "busy" st)) 0)
                (equal (cdr (assoc-equal "pc" st)) 0)
                (equal (cdr (assoc-equal "ss_q" st))
                       (svex-call 'concat '(48 "old-ss" 0))))))))
(defun s14-all-cuts (mask)
  (and (s14-slot-okp mask)
       (or (zp mask) (s14-all-cuts (1- mask)))))
(local (in-theory (disable (acl2::tau-system))))
(defthmd s14-cuts-member
  (implies (and (natp n) (natp mask) (<= n mask) (s14-all-cuts mask))
           (s14-slot-okp n))
  :hints (("Goal" :induct (s14-all-cuts mask) :in-theory (disable s14-slot-okp))))
(defthm s14-every-eight-edge-cancel-pattern
  (implies (unsigned-byte-p 8 mask) (s14-slot-okp mask))
  :hints (("Goal" :use ((:instance s14-cuts-member (n mask) (mask 255)))
           :in-theory (disable s14-slot-okp (:definition s14-all-cuts))))
  :rule-classes nil)

(defun s14-pc3-issue ()
  (mv-let (signals st) (s14-pc3-run 2 0 *pc3-start*)
    (declare (ignore signals))
    (let* ((comb (s14-settle *pc3-comb*
                             (append '(("clk" . 0) ("rst_n" . 1)
                                       ("cancel" . 0) ("start" . 0)) st))))
      (list (cdr (assoc-equal "issue" comb)) (cdr (assoc-equal "op" comb))
            (cdr (assoc-equal "arg0" comb)) (cdr (assoc-equal "arg1" comb))
            (cdr (assoc-equal "arg2" comb))))))
(defconst *s14-issued* (s14-pc3-issue))
(defthm s14-issued-operands
  (let ((env (list (cons "cold-x-ram" ram) (cons "old-ss" old)))
        (x (logext 16 (logtail 1008 ram))))
    (implies (and (integerp ram) (integerp old))
      (equal (svexlist-eval *s14-issued* env)
             (list 1 6 (loghead 64 (logext 48 old)) (loghead 64 x) (loghead 64 x)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
             svex-env-lookup 4vec-sign-ext 4vec-rsh 4vec->lower 4vec->upper
             4vec 4vec-shift-core 4vec-concat 2vec-p 2vec->val 2vec)))
  :rule-classes nil)

(assert-event
  (and (subsetp-equal (svex-vars *pc3-out*) '("cold-x-ram" "old-ss"))
       (subsetp-equal (svexlist-vars *s14-issued*) '("cold-x-ram" "old-ss"))))

(defthm s14-read-after-put
  (equal (cdr (assoc-equal wanted (put-assoc-equal key val alist)))
         (if (equal wanted key) val (cdr (assoc-equal wanted alist))))
  :hints (("Goal" :induct (put-assoc-equal key val alist))))

(defthm s14-first-square-fits
  (implies (signed-byte-p 16 x)
           (equal (loghead 48 (* x x)) (* x x)))
  :hints (("Goal" :use ((:instance bitops::lousy-signed-byte-p-of-* (a x) (b x) (n 16))
                        (:instance acl2::loghead-identity (size 48) (i (* x x))))
           :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p)
           :nonlinearp t)))

; At lane zero the preceding RMS instruction cleared :ss. Give the M1
; decoder the actual signed value stored at x[0]. Other RAM is arbitrary.
(defun s14-m1-first-square (ram other)
  (let* ((x (logext 16 (logtail 1008 ram)))
         (state (acl2::tp-write '(:ss) 0 (acl2::tp-write '(:x 0) x other)))
         (block (cadr (acl2::tp-rms :an :x 64 0 0))))
    (acl2::tp-transaction (acl2::tp-decode block 0) state nil nil)))
(defthmd s14-m1-first-square-value
  (let ((x (logext 16 (logtail 1008 ram))))
    (equal (s14-m1-first-square ram other)
           (list :mac (list '((:ss) 0) (list '(:x 0) x) (list '(:x 0) x))
                 '(:ss) (* x x)))))
(defthm s14-first-write-is-the-reference-integer
  (implies (integerp ram)
           (equal (svex-eval *pc3-out* (list (cons "cold-x-ram" ram) (cons "old-ss" 0)))
                  (nth 3 (s14-m1-first-square ram other))))
  :hints (("Goal" :use ((:instance s14-symbolic-square-word (old 0)))
           :in-theory (e/d (s14-m1-first-square-value)
                           (s14-m1-first-square svex-eval))
           :nonlinearp t))
  :rule-classes nil)
