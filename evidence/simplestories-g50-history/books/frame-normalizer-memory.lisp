; THE RECORD MEMORY'S WRITE AND READ, AS THE TRANSLATION STATES THEM.
;
; The RTL writes and reads the normalizer's record memory by an index:
;     record_mem_q[input_row_index_i] <= {input_source_exponent_i, input_raw_i};
;     record_read_q <= record_mem_q[scan_index_q];
; The translation of the RTL (the SV library) states the two with its
; part-install and part-select operators on the memory as one 39,556-bit
; vector.  This book writes those two expressions down, as the translation
; has them, and proves that on two-valued operands in range they are the
; functions nrm-slot-put and nrm-slot of nrm-model.  The step books compare
; the circuit with these two expressions, which costs the SAT solver
; nothing, since both sides are then built by the same operators; the
; arithmetic is done here, by rewriting.
(in-package "SV")
(include-book "nrm-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/eval" :dir :system)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; record_mem_q[scan]
(defconst *nrm-slot-svex*
  '(partsel (* 58 (b- 681 (concat 10 scan 0))) 58 (concat 39556 mem (-1 . 0))))
; record_mem_q with word idx replaced by {exp, raw}
(defconst *nrm-slot-put-svex*
  '(concat 39556 (partinst (* 58 (b- 681 (concat 10 idx 0))) 58 mem (concat 50 raw exp)) 0))

(define nrm-slot-sv (scan mem) :verify-guards nil
  (4vec->upper
   (car (svexlist-eval-for-symbolic
         (list *nrm-slot-svex*)
         (list (cons 'scan scan) (cons 'mem mem))
         '((:vars scan mem) (:boolmasks (scan . -1) (mem . -1))
           (:simplify . nil) (:allvars . nil))))))
(define nrm-slot-put-sv (idx raw exp mem) :verify-guards nil
  (4vec->upper
   (car (svexlist-eval-for-symbolic
         (list *nrm-slot-put-svex*)
         (list (cons 'idx idx) (cons 'mem mem) (cons 'raw raw) (cons 'exp exp))
         '((:vars idx mem raw exp)
           (:boolmasks (idx . -1) (mem . -1) (raw . -1) (exp . -1))
           (:simplify . nil) (:allvars . nil))))))

; the same expression's other half: on two-valued operands the two agree
(define nrm-slot-put-sv-lower (idx raw exp mem) :verify-guards nil
  (4vec->lower
   (car (svexlist-eval-for-symbolic
         (list *nrm-slot-put-svex*)
         (list (cons 'idx idx) (cons 'mem mem) (cons 'raw raw) (cons 'exp exp))
         '((:vars idx mem raw exp)
           (:boolmasks (idx . -1) (mem . -1) (raw . -1) (exp . -1))
           (:simplify . nil) (:allvars . nil))))))

(local
 (defthm nrm-loghead-10-of-index
   (implies (and (natp i) (< i 682)) (equal (loghead 10 i) i))
   :hints (("Goal" :use ((:instance acl2::loghead-identity (acl2::size 10) (acl2::i i)))
            :in-theory (e/d (unsigned-byte-p) (acl2::loghead-identity))))))

(local
 (defthm nrm-upper-of-integer
   (implies (integerp x) (equal (4vec->upper x) x))
   :hints (("Goal" :in-theory (enable 4vec->upper)))))
(local
 (defthm nrm-lower-of-integer
   (implies (integerp x) (equal (4vec->lower x) x))
   :hints (("Goal" :in-theory (enable 4vec->lower)))))
(local
 (defthm nrm-4vec-of-one-integer
   (implies (integerp x) (equal (4vec x x) x))
   :hints (("Goal" :in-theory (enable 4vec)))))
(local
 (defthm nrm-2vec-p-of-integer
   (implies (integerp x) (2vec-p x))
   :hints (("Goal" :in-theory (enable 2vec-p)))))
(defthm nrm-slot-sv-is-nrm-slot
  (implies (and (natp scan) (< scan 682) (unsigned-byte-p 39556 mem))
           (equal (nrm-slot-sv scan mem) (acl2::nrm-slot scan mem)))
  :hints (("Goal"
           :in-theory (e/d (nrm-slot-sv acl2::nrm-slot svex-eval svexlist-eval svex-apply
                            svex-env-lookup 4veclist-nth-safe
                            4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                            4vec-concat 4vec-times 4vec-minus
                            bitops::logtail-of-logapp-split
                            bitops::loghead-of-logapp-split)
                           (unsigned-byte-p))
           :expand ((:free (env) (svex-eval *nrm-slot-svex* env))))))

(local
 (defthm nrm-put-stays-in-the-memory
   (implies (and (natp lsb) (<= (+ lsb 58) 39556) (unsigned-byte-p 39556 mem))
            (unsigned-byte-p 39556
                             (logapp lsb mem (logapp 58 word (logtail (+ 58 lsb) mem)))))
   :hints (("Goal" :in-theory (e/d (bitops::unsigned-byte-p-of-logapp
                                    bitops::unsigned-byte-p-of-logtail)
                                   (unsigned-byte-p))))))
(defthm nrm-slot-put-sv-is-nrm-slot-put
  (implies (and (natp idx) (< idx 682) (unsigned-byte-p 39556 mem)
                (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))
           (equal (nrm-slot-put-sv idx raw exp mem)
                  (acl2::nrm-slot-put idx (logapp 50 raw exp) mem)))
  :hints (("Goal"
           :use ((:instance nrm-put-stays-in-the-memory
                            (lsb (* 58 (- 681 idx))) (word (logapp 50 raw exp))))
           :in-theory (e/d (nrm-slot-put-sv acl2::nrm-slot-put svex-eval svexlist-eval
                            svex-apply svex-env-lookup 4veclist-nth-safe
                            4vec-part-install 4vec-rsh 4vec-shift-core
                            4vec-concat 4vec-times 4vec-minus)
                           (unsigned-byte-p nrm-put-stays-in-the-memory))
           :expand ((:free (env) (svex-eval *nrm-slot-put-svex* env))))))

(defthm nrm-slot-put-sv-lower-is-nrm-slot-put
  (implies (and (natp idx) (< idx 682) (unsigned-byte-p 39556 mem)
                (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))
           (equal (nrm-slot-put-sv-lower idx raw exp mem)
                  (acl2::nrm-slot-put idx (logapp 50 raw exp) mem)))
  :hints (("Goal"
           :use ((:instance nrm-put-stays-in-the-memory
                            (lsb (* 58 (- 681 idx))) (word (logapp 50 raw exp))))
           :in-theory (e/d (nrm-slot-put-sv-lower acl2::nrm-slot-put svex-eval svexlist-eval
                            svex-apply svex-env-lookup 4veclist-nth-safe
                            4vec-part-install 4vec-rsh 4vec-shift-core
                            4vec-concat 4vec-times 4vec-minus)
                           (unsigned-byte-p nrm-put-stays-in-the-memory))
           :expand ((:free (env) (svex-eval *nrm-slot-put-svex* env))))))
; a four-valued vector whose two halves are one integer is that integer
(defthm nrm-4vec-with-equal-halves-is-an-integer
  (implies (and (4vec-p x)
                (equal (4vec->upper x) m)
                (equal (4vec->lower x) m))
           (integerp x))
  :hints (("Goal" :in-theory (enable 4vec-p 4vec->upper 4vec->lower)))
  :rule-classes nil)

; The word the model writes, {exponent, raw} of the signed inputs, is the
; concatenation of the two input vectors.
(defthm nrm-record-of-input-vectors
  (implies (and (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))
           (equal (acl2::nrm-record (logext 50 raw) (logext 8 exp))
                  (logapp 50 raw exp)))
  :hints (("Goal" :in-theory (enable acl2::nrm-record))))
(in-theory (disable nrm-slot-sv nrm-slot-put-sv nrm-slot-put-sv-lower))
(value-triple (acl2::cw "~%NRM-MEMORY-SV proved~%"))
