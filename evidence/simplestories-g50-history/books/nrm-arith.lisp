; THE NORMALIZER'S ARITHMETIC AND THE SPECIFICATION'S.
;
; nrm-model writes the RTL's vector normalizer as an ACL2 function of one
; clock cycle.  This book proves, about that function's arithmetic pieces
; and with no reference to the circuit, that they compute what the
; fixed-point specification (../first-value-numeric/ssv-spec) asks for:
;
;   nrm-shift-compute-is-the-specification
;       what the three-stage shifter answers to a request (value, shift),
;       when it reports no fault, is (ssv-rne-shift value shift): the value
;       divided by 2^shift and rounded to nearest, ties to even, or
;       multiplied exactly when the shift is negative
;   nrm-scan-candidate-is-the-clamped-candidate
;       the candidate exponent the SELECT pass leaves is the specification's
;       first guess, limited to [-32, 31]
;   nrm-select-exponent-is-the-up-loop
;       the specification's shared exponent is the first exponent, counting
;       up from that guess, at which every row fits: the specification's
;       closing search downwards finds nothing, because a row whose
;       magnitude needs more bits than an exponent leaves does not fit
;   nrm-slot-of-slot-put, nrm-record-raw-of-record, ...
;       the record memory's words and their fields
;
; Two statements about fixed-width bit vectors are proved by the symbolic
; simulator FGL and a SAT solver whose proofs ACL2 checks (the same
; arrangement as the chain's books; see README.md, "Trust"); the rest is
; ordinary ACL2 arithmetic.
(in-package "ACL2")
(include-book "nrm-model")
(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/fgl/top" :dir :system)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; The SAT solver.  No answer of the solver is believed: with :lrat-check t
; the library reports "unsatisfiable" only after ACL2 has run its verified
; checker on the proof the solver wrote.
(defun nrm-arith-satlink-config ()
  (declare (xargs :guard t))
  (satlink::make-config :cmdline "/bin/sh ./satlink-cadical.sh" :verbose nil
                        :mintime 0 :remove-temps t :lrat-check t))
(defthm nrm-arith-sat-proofs-are-checked
  (equal (satlink::config->lrat-check (nrm-arith-satlink-config)) t)
  :rule-classes nil)
(defattach fgl::fgl-satlink-config nrm-arith-satlink-config)
(value-triple (acl2::tshell-ensure))

; ---------------------------------------------------------------------------
; 1. Rounding.  The specification's rounding shift, written with shifts and
; masks.
; ---------------------------------------------------------------------------
(defund nrm-rne-shift-ref (value shift)
  (cond ((< shift 0) (ash value (- shift)))
        ((= shift 0) value)
        ((> shift 62) 0)
        (t (b* ((m (abs value))
                (q (logtail shift m))
                (r (loghead shift m))
                (half (ash 1 (- shift 1)))
                (q (if (or (> r half) (and (= r half) (logbitp 0 q))) (+ q 1) q)))
             (if (< value 0) (- q) q)))))

(local
 (defthm nrm-two-halves
   (implies (posp s) (equal (expt 2 s) (* 2 (expt 2 (+ -1 s)))))
   :hints (("Goal" :in-theory (enable expt)))
   :rule-classes nil))
(local
 (defthm nrm-ash-1
   (implies (natp n) (equal (ash 1 n) (expt 2 n)))
   :hints (("Goal" :in-theory (enable ash floor)))))
(local
 (defthm nrm-logtail-is-floor
   (implies (and (natp m) (natp s)) (equal (logtail s m) (floor m (expt 2 s))))
   :hints (("Goal" :in-theory (enable logtail)))))
(local
 (defthm nrm-loghead-is-remainder
   (implies (and (natp m) (natp s))
            (equal (loghead s m) (- m (* (expt 2 s) (floor m (expt 2 s))))))
   :hints (("Goal" :in-theory (enable loghead mod)))))
(local
 (defthm nrm-floor-by-1
   (implies (integerp q) (equal (floor q 1) q))
   :hints (("Goal" :in-theory (enable floor)))))
(local
 (defthm nrm-logbitp-0
   (implies (integerp q) (equal (logbitp 0 q) (oddp q)))
   :hints (("Goal" :in-theory (enable logbitp oddp evenp)))))
(local
 (defthm nrm-rne-div-by-power-of-two
   (implies (and (integerp value) (posp s))
            (equal (ssv-rne-div value (expt 2 s))
                   (b* ((m (abs value))
                        (q (logtail s m))
                        (r (loghead s m))
                        (half (ash 1 (- s 1)))
                        (q (if (or (> r half) (and (= r half) (logbitp 0 q))) (+ q 1) q)))
                     (if (< value 0) (- q) q))))
   :hints (("Goal" :use ((:instance nrm-two-halves))
            :in-theory (e/d (ssv-rne-div) (expt floor logtail loghead ash logbitp oddp))))))
(local
 (defthm nrm-ash-left
   (implies (and (integerp v) (natp n)) (equal (ash v n) (* v (expt 2 n))))
   :hints (("Goal" :in-theory (e/d (ash) (floor expt))))))
(defthm nrm-rne-shift-ref-is-the-specification
  (implies (and (integerp value) (integerp shift))
           (equal (nrm-rne-shift-ref value shift) (ssv-rne-shift value shift)))
  :hints (("Goal" :use ((:instance nrm-rne-div-by-power-of-two (s shift)))
           :in-theory (e/d (ssv-rne-shift nrm-rne-shift-ref)
                           (nrm-rne-div-by-power-of-two ssv-rne-div expt logtail loghead
                            logbitp ash nrm-ash-1 nrm-logtail-is-floor
                            nrm-loghead-is-remainder nrm-logbitp-0)))))
(local (in-theory (disable nrm-ash-1 nrm-logtail-is-floor nrm-loghead-is-remainder
                           nrm-logbitp-0 nrm-ash-left nrm-floor-by-1
                           nrm-rne-div-by-power-of-two)))

; ---------------------------------------------------------------------------
; 2. The shifter.  (nrm-shift-compute value shift) is what the shifter's
; registers hold in its ROUND state, and so what it answers, after a request
; (value, shift) has passed its LOW and HIGH states: (mv fault result).
; ---------------------------------------------------------------------------
(defund nrm-shift-compute (value shift)
  (b* ((source (if (< shift 0) (nrm-reverse128 (loghead 128 value)) (ash (abs value) 64)))
       (amount (loghead 6 (abs shift)))
       (low (logtail (loghead 3 amount) source))
       (shifted (logtail (* 8 (logtail 3 amount)) low)))
    (nrm-shift-answer shifted (if (< shift 0) 1 0) (if (< value 0) 1 0)
                      (if (> shift 62) 1 0) (if (< shift -62) 1 0))))

(encapsulate nil
  (local (in-theory (enable nrm-shift-compute nrm-rne-shift-ref)))
  (fgl::def-fgl-thm nrm-shift-compute-correct
    (implies (and (signed-byte-p 64 value) (signed-byte-p 9 shift))
             (b* (((mv fault result) (nrm-shift-compute value shift)))
               (and (equal fault
                           (if (or (< shift -62)
                                   (and (< shift 0)
                                        (not (signed-byte-p 64 (ash value (- shift))))))
                               1 0))
                    (implies (equal fault 0)
                             (equal result (nrm-rne-shift-ref value shift))))))
    :rule-classes nil)
  ; a value whose magnitude needs more bits than the shift leaves is not a
  ; legal mantissa after the shift
  (fgl::def-fgl-thm nrm-row-below-first-fit-ref
    (implies (and (signed-byte-p 50 value) (not (equal value 0))
                  (signed-byte-p 9 shift)
                  (< shift (- (integer-length (abs value)) 15)))
             (let ((m (nrm-rne-shift-ref value shift)))
               (not (and (<= -32767 m) (<= m 32767)))))
    :rule-classes nil))

(defthm nrm-shift-compute-is-the-specification
  (implies (and (signed-byte-p 64 value) (signed-byte-p 9 shift)
                (equal (mv-nth 0 (nrm-shift-compute value shift)) 0))
           (equal (mv-nth 1 (nrm-shift-compute value shift))
                  (ssv-rne-shift value shift)))
  :hints (("Goal" :use ((:instance nrm-shift-compute-correct)
                        (:instance nrm-rne-shift-ref-is-the-specification))
           :in-theory (disable nrm-rne-shift-ref-is-the-specification signed-byte-p))))
(defthm nrm-shift-compute-fault-is-a-bit
  (implies (and (signed-byte-p 64 value) (signed-byte-p 9 shift))
           (or (equal (mv-nth 0 (nrm-shift-compute value shift)) 0)
               (equal (mv-nth 0 (nrm-shift-compute value shift)) 1)))
  :hints (("Goal" :use ((:instance nrm-shift-compute-correct))
           :in-theory (disable signed-byte-p)))
  :rule-classes nil)
(defthm nrm-row-below-first-fit-does-not-fit
  (implies (and (signed-byte-p 50 value) (not (equal value 0))
                (signed-byte-p 9 shift)
                (< shift (- (integer-length (abs value)) 15)))
           (not (ssv-i16-p (ssv-rne-shift value shift))))
  :hints (("Goal" :use ((:instance nrm-row-below-first-fit-ref)
                        (:instance nrm-rne-shift-ref-is-the-specification))
           :in-theory (disable nrm-rne-shift-ref-is-the-specification signed-byte-p abs
                               integer-length ssv-rne-shift))))
(value-triple (cw "~%NRM-ARITH shifter done~%"))

; ---------------------------------------------------------------------------
; 3. The exponent search.  The rows of a vector are its values, signed
; fifty-bit integers, and their source exponents, signed eight-bit integers.
; ---------------------------------------------------------------------------
(defun nrm-rows-p (values exps)
  (if (endp values)
      (endp exps)
    (and (consp exps)
         (signed-byte-p 50 (car values))
         (signed-byte-p 8 (car exps))
         (nrm-rows-p (cdr values) (cdr exps)))))
(defund nrm-clamp (x) (max -32 (min 31 x)))

; The SELECT pass over the rows, from candidate cand: each nonzero row
; raises the candidate to its first fit.
(defun nrm-scan-candidate (values exps cand)
  (cond ((endp values) cand)
        ((equal (car values) 0) (nrm-scan-candidate (cdr values) (cdr exps) cand))
        (t (nrm-scan-candidate
            (cdr values) (cdr exps)
            (max cand (nrm-first-fit (nrm-fit-length (car values)) (car exps) 0))))))

(local
 (defthm nrm-first-fit-is-clamp
   (implies (and (integerp len) (integerp source))
            (equal (nrm-first-fit len source 0) (nrm-clamp (+ source len -15))))
   :hints (("Goal" :in-theory (enable nrm-first-fit nrm-clamp)))))
(local
 (defthm nrm-clamp-of-max
   (implies (and (integerp a) (integerp b))
            (equal (nrm-clamp (max a b)) (max (nrm-clamp a) (nrm-clamp b))))
   :hints (("Goal" :in-theory (enable nrm-clamp)))))
(local
 (defthm nrm-candidate-integerp
   (implies (and (nrm-rows-p values exps) (ssv-candidate values exps))
            (integerp (ssv-candidate values exps)))
   :hints (("Goal" :induct (ssv-candidate values exps)))))
(defthm nrm-scan-candidate-is-the-clamped-candidate
  (implies (and (nrm-rows-p values exps) (integerp cand))
           (equal (nrm-scan-candidate values exps cand)
                  (if (ssv-candidate values exps)
                      (max cand (nrm-clamp (ssv-candidate values exps)))
                    cand)))
  :hints (("Goal" :induct (nrm-scan-candidate values exps cand)
           :in-theory (e/d (nrm-fit-length) (nrm-first-fit abs integer-length signed-byte-p)))
          ("Subgoal *1/3" :use ((:instance nrm-clamp-of-max
                                           (a (+ -15 (car exps) (integer-length (abs (car values)))))
                                           (b (ssv-candidate (cdr values) (cdr exps)))))
           :in-theory (e/d (nrm-fit-length nrm-clamp)
                           (nrm-first-fit abs integer-length signed-byte-p nrm-clamp-of-max)))))
(value-triple (cw "~%NRM-ARITH candidate done~%"))

; A row whose first fit is above e does not fit at e; so nothing below the
; specification's first guess fits.
(local
 (defthm nrm-row-below-its-first-fit
   (implies (and (signed-byte-p 50 v) (not (equal v 0)) (signed-byte-p 8 x)
                 (integerp e) (<= -33 e) (<= e 31)
                 (< e (+ -15 x (integer-length (abs v)))))
            (not (ssv-i16-p (ssv-rne-shift v (+ e (- x))))))
   :hints (("Goal" :use ((:instance nrm-row-below-first-fit-does-not-fit
                                    (value v) (shift (- e x))))
            :in-theory (e/d (signed-byte-p)
                            (ssv-rne-shift ssv-i16-p abs integer-length
                             nrm-row-below-first-fit-does-not-fit))))))
(defthm nrm-below-candidate-does-not-fit
  (implies (and (nrm-rows-p values exps)
                (ssv-candidate values exps)
                (integerp e) (<= -33 e) (<= e 31)
                (< e (ssv-candidate values exps)))
           (not (ssv-fits values exps e)))
  :hints (("Goal" :induct (ssv-candidate values exps)
           :in-theory (disable ssv-rne-shift ssv-i16-p abs integer-length signed-byte-p))))

; The search upwards.
(defthm nrm-exponent-up-skips
  (implies (and (integerp c) (integerp c2) (<= c c2)
                (< c2 (ssv-exponent-up values exps c)))
           (not (ssv-fits values exps c2)))
  :hints (("Goal" :induct (ssv-exponent-up values exps c)
           :in-theory (disable ssv-fits))))
(defthm nrm-exponent-up-of-fitting
  (implies (and (integerp c) (<= c 31) (ssv-fits values exps c))
           (equal (ssv-exponent-up values exps c) c))
  :hints (("Goal" :expand ((ssv-exponent-up values exps c))
           :in-theory (disable ssv-fits))))
(defthm nrm-exponent-up-of-not-fitting
  (implies (and (integerp c) (<= c 31) (not (ssv-fits values exps c)))
           (equal (ssv-exponent-up values exps c)
                  (ssv-exponent-up values exps (+ 1 c))))
  :hints (("Goal" :expand ((ssv-exponent-up values exps c))
           :in-theory (disable ssv-fits))))
(local
 (defthm nrm-exponent-up-at-least
   (implies (and (integerp c) (<= c 32)) (<= c (ssv-exponent-up values exps c)))
   :hints (("Goal" :induct (ssv-exponent-up values exps c)
            :in-theory (disable ssv-fits)))
   :rule-classes :linear))
(local
 (defthm nrm-clamp-bounds
   (implies (integerp k)
            (and (integerp (nrm-clamp k)) (<= -32 (nrm-clamp k)) (<= (nrm-clamp k) 31)
                 (or (equal (nrm-clamp k) -32) (<= (nrm-clamp k) k))))
   :hints (("Goal" :in-theory (enable nrm-clamp)))
   :rule-classes nil))

; THE SHARED EXPONENT.  When the search upwards from the limited first guess
; has come to c without finding a fit below it, and every row fits at c, the
; specification's shared exponent is c.
(defthm nrm-select-exponent-when-up-loop-ends
  (implies (and (nrm-rows-p values exps)
                (ssv-candidate values exps)
                (integerp c) (<= c 31)
                (<= (nrm-clamp (ssv-candidate values exps)) c)
                (equal (ssv-exponent-up values exps (nrm-clamp (ssv-candidate values exps)))
                       (ssv-exponent-up values exps c))
                (ssv-fits values exps c))
           (equal (ssv-select-exponent values exps) c))
  :hints (("Goal"
           :use ((:instance nrm-clamp-bounds (k (ssv-candidate values exps)))
                 (:instance nrm-exponent-up-of-fitting)
                 (:instance nrm-exponent-up-skips
                            (c (nrm-clamp (ssv-candidate values exps))) (c2 (- c 1)))
                 (:instance nrm-below-candidate-does-not-fit (e (- c 1))))
           :expand ((ssv-exponent-down values exps c))
           :in-theory (e/d (ssv-select-exponent nrm-clamp)
                           (ssv-fits ssv-exponent-up ssv-exponent-down ssv-candidate
                            nrm-exponent-up-of-fitting nrm-exponent-up-skips
                            nrm-below-candidate-does-not-fit nrm-rows-p)))))
; and when every value is zero it is 0
(defthm nrm-select-exponent-of-zeros
  (implies (not (ssv-candidate values exps))
           (equal (ssv-select-exponent values exps) 0))
  :hints (("Goal" :in-theory (enable ssv-select-exponent))))
(value-triple (cw "~%NRM-ARITH exponent done~%"))

; ---------------------------------------------------------------------------
; 4. The record memory.
; ---------------------------------------------------------------------------
(defthm nrm-slot-of-slot-put
  (implies (and (natp i) (< i 682) (natp j) (< j 682) (unsigned-byte-p 58 word))
           (equal (nrm-slot j (nrm-slot-put i word mem))
                  (if (equal i j) word (nrm-slot j mem))))
  :hints (("Goal" :in-theory (enable bitops::logtail-of-logapp-split
                                     bitops::loghead-of-logapp-split))))
(defthm nrm-record-is-a-word
  (unsigned-byte-p 58 (nrm-record raw exponent))
  :hints (("Goal" :in-theory (enable nrm-record))))
(defthm nrm-record-raw-of-record
  (implies (signed-byte-p 50 raw)
           (equal (nrm-record-raw (nrm-record raw exponent)) raw))
  :hints (("Goal" :in-theory (enable nrm-record nrm-record-raw))))
(defthm nrm-record-exponent-of-record
  (implies (signed-byte-p 8 exponent)
           (equal (nrm-record-exponent (nrm-record raw exponent)) exponent))
  :hints (("Goal" :in-theory (enable nrm-record nrm-record-exponent))))
(in-theory (disable nrm-slot nrm-slot-put nrm-record nrm-record-raw nrm-record-exponent))

; The memory holds the rows values/exps from word j on.
(defun nrm-mem-holds (j values exps mem)
  (declare (xargs :measure (len values)))
  (if (endp values)
      t
    (and (equal (nrm-slot j mem) (nrm-record (car values) (car exps)))
         (nrm-mem-holds (+ 1 j) (cdr values) (cdr exps) mem))))
(local
 (defun nrm-mem-holds-ind (j k values exps)
   (declare (xargs :measure (len values)))
   (if (or (endp values) (zp k))
       (list j k exps)
     (nrm-mem-holds-ind (+ 1 j) (- k 1) (cdr values) (cdr exps)))))
(defthm nrm-mem-holds-gives-the-word
  (implies (and (nrm-mem-holds j values exps mem)
                (natp j) (natp k) (< k (len values)))
           (equal (nrm-slot (+ j k) mem)
                  (nrm-record (nth k values) (nth k exps))))
  :hints (("Goal" :induct (nrm-mem-holds-ind j k values exps))))
(defthm nrm-mem-holds-after-writing-above
  (implies (and (nrm-mem-holds j values exps mem)
                (natp j) (natp n) (< n 682)
                (<= (+ j (len values)) n)
                (unsigned-byte-p 58 word))
           (nrm-mem-holds j values exps (nrm-slot-put n word mem))))
(defthm nrm-mem-holds-one-more
  (implies (and (nrm-mem-holds j values exps mem)
                (natp j) (< (+ j (len values)) 682)
                (equal (len exps) (len values)))
           (nrm-mem-holds j (append values (list v)) (append exps (list x))
                          (nrm-slot-put (+ j (len values)) (nrm-record v x) mem))))
(value-triple (cw "~%NRM-ARITH memory done~%"))

; ---------------------------------------------------------------------------
; 5. Rows by index: what each pass meets at row i.
; ---------------------------------------------------------------------------
(defthm nrm-rows-p-lengths
  (implies (nrm-rows-p values exps) (equal (len exps) (len values))))
(defthm nrm-rows-p-nth
  (implies (and (nrm-rows-p values exps) (natp i) (< i (len values)))
           (and (signed-byte-p 50 (nth i values))
                (signed-byte-p 8 (nth i exps))))
  :hints (("Goal" :in-theory (disable signed-byte-p))))
(defthm nrm-rows-p-one-more
  (implies (and (nrm-rows-p values exps) (signed-byte-p 50 v) (signed-byte-p 8 x))
           (nrm-rows-p (append values (list v)) (append exps (list x))))
  :hints (("Goal" :in-theory (disable signed-byte-p))))
(defthm nrm-len-one-more
  (equal (len (append x (list a))) (+ 1 (len x))))

(defun nrm-any-nonzero (values)
  (if (endp values)
      nil
    (or (not (equal (car values) 0))
        (nrm-any-nonzero (cdr values)))))
(defthm nrm-candidate-iff-any-nonzero
  (implies (nrm-rows-p values exps)
           (iff (ssv-candidate values exps) (nrm-any-nonzero values)))
  :hints (("Goal" :in-theory (disable abs integer-length signed-byte-p))))

(local
 (defthm nrm-nthcdr-open
   (implies (and (natp i) (< i (len x)))
            (equal (nthcdr i x) (cons (nth i x) (nthcdr (+ 1 i) x))))
   :rule-classes nil))
(local
 (defthm nrm-nthcdr-len
   (not (consp (nthcdr (len x) x)))))

; row i of the SELECT pass
(defthm nrm-scan-candidate-at-row
  (implies (and (natp i) (< i (len values)) (equal (len exps) (len values)))
           (equal (nrm-scan-candidate (nthcdr i values) (nthcdr i exps) cand)
                  (nrm-scan-candidate
                   (nthcdr (+ 1 i) values) (nthcdr (+ 1 i) exps)
                   (if (equal (nth i values) 0)
                       cand
                     (max cand (nrm-first-fit (nrm-fit-length (nth i values))
                                              (nth i exps) 0))))))
  :hints (("Goal" :use ((:instance nrm-nthcdr-open (x values))
                        (:instance nrm-nthcdr-open (x exps)))
           :in-theory (disable nthcdr nth nrm-first-fit nrm-fit-length max)))
  :rule-classes nil)
(defthm nrm-scan-candidate-past-the-rows
  (equal (nrm-scan-candidate (nthcdr (len values) values) exps cand) cand)
  :hints (("Goal" :use ((:instance nrm-nthcdr-len (x values)))
           :expand ((nrm-scan-candidate (nthcdr (len values) values) exps cand))
           :in-theory (disable nthcdr nrm-nthcdr-len))))
(defthm nrm-any-nonzero-at-row
  (implies (and (natp i) (< i (len values)))
           (equal (nrm-any-nonzero (nthcdr i values))
                  (or (not (equal (nth i values) 0))
                      (nrm-any-nonzero (nthcdr (+ 1 i) values)))))
  :hints (("Goal" :use ((:instance nrm-nthcdr-open (x values)))
           :in-theory (disable nthcdr nth)))
  :rule-classes nil)
(defthm nrm-any-nonzero-past-the-rows
  (equal (nrm-any-nonzero (nthcdr (len values) values)) nil)
  :hints (("Goal" :use ((:instance nrm-nthcdr-len (x values)))
           :expand ((nrm-any-nonzero (nthcdr (len values) values)))
           :in-theory (disable nthcdr nrm-nthcdr-len))))
; row i of the FIND pass
(defthm nrm-fits-at-row
  (implies (and (natp i) (< i (len values)) (equal (len exps) (len values)))
           (equal (ssv-fits (nthcdr i values) (nthcdr i exps) e)
                  (and (or (equal (nth i values) 0)
                           (ssv-i16-p (ssv-rne-shift (nth i values) (- e (nth i exps)))))
                       (ssv-fits (nthcdr (+ 1 i) values) (nthcdr (+ 1 i) exps) e))))
  :hints (("Goal" :use ((:instance nrm-nthcdr-open (x values))
                        (:instance nrm-nthcdr-open (x exps)))
           :in-theory (disable nthcdr nth ssv-rne-shift ssv-i16-p)))
  :rule-classes nil)
(defthm nrm-fits-past-the-rows
  (equal (ssv-fits (nthcdr (len values) values) exps e) t)
  :hints (("Goal" :use ((:instance nrm-nthcdr-len (x values)))
           :expand ((ssv-fits (nthcdr (len values) values) exps e))
           :in-theory (disable nthcdr nrm-nthcdr-len))))
; row i of the WRITE pass: the specification's mantissa
(local
 (defun nrm-row-ind (i values exps)
   (if (or (zp i) (endp values))
       (list i values exps)
     (nrm-row-ind (- i 1) (cdr values) (cdr exps)))))
(defthm nrm-mantissa-at-row
  (implies (and (natp i) (< i (len values)))
           (equal (nth i (ssv-mantissas values exps e))
                  (ssv-clip (ssv-rne-shift (nth i values) (- e (nth i exps))))))
  :hints (("Goal" :induct (nrm-row-ind i values exps)
           :in-theory (disable ssv-rne-shift ssv-clip))))
(defthm nrm-rne-shift-of-zero
  (implies (integerp shift) (equal (ssv-rne-shift 0 shift) 0))
  :hints (("Goal" :in-theory (enable ssv-rne-shift ssv-rne-div))))
(defthm nrm-clip-of-a-legal-mantissa
  (implies (and (ssv-i16-p m) (rationalp m)) (equal (ssv-clip m) m))
  :hints (("Goal" :in-theory (enable ssv-clip ssv-i16-p))))
(value-triple (cw "~%NRM-ARITH rows done~%"))
