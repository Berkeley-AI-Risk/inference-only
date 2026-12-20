; WHAT THE VECTOR NORMALIZER COMPUTES: ONE CYCLE OF THE ARGUMENT.
;
; nrm-model writes the RTL's vector normalizer as a function of one clock
; cycle, nrm-cycle.  This book proves, about that function alone, that a
; relation between its registers and the rows it has accepted since its last
; start survives every cycle, and that the relation says what an accepted
; result is:
;
;   nrm-inv-of-cycle
;       if (nrm-inv values exps count st) holds, it holds one cycle later of
;       the next state and of the rows and the result count as that cycle's
;       accepted start, accepted input row or accepted result changes them
;   nrm-inv-of-reset
;       it holds of the state the reset leaves, with any rows
;   nrm-inv-gives-the-result
;       when it holds and the controller is in its RESULT state, the result
;       registers hold the row index `count`, the specification's shared
;       exponent of the accepted rows, and the specification's mantissa of
;       row `count`:  (ssv-normalize-mixed values exps), of ssv-spec
;   nrm-inv-in-capture, nrm-inv-when-done
;       what it says in the CAPTURE and DONE states
;
; The theorems name the thirty-four registers and fourteen inputs one by
; one: (nrm-st) and (nrm-in) are the lists of those names.
;
; The rows (values, exps) are the raw values and source exponents accepted
; on the input port since the last accepted start, in order; count is the
; number of results accepted since then.  Nothing here mentions the circuit.
(in-package "ACL2")
(include-book "nrm-arith" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
; a function below names every register and uses the ones it needs
(set-ignore-ok t)

; ---------------------------------------------------------------------------
; States and inputs of the right widths.
; ---------------------------------------------------------------------------
(defmacro nrm-with-regs (st body)
  `(b* (((list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
               anynz allfit client cycles mem rd ridx rman rexp rlast fault
               sstate svalid sresult sfault ssource slow sshifted samount sleft
               sneg szero sbad)
         ,st))
     ,body))
(defmacro nrm-st ()
  '(list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
         anynz allfit client cycles mem rd ridx rman rexp rlast fault
         sstate svalid sresult sfault ssource slow sshifted samount sleft
         sneg szero sbad))
(defmacro nrm-in ()
  '(list rst clear lock upfault startv flayer fjob inv inidx inraw inexp inlast
         resrdy donerdy))

(defund nrm-state-p (st)
  (nrm-with-regs st
    (and (true-listp st) (equal (len st) 34)
         (unsigned-byte-p 4 state) (unsigned-byte-p 6 fitlen) (signed-byte-p 8 fitsrc)
         (bitp fitzero) (signed-byte-p 8 fitfirst) (unsigned-byte-p 3 layer)
         (unsigned-byte-p 4 job) (unsigned-byte-p 10 rows) (unsigned-byte-p 10 cap)
         (unsigned-byte-p 10 scan) (signed-byte-p 8 cand) (bitp anynz) (bitp allfit)
         (bitp client) (unsigned-byte-p 32 cycles) (unsigned-byte-p 39556 mem)
         (unsigned-byte-p 58 rd) (unsigned-byte-p 10 ridx) (signed-byte-p 16 rman)
         (signed-byte-p 8 rexp) (bitp rlast) (bitp fault)
         (unsigned-byte-p 3 sstate) (bitp svalid) (signed-byte-p 64 sresult)
         (bitp sfault) (unsigned-byte-p 128 ssource) (unsigned-byte-p 128 slow)
         (unsigned-byte-p 128 sshifted) (unsigned-byte-p 6 samount) (bitp sleft)
         (bitp sneg) (bitp szero) (bitp sbad))))
(defund nrm-input-p (in)
  (b* (((list rst clear lock upfault startv flayer fjob inv inidx inraw inexp
              inlast resrdy donerdy)
        in))
    (and (true-listp in) (equal (len in) 14)
         (bitp rst) (bitp clear) (bitp lock) (bitp upfault) (bitp startv)
         (unsigned-byte-p 3 flayer) (unsigned-byte-p 4 fjob) (bitp inv)
         (unsigned-byte-p 10 inidx) (signed-byte-p 50 inraw) (signed-byte-p 8 inexp)
         (bitp inlast) (bitp resrdy) (bitp donerdy))))

; ---------------------------------------------------------------------------
; The handshakes of a cycle, and what they do to the rows and the count.
; ---------------------------------------------------------------------------
(defund nrm-start-fire (max st in)
  (and (equal (nth 4 in) 1) (equal (nrm-start-ready max st in) 1)))
(defund nrm-input-fire (max st in)
  (and (equal (nth 7 in) 1) (equal (nrm-input-ready max st in) 1)))
(defund nrm-result-fire (max st in)
  (and (equal (nrm-result-valid max st in) 1) (equal (nth 12 in) 1)))
(defund nrm-values-next (max values st in)
  (cond ((nrm-start-fire max st in) nil)
        ((nrm-input-fire max st in) (append values (list (nth 9 in))))
        (t values)))
(defund nrm-exps-next (max exps st in)
  (cond ((nrm-start-fire max st in) nil)
        ((nrm-input-fire max st in) (append exps (list (nth 10 in))))
        (t exps)))
(defund nrm-count-next (max count st in)
  (cond ((nrm-start-fire max st in) 0)
        ((nrm-result-fire max st in) (+ 1 count))
        (t count)))

; ---------------------------------------------------------------------------
; The relation.
; ---------------------------------------------------------------------------
; What the shifter will answer, from its registers: its LOW, HIGH and ROUND
; states still have the answer to compute; in HOLD it is in the response
; registers.
(defund nrm-shift-pending (st)
  (nrm-with-regs st
    (cond ((equal sstate 1)
           (mv-list 2 (nrm-shift-answer
                       (logtail (* 8 (logtail 3 samount))
                                (logtail (loghead 3 samount) ssource))
                       sleft sneg szero sbad)))
          ((equal sstate 2)
           (mv-list 2 (nrm-shift-answer (logtail (* 8 (logtail 3 samount)) slow)
                                        sleft sneg szero sbad)))
          ((equal sstate 3)
           (mv-list 2 (nrm-shift-answer sshifted sleft sneg szero sbad)))
          (t (list sfault sresult)))))

(defund nrm-inv (values exps count st)
  (nrm-with-regs st
    (b* ((v (nth scan values))           ; the row the scan index is at
         (x (nth scan exps))
         (shifter-idle (and (equal sstate 0) (equal svalid 0)))
         ;; a transaction is open
         (common (and (member rows '(128 256 682)) (equal fault 0)
                      (nrm-rows-p values exps) (natp count)))
         ;; every row has been captured and the memory holds them
         (captured (and (equal (len values) rows)
                        (nrm-mem-holds 0 values exps mem)
                        (< scan rows)))
         (row-read (equal rd (nrm-record v x)))
         ;; the SELECT pass has met rows 0 .. scan-1
         (select (and (<= -32 cand) (<= cand 31)
                      (equal (nrm-scan-candidate (nthcdr scan values) (nthcdr scan exps) cand)
                             (nrm-scan-candidate values exps -32))
                      (iff (or (equal anynz 1) (nrm-any-nonzero (nthcdr scan values)))
                           (nrm-any-nonzero values))
                      (equal count 0)))
         ;; the FIND pass is trying exponent cand and has met rows 0 .. scan-1
         (first-guess (nrm-clamp (ssv-candidate values exps)))
         (find (and (nrm-any-nonzero values)
                    (<= first-guess cand) (<= cand 31)
                    (equal (ssv-exponent-up values exps first-guess)
                           (ssv-exponent-up values exps cand))
                    (iff (and (equal allfit 1)
                              (ssv-fits (nthcdr scan values) (nthcdr scan exps) cand))
                         (ssv-fits values exps cand))
                    (equal count 0)))
         ;; the WRITE pass: the exponent is decided, rows 0 .. scan-1 are out
         (write (and (equal cand (ssv-select-exponent values exps))
                     (<= -32 cand) (<= cand 31)
                     (equal count scan)))
         ;; the shifter is working on, or holding the answer to, row scan
         (shifting (and (member sstate '(1 2 3 5))
                        (equal svalid (if (equal sstate 5) 1 0))
                        (equal (mv-nth 0 (nrm-shift-pending st))
                               (mv-nth 0 (mv-list 2 (nrm-shift-compute v (- cand x)))))
                        (equal (mv-nth 1 (nrm-shift-pending st))
                               (mv-nth 1 (mv-list 2 (nrm-shift-compute v (- cand x))))))))
      (case state
        (15 t)                                           ; FAULT
        (0 shifter-idle)                                 ; IDLE
        (1 (and common shifter-idle                      ; CAPTURE
                (equal cap (len values)) (< cap rows)
                (nrm-mem-holds 0 values exps mem)
                (equal count 0)))
        (2 (and common captured shifter-idle select))    ; SELECT_READ
        (11 (and common captured shifter-idle select row-read))   ; SELECT_BITS
        (12 (and common captured shifter-idle select     ; SELECT_EXP
                 (equal fitlen (nrm-fit-length v))
                 (equal fitsrc x)
                 (equal fitzero (if (equal v 0) 1 0))))
        (3 (and common captured shifter-idle select      ; SELECT_EVAL
                (equal fitzero (if (equal v 0) 1 0))
                (equal fitfirst (nrm-first-fit (nrm-fit-length v) x
                                               (if (equal v 0) 1 0)))))
        (4 (and common captured shifter-idle find))      ; FIND_READ
        (5 (and common captured shifter-idle find row-read))      ; FIND_ISSUE
        (7 (and common captured shifter-idle write))     ; WRITE_READ
        (8 (and common captured shifter-idle write row-read))     ; WRITE_ISSUE
        (6 (and common captured shifting                 ; SHIFT_WAIT
                (if (equal client 0) find write)))
        (9 (and common captured shifter-idle write       ; RESULT
                (equal ridx scan)
                (equal rexp cand)
                (equal rman (nth scan (ssv-mantissas values exps cand)))
                (equal rlast (if (equal scan (- rows 1)) 1 0))))
        (10 (and common shifter-idle                     ; DONE
                 (equal (len values) rows) (equal count rows)))
        (otherwise nil)))))
(value-triple (cw "~%NRM-INV defined~%"))

; ---------------------------------------------------------------------------
; The relation after a reset.
; ---------------------------------------------------------------------------
(defthm nrm-inv-of-reset
  (nrm-inv values exps count (nrm-reset-state st))
  :hints (("Goal" :in-theory (enable nrm-inv))))

; ---------------------------------------------------------------------------
; One clock edge, state by state.  The registers are named one by one so
; that the next state is an explicit list.
; ---------------------------------------------------------------------------
(local
 (defthm nrm-mem-holds-gives-the-word-from-0
   (implies (and (nrm-mem-holds 0 values exps mem)
                 (natp k) (< k (len values)))
            (equal (nrm-slot k mem)
                   (nrm-record (nth k values) (nth k exps))))
   :hints (("Goal" :use ((:instance nrm-mem-holds-gives-the-word (j 0)))
            :in-theory (disable nrm-mem-holds-gives-the-word)))))

(defmacro nrm-step-lemma (k &key hints)
  `(defthm ,(intern-in-package-of-symbol
             (concatenate 'string "NRM-INV-STEP-" (coerce (explode-atom k 10) 'string))
             'nrm-inv)
     (implies (and (nrm-state-p (nrm-st)) (nrm-input-p (nrm-in))
                   (equal state ,k)
                   (nrm-inv values exps count (nrm-st)))
              (nrm-inv (nrm-values-next max values (nrm-st) (nrm-in))
                       (nrm-exps-next max exps (nrm-st) (nrm-in))
                       (nrm-count-next max count (nrm-st) (nrm-in))
                       (nrm-next max (nrm-st) (nrm-in))))
     :hints ,hints
     :rule-classes nil))
(local
 (deftheory nrm-step-on
   '(nrm-state-p nrm-input-p nrm-inv nrm-start-fire nrm-input-fire nrm-result-fire
     nrm-values-next nrm-exps-next nrm-count-next nrm-shift-pending)))
; lists of known shape are opened by these rules; the rows are not opened
(local
 (defthm nrm-len-of-cons
   (equal (len (cons a x)) (+ 1 (len x)))))
(local
 (defthm nrm-nthcdr-of-cons
   (implies (syntaxp (quotep n))
            (equal (nthcdr n (cons a x))
                   (if (zp n) (cons a x) (nthcdr (- n 1) x))))))
(local
 (defthm nrm-nthcdr-of-0
   (equal (nthcdr 0 x) x)))
(local
 (deftheory nrm-step-off
   '(nrm-scan-candidate ssv-fits ssv-exponent-up ssv-select-exponent ssv-candidate
     nrm-mem-holds nrm-rows-p nrm-shift-answer nrm-reverse128 nrm-any-nonzero
     ssv-mantissas ssv-rne-shift ssv-i16-p nrm-first-fit nrm-fit-length
     nrm-rows-for-job signed-byte-p unsigned-byte-p nrm-clamp
     nrm-select-exponent-when-up-loop-ends len nthcdr)))

(nrm-step-lemma 15                                       ; FAULT
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 2                                        ; SELECT_READ
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 11                                       ; SELECT_BITS
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 12                                       ; SELECT_EXP
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 4                                        ; FIND_READ
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 7                                        ; WRITE_READ
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 10                                       ; DONE
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(local
 (defthm nrm-mem-holds-of-no-rows
   (nrm-mem-holds j nil nil mem)
   :hints (("Goal" :in-theory (enable nrm-mem-holds)))))
(local
 (defthm nrm-rows-for-job-values
   (or (equal (nrm-rows-for-job job) 0)
       (equal (nrm-rows-for-job job) 128)
       (equal (nrm-rows-for-job job) 256)
       (equal (nrm-rows-for-job job) 682))
   :hints (("Goal" :in-theory (enable nrm-rows-for-job)))
   :rule-classes nil))
(nrm-step-lemma 0                                        ; IDLE
  :hints (("Goal" :use ((:instance nrm-rows-for-job-values (job fjob)))
           :in-theory (e/d (nrm-step-on) (nrm-step-off)))))

; small facts about the registers' widths
(local
 (defthm nrm-unsigned-is-natural
   (implies (unsigned-byte-p n x) (and (integerp x) (<= 0 x)))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))
   :rule-classes :forward-chaining))
(local
 (defthm nrm-unsigned-10-range
   (implies (unsigned-byte-p 10 x) (< x 1024))
   :hints (("Goal" :in-theory (enable unsigned-byte-p)))
   :rule-classes :forward-chaining))
(local
 (defthm nrm-signed-is-integer
   (implies (signed-byte-p n x) (integerp x))
   :hints (("Goal" :in-theory (enable signed-byte-p)))
   :rule-classes :forward-chaining))
(local
 (defthm nrm-signed-8-range
   (implies (signed-byte-p 8 x) (and (<= -128 x) (<= x 127)))
   :hints (("Goal" :in-theory (enable signed-byte-p)))
   :rule-classes :forward-chaining))
(local
 (defthm nrm-signed-50-is-signed-64
   (implies (signed-byte-p 50 x) (signed-byte-p 64 x))
   :hints (("Goal" :in-theory (enable signed-byte-p)))))
(local
 (defthm nrm-requested-shift-is-signed-9
   (implies (and (integerp c) (<= -32 c) (<= c 31) (signed-byte-p 8 x))
            (and (signed-byte-p 9 (+ c (- x)))
                 (signed-byte-p 9 (+ (- x) c))))
   :hints (("Goal" :in-theory (enable signed-byte-p)))))
(local
 (defthm nrm-loghead-10-of-increment
   (implies (and (natp n) (< n 1023)) (equal (loghead 10 (+ 1 n)) (+ 1 n)))
   :hints (("Goal" :use ((:instance loghead-identity (size 10) (i (+ 1 n))))
            :in-theory (e/d (unsigned-byte-p) (loghead-identity))))))
(local
 (defthm nrm-logext-8-of-increment
   (implies (and (integerp c) (<= -129 c) (< c 127)) (equal (logext 8 (+ 1 c)) (+ 1 c)))
   :hints (("Goal" :use ((:instance logext-identity (size 8) (i (+ 1 c))))
            :in-theory (e/d (signed-byte-p) (logext-identity))))))
(local
 (defthm nrm-logext-16-of-mantissa
   (implies (and (integerp m) (<= -32767 m) (<= m 32767)) (equal (logext 16 m) m))
   :hints (("Goal" :use ((:instance logext-identity (size 16) (i m)))
            :in-theory (e/d (signed-byte-p) (logext-identity))))))
(local
 (defthm nrm-fit-length-integerp
   (integerp (nrm-fit-length raw))
   :hints (("Goal" :in-theory (enable nrm-fit-length)))
   :rule-classes (:rewrite :type-prescription)))
(local
 (defthm nrm-first-fit-of-zero-row
   (equal (nrm-first-fit len source 1) -32)
   :hints (("Goal" :in-theory (enable nrm-first-fit)))))
(local
 (defthm nrm-first-fit-range
   (and (<= -32 (nrm-first-fit len source zero))
        (<= (nrm-first-fit len source zero) 31))
   :hints (("Goal" :in-theory (enable nrm-first-fit)))
   :rule-classes :linear))
(local
 (defthm nrm-first-fit-integerp
   (implies (and (integerp len) (integerp source))
            (integerp (nrm-first-fit len source zero)))
   :hints (("Goal" :in-theory (enable nrm-first-fit)))
   :rule-classes (:rewrite :type-prescription)))
(local
 (defthm nrm-clamp-range
   (and (<= -32 (nrm-clamp k)) (<= (nrm-clamp k) 31))
   :hints (("Goal" :in-theory (enable nrm-clamp)))
   :rule-classes :linear))
(local
 (defthm nrm-clamp-integerp
   (implies (integerp k) (integerp (nrm-clamp k)))
   :hints (("Goal" :in-theory (enable nrm-clamp)))
   :rule-classes (:rewrite :type-prescription)))
(local
 (defthm nrm-scan-candidate-past-the-rows-n
   (implies (equal n (len values))
            (equal (nrm-scan-candidate (nthcdr n values) exps cand) cand))))
(local
 (defthm nrm-any-nonzero-past-the-rows-n
   (implies (equal n (len values))
            (equal (nrm-any-nonzero (nthcdr n values)) nil))))
(local
 (defthm nrm-fits-past-the-rows-n
   (implies (equal n (len values))
            (equal (ssv-fits (nthcdr n values) exps e) t))))
(local
 (defthm nrm-mem-holds-one-more-from-0
   (implies (and (nrm-mem-holds 0 values exps mem)
                 (equal n (len values))
                 (< n 682)
                 (equal (len exps) (len values)))
            (nrm-mem-holds 0 (append values (list v)) (append exps (list x))
                           (nrm-slot-put n (nrm-record v x) mem)))
   :hints (("Goal" :use ((:instance nrm-mem-holds-one-more (j 0)))
            :in-theory (disable nrm-mem-holds-one-more)))))

(nrm-step-lemma 9                                        ; RESULT
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 1                                        ; CAPTURE
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off nrm-mem-holds-one-more)))))
; a state's lemma under a further condition
(defmacro nrm-step-lemma-when (k tag extra &key hints)
  `(defthm ,(intern-in-package-of-symbol
             (concatenate 'string "NRM-INV-STEP-" (coerce (explode-atom k 10) 'string)
                          "-" (symbol-name tag))
             'nrm-inv)
     (implies (and (nrm-state-p (nrm-st)) (nrm-input-p (nrm-in))
                   (equal state ,k)
                   ,extra
                   (nrm-inv values exps count (nrm-st)))
              (nrm-inv (nrm-values-next max values (nrm-st) (nrm-in))
                       (nrm-exps-next max exps (nrm-st) (nrm-in))
                       (nrm-count-next max count (nrm-st) (nrm-in))
                       (nrm-next max (nrm-st) (nrm-in))))
     :hints ,hints
     :rule-classes nil))

(nrm-step-lemma 3                                        ; SELECT_EVAL
  :hints (("Goal" :use ((:instance nrm-scan-candidate-at-row (i scan))
                        (:instance nrm-any-nonzero-at-row (i scan)))
           :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma 5                                        ; FIND_ISSUE
  :hints (("Goal" :in-theory (e/d (nrm-step-on nrm-shift-compute) (nrm-step-off)))))
(nrm-step-lemma 8                                        ; WRITE_ISSUE
  :hints (("Goal" :in-theory (e/d (nrm-step-on nrm-shift-compute) (nrm-step-off)))))
(nrm-step-lemma-when 6 working (not (equal sstate 5))     ; SHIFT_WAIT, the shifter working
  :hints (("Goal" :in-theory (e/d (nrm-step-on) (nrm-step-off)))))
(nrm-step-lemma-when 6 find (and (equal sstate 5) (equal client 0))   ; a FIND answer
  :hints (("Goal" :use ((:instance nrm-fits-at-row (i scan) (e cand))
                        (:instance nrm-rows-p-nth (i scan))
                        (:instance nrm-select-exponent-when-up-loop-ends (c cand))
                        (:instance nrm-exponent-up-of-not-fitting (c cand)))
           :in-theory (e/d (nrm-step-on ssv-i16-p)
                           (nrm-step-off nrm-exponent-up-of-not-fitting nrm-rows-p-nth
                            nrm-exponent-up-of-fitting nrm-exponent-up-skips)))))
(nrm-step-lemma-when 6 write (and (equal sstate 5) (equal client 1))  ; a WRITE answer
  :hints (("Goal" :in-theory (e/d (nrm-step-on ssv-i16-p) (nrm-step-off)))))

; ---------------------------------------------------------------------------
; The states together.
; ---------------------------------------------------------------------------
(local
 (defthm nrm-inv-names-a-state
   (implies (and (nrm-state-p (nrm-st))
                 (nrm-inv values exps count (nrm-st)))
            (and (or (equal state 0) (equal state 1) (equal state 2) (equal state 3)
                     (equal state 4) (equal state 5) (equal state 6) (equal state 7)
                     (equal state 8) (equal state 9) (equal state 10) (equal state 11)
                     (equal state 12) (equal state 15))
                 (or (equal client 0) (equal client 1))))
   :hints (("Goal" :in-theory '(nrm-inv nrm-state-p bitp car-cons cdr-cons
                                (:e eqlablep) eql)))
   :rule-classes nil))
(defthm nrm-inv-of-next
  (implies (and (nrm-state-p (nrm-st)) (nrm-input-p (nrm-in))
                (nrm-inv values exps count (nrm-st)))
           (nrm-inv (nrm-values-next max values (nrm-st) (nrm-in))
                    (nrm-exps-next max exps (nrm-st) (nrm-in))
                    (nrm-count-next max count (nrm-st) (nrm-in))
                    (nrm-next max (nrm-st) (nrm-in))))
  :hints (("Goal"
           :use ((:instance nrm-inv-names-a-state)
                 (:instance nrm-inv-step-0) (:instance nrm-inv-step-1)
                 (:instance nrm-inv-step-2) (:instance nrm-inv-step-3)
                 (:instance nrm-inv-step-4) (:instance nrm-inv-step-5)
                 (:instance nrm-inv-step-6-working) (:instance nrm-inv-step-6-find)
                 (:instance nrm-inv-step-6-write)
                 (:instance nrm-inv-step-7) (:instance nrm-inv-step-8)
                 (:instance nrm-inv-step-9) (:instance nrm-inv-step-10)
                 (:instance nrm-inv-step-11) (:instance nrm-inv-step-12)
                 (:instance nrm-inv-step-15))
           :in-theory nil))
  :rule-classes nil)

; ONE CLOCK CYCLE: the edge, or the reset.
(defthm nrm-inv-of-cycle
  (implies (and (nrm-state-p (nrm-st)) (nrm-input-p (nrm-in))
                (nrm-inv values exps count (nrm-st)))
           (nrm-inv (nrm-values-next max values (nrm-st) (nrm-in))
                    (nrm-exps-next max exps (nrm-st) (nrm-in))
                    (nrm-count-next max count (nrm-st) (nrm-in))
                    (nrm-cycle max release (nrm-st) (nrm-in))))
  :hints (("Goal" :use ((:instance nrm-inv-of-next)
                        (:instance nrm-inv-of-reset
                                   (values (nrm-values-next max values (nrm-st) (nrm-in)))
                                   (exps (nrm-exps-next max exps (nrm-st) (nrm-in)))
                                   (count (nrm-count-next max count (nrm-st) (nrm-in)))
                                   (st (nrm-next max (nrm-st) (nrm-in)))))
           :in-theory '(nrm-cycle)))
  :rule-classes nil)

; ---------------------------------------------------------------------------
; WHAT AN OFFERED RESULT IS.  In the RESULT state the result registers hold
; row `count` of the specification's normalization of the accepted rows.
; ---------------------------------------------------------------------------
(defthm nrm-inv-gives-the-result
  (implies (and (nrm-inv values exps count (nrm-st))
                (equal state 9))
           (b* ((normalized (ssv-normalize-mixed values exps)))
             (and (member rows '(128 256 682))
                  (nrm-rows-p values exps)
                  (equal (len values) rows)
                  (natp count) (< count rows)
                  (equal ridx count)                               ; result_row_index_o
                  (equal rexp (car normalized))                    ; result_exponent_o
                  (equal rman (nth count (cdr normalized)))        ; result_mantissa_o
                  (equal rlast (if (equal count (- rows 1)) 1 0))))) ; result_last_o
  :hints (("Goal" :in-theory (e/d (nrm-inv ssv-normalize-mixed)
                                  (nrm-step-off nrm-shift-pending))))
  :rule-classes nil)
; In the CAPTURE state the rows accepted so far are fewer than the job's,
; and the capture index is their number.
(defthm nrm-inv-in-capture
  (implies (and (nrm-inv values exps count (nrm-st))
                (equal state 1))
           (and (member rows '(128 256 682))
                (nrm-rows-p values exps)
                (equal cap (len values))
                (< (len values) rows)
                (equal count 0)))
  :hints (("Goal" :in-theory (e/d (nrm-inv) (nrm-step-off nrm-shift-pending))))
  :rule-classes nil)
; In the DONE state every row has been accepted and every result given.
(defthm nrm-inv-when-done
  (implies (and (nrm-inv values exps count (nrm-st))
                (equal state 10))
           (and (member rows '(128 256 682))
                (nrm-rows-p values exps)
                (equal (len values) rows)
                (equal count rows)))
  :hints (("Goal" :in-theory (e/d (nrm-inv) (nrm-step-off nrm-shift-pending))))
  :rule-classes nil)
(value-triple (cw "~%NRM-INV proved~%"))
