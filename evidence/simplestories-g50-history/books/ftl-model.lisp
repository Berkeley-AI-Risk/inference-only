; ftl-model.lisp: an ACL2 model of one four-bank multiplier tile for one clock
; edge (prefix ftl-).
;
; Source: base/a7p-rtl/project/cluster-tile.sv, module
; board1_projection_tile16 (ONE multiplier, board1_w10_a16_mul_exact of
; cluster-mul.sv, time-shared over sixteen rows), instantiated as
; u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile[t].u_tile,
; t = 0..3 (cluster-engine.sv l.118-135).  Line numbers below are of
; cluster-tile.sv unless said otherwise.
;
; Conventions.
; - Every register and port is an integer.  A register or port the RTL
;   declares "signed" is held as a signed integer (activation_q, weight_q,
;   product_q, the accumulator entries, the exponent_q entries, dot_o,
;   exponent_o; the inputs activation_i and metadata_exponent_i); every other
;   one is a natural number below 2^width.  A 1-bit signal is 0 or 1 and is
;   tested with (equal x 1).
; - Wherever the RTL truncates or extends, the model says so with loghead or
;   logext (see each function).
; - One clock edge: (ftl-next st in) is the state after the edge, from the
;   state st and the input port values in, both observed before the edge.
;   The per-register functions ftl-next-<reg> take only the values that
;   register's next value reads, so a statement about one register needs
;   only its own inputs.
; - The asynchronous reset (l.87-88) is not modelled: every statement using
;   this model is made with the child reset released (machine_release_q = 3,
;   root_terminal = 0, reset_n = 1 in fb-window).
;
; State layout (ftl-mk-st, 25 fields, in this order; see STATEMENTS-tile.md):
;   busy slice_busy_q 1, slice slice_q 4, bfirst beat_first_q 1,
;   blast beat_last_q 1, opv op_valid_q 1, opg op_group_q 4, opf op_first_q 1,
;   opl op_last_q 1, pv product_valid_q 1, pg product_group_q 4,
;   pf product_first_q 1, pl product_last_q 1, lanes valid_lanes_q 5,
;   tail weight_tail_q 150, act activation_q 16 signed, wq weight_q[0] 10
;   signed, pq product_q[0] 26 signed,
;   acc  g_lane[0].accumulator_q[0:15]: list of 16 entries, 35 signed each,
;   mult multiplier_q[0:15]: list of 16 entries, 16 unsigned each,
;   mexp exponent_q[0:15]: list of 16 entries, 8 signed each,
;   dot dot_o 35 signed, mo multiplier_o 16, eo exponent_o 8 signed,
;   done done_o 1, fault fault_o 1.
; Input layout (ftl-mk-in, 14 fields):
;   kill kill_i 1, begin begin_i 1, vlanes valid_lanes_i 5, accept accept_i 1,
;   first first_i 1, last last_i 1, actin activation_i 16 signed,
;   weights weights_i 160, mw metadata_write_i 1, mlane metadata_lane_i 4,
;   mmult metadata_multiplier_i 16, mexpin metadata_exponent_i 8 signed,
;   read read_i 1, rlane read_lane_i 4.
; Output ports: dot_o, multiplier_o, exponent_o, done_o, fault_o are
; registers; ftl-out-* return them.
(in-package "SV")
(include-book "ihs/basic-definitions" :dir :system)

; ---------------------------------------------------------------------------
; 1. Shared wires.
; ---------------------------------------------------------------------------
; kill_i || begin_i: the branch that clears every valid tag (l.96-104).
(defun ftl-clr (kill begin)
  (or (equal kill 1) (equal begin 1)))

; wire issue = (accept_i || slice_busy_q) && !kill_i && !begin_i  (l.39)
(defun ftl-issue (kill begin accept busy)
  (if (and (or (equal accept 1) (equal busy 1))
           (not (equal kill 1)) (not (equal begin 1)))
      1
    0))

; weights_i[r*10 +: 10], unsigned (l.46)
(defun ftl-weight-row (r weights)
  (loghead 10 (logtail (* 10 r) weights)))

; bad_weight[r] = (weights_i[r*10 +: 10] == 10'h200) ||
;                 ((r >= valid_lanes_q) && (weights_i[r*10 +: 10] != 10'd0))  (l.45-48)
(defun ftl-bad-row (r weights lanes)
  (or (equal (ftl-weight-row r weights) 512)
      (and (>= r lanes) (not (equal (ftl-weight-row r weights) 0)))))

; |bad_weight over rows 0..15 (l.124)
(defun ftl-bad-weight (weights lanes)
  (or (ftl-bad-row 0 weights lanes) (ftl-bad-row 1 weights lanes)
      (ftl-bad-row 2 weights lanes) (ftl-bad-row 3 weights lanes)
      (ftl-bad-row 4 weights lanes) (ftl-bad-row 5 weights lanes)
      (ftl-bad-row 6 weights lanes) (ftl-bad-row 7 weights lanes)
      (ftl-bad-row 8 weights lanes) (ftl-bad-row 9 weights lanes)
      (ftl-bad-row 10 weights lanes) (ftl-bad-row 11 weights lanes)
      (ftl-bad-row 12 weights lanes) (ftl-bad-row 13 weights lanes)
      (ftl-bad-row 14 weights lanes) (ftl-bad-row 15 weights lanes)))

; The multiplier u_mul (cluster-tile.sv l.57-58; cluster-mul.sv l.22-24,
; 61-66, the behavioural branch: BOARD1_GW5_DSP is not defined).
; weight_operand = sext27(weight_i), activation_operand = sext18(activation_i),
; behavioral_product (45 bits) = their signed product, dsp_product = sext48
; of it, product_o = dsp_product[25:0], a signed 26-bit wire.  As a signed
; integer (wq a signed 10-bit and act a signed 16-bit integer):
(defun ftl-mul (wq act)
  (logext 26 (* (logext 27 wq) (logext 18 act))))

; next_sum (36 bits, l.53-56): product_first_q ? sext36(product_q)
;   : sext36(previous_sum) + sext36(product_q); prev is the signed 35-bit
; previous_sum = accumulator_q[accumulator_address].
(defun ftl-sum (pf pq prev)
  (logext 36 (if (equal pf 1) pq (+ prev pq))))

; overflow = next_sum[35] != next_sum[34]  (l.60)
(defun ftl-overflow (pf pq prev)
  (not (equal (logbitp 35 (ftl-sum pf pq prev))
              (logbitp 34 (ftl-sum pf pq prev)))))

; ---------------------------------------------------------------------------
; 2. One function per register (or memory entry): its value after the edge.
; ---------------------------------------------------------------------------
; slice_busy_q (l.97, 106-111)
(defun ftl-next-busy (kill begin accept busy slice)
  (cond ((ftl-clr kill begin) 0)
        ((equal accept 1) 1)
        ((equal busy 1) (if (equal slice 15) 0 busy))
        (t busy)))
; slice_q (l.97, 107, 111): a 4-bit increment
(defun ftl-next-slice (kill begin accept busy slice)
  (cond ((ftl-clr kill begin) 0)
        ((equal accept 1) 1)
        ((equal busy 1) (if (equal slice 15) slice (loghead 4 (+ slice 1))))
        (t slice)))
; beat_first_q, beat_last_q (l.98, 108)
(defun ftl-next-bfirst (kill begin accept first bfirst)
  (cond ((ftl-clr kill begin) 0) ((equal accept 1) first) (t bfirst)))
(defun ftl-next-blast (kill begin accept last blast)
  (cond ((ftl-clr kill begin) 0) ((equal accept 1) last) (t blast)))
; op_valid_q <= issue (l.99, 113)
(defun ftl-next-opv (kill begin accept busy)
  (if (ftl-clr kill begin) 0 (ftl-issue kill begin accept busy)))
; op_group_q, op_first_q, op_last_q (l.100-101, 115-119)
(defun ftl-next-opg (kill begin accept busy slice opg)
  (cond ((ftl-clr kill begin) 0)
        ((equal (ftl-issue kill begin accept busy) 1)
         (if (equal accept 1) 0 slice))
        (t opg)))
(defun ftl-next-opf (kill begin accept busy first bfirst opf)
  (cond ((ftl-clr kill begin) 0)
        ((equal (ftl-issue kill begin accept busy) 1)
         (if (equal accept 1) first bfirst))
        (t opf)))
(defun ftl-next-opl (kill begin accept busy last blast opl)
  (cond ((ftl-clr kill begin) 0)
        ((equal (ftl-issue kill begin accept busy) 1)
         (if (equal accept 1) last blast))
        (t opl)))
; product_valid_q <= op_valid_q and the three product tags (l.99-102, 114, 120-122)
(defun ftl-next-pv (kill begin opv) (if (ftl-clr kill begin) 0 opv))
(defun ftl-next-pg (kill begin opg) (if (ftl-clr kill begin) 0 opg))
(defun ftl-next-pf (kill begin opf) (if (ftl-clr kill begin) 0 opf))
(defun ftl-next-pl (kill begin opl) (if (ftl-clr kill begin) 0 opl))
; valid_lanes_q: loaded only by begin_i (l.104)
(defun ftl-next-lanes (begin vlanes lanes)
  (if (equal begin 1) vlanes lanes))
; done_o: assigned on every edge outside the clear branch from the product
; stage alone, so it is a one-edge pulse, not a sticky flag (l.103, 123)
(defun ftl-next-done (kill begin pv pl pg)
  (if (ftl-clr kill begin)
      0
    (if (and (equal pv 1) (equal pl 1) (equal pg 15)) 1 0)))
; fault_o (l.103, 124-126); prev = accumulator_q[accumulator_address]
(defun ftl-fault-set (accept weights lanes actin busy read opv pv pf pq prev)
  (or (and (equal accept 1)
           (or (ftl-bad-weight weights lanes) (equal actin -32768)
               (equal busy 1)))
      (and (equal read 1) (or (equal busy 1) (equal opv 1) (equal pv 1)))
      (and (equal pv 1) (ftl-overflow pf pq prev))))
(defun ftl-next-fault (kill begin accept weights lanes actin busy read opv pv
                            pf pq prev fault)
  (cond ((ftl-clr kill begin) 0)
        ((ftl-fault-set accept weights lanes actin busy read opv pv pf pq prev) 1)
        (t fault)))
; weight_q[0] <= accept_i ? weights_i[9:0] : weight_tail_q[9:0]  on issue (l.62-63)
(defun ftl-next-wq (kill begin accept busy weights tail wq)
  (if (equal (ftl-issue kill begin accept busy) 1)
      (if (equal accept 1)
          (logext 10 (loghead 10 weights))
        (logext 10 (loghead 10 tail)))
    wq))
; product_q[0] <= product  when op_valid_q (l.64); prod is the multiplier output
(defun ftl-next-pq (opv prod pq) (if (equal opv 1) prod pq))
; activation_q <= activation_i on accept (l.72-73); not gated by kill/begin
(defun ftl-next-act (accept actin act) (if (equal accept 1) actin act))
; weight_tail_q <= weights_i[159:10] on accept, else {10'd0, weight_tail_q[149:10]}
; while busy (l.74-75); not gated by kill/begin
(defun ftl-next-tail (accept busy weights tail)
  (cond ((equal accept 1) (loghead 150 (logtail 10 weights)))
        ((equal busy 1) (loghead 140 (logtail 10 tail)))
        (t tail)))
; accumulator_q[product_group_q] <= next_sum[34:0]  when
; product_valid_q && !kill_i && !begin_i && !read_i (l.65-66).  With read_i = 0
; the address is product_group_q, so the entry written is entry pg and the
; previous sum is that entry's own value (old).
(defun ftl-acc-write-p (i kill begin read pv pg)
  (and (equal pv 1) (not (ftl-clr kill begin)) (not (equal read 1))
       (equal pg i)))
(defun ftl-next-acc-entry (i kill begin read pv pg pf pq old)
  (if (ftl-acc-write-p i kill begin read pv pg)
      (logext 35 (ftl-sum pf pq old))
    old))
; multiplier_q[lane], exponent_q[lane] <= metadata  on metadata_write_i (l.76-79)
(defun ftl-next-bank-entry (i mw mlane val old)
  (if (and (equal mw 1) (equal mlane i)) val old))
; dot_o <= read_dot[0] = accumulator_q[read_lane_i] (the address is
; read_lane_i when read_i), multiplier_o, exponent_o <= *_q[read_lane_i]
; on read_i (l.42, 52, 59, 80-84)
(defun ftl-next-read (read entry old) (if (equal read 1) entry old))

; ---------------------------------------------------------------------------
; 3. State and input records.
; ---------------------------------------------------------------------------
(defun ftl-mk-st (busy slice bfirst blast opv opg opf opl pv pg pf pl lanes
                       tail act wq pq acc mult mexp dot mo eo done fault)
  (list busy slice bfirst blast opv opg opf opl pv pg pf pl lanes
        tail act wq pq acc mult mexp dot mo eo done fault))
(defun ftl-busy (s) (nth 0 s))    (defun ftl-slice (s) (nth 1 s))
(defun ftl-bfirst (s) (nth 2 s))  (defun ftl-blast (s) (nth 3 s))
(defun ftl-opv (s) (nth 4 s))     (defun ftl-opg (s) (nth 5 s))
(defun ftl-opf (s) (nth 6 s))     (defun ftl-opl (s) (nth 7 s))
(defun ftl-pv (s) (nth 8 s))      (defun ftl-pg (s) (nth 9 s))
(defun ftl-pf (s) (nth 10 s))     (defun ftl-pl (s) (nth 11 s))
(defun ftl-lanes (s) (nth 12 s))  (defun ftl-tail (s) (nth 13 s))
(defun ftl-act (s) (nth 14 s))    (defun ftl-wq (s) (nth 15 s))
(defun ftl-pq (s) (nth 16 s))     (defun ftl-acc (s) (nth 17 s))
(defun ftl-mult (s) (nth 18 s))   (defun ftl-mexp (s) (nth 19 s))
(defun ftl-dot (s) (nth 20 s))    (defun ftl-mo (s) (nth 21 s))
(defun ftl-eo (s) (nth 22 s))     (defun ftl-done (s) (nth 23 s))
(defun ftl-fault (s) (nth 24 s))

(defun ftl-mk-in (kill begin vlanes accept first last actin weights mw mlane
                       mmult mexpin read rlane)
  (list kill begin vlanes accept first last actin weights mw mlane mmult
        mexpin read rlane))
(defun ftl-kill (i) (nth 0 i))    (defun ftl-begin (i) (nth 1 i))
(defun ftl-vlanes (i) (nth 2 i))  (defun ftl-accept (i) (nth 3 i))
(defun ftl-first (i) (nth 4 i))   (defun ftl-last (i) (nth 5 i))
(defun ftl-actin (i) (nth 6 i))   (defun ftl-weights (i) (nth 7 i))
(defun ftl-mw (i) (nth 8 i))      (defun ftl-mlane (i) (nth 9 i))
(defun ftl-mmult (i) (nth 10 i))  (defun ftl-mexpin (i) (nth 11 i))
(defun ftl-read (i) (nth 12 i))   (defun ftl-rlane (i) (nth 13 i))

; The three memories, entry by entry (entry i of the list is element i of
; the RTL array).
(defun ftl-acc-next-list (i lst kill begin read pv pg pf pq)
  (if (atom lst)
      nil
    (cons (ftl-next-acc-entry i kill begin read pv pg pf pq (car lst))
          (ftl-acc-next-list (+ 1 i) (cdr lst) kill begin read pv pg pf pq))))
(defun ftl-bank-next-list (i lst mw mlane val)
  (if (atom lst)
      nil
    (cons (ftl-next-bank-entry i mw mlane val (car lst))
          (ftl-bank-next-list (+ 1 i) (cdr lst) mw mlane val))))

; previous_sum = accumulator_q[read_i ? read_lane_i : product_group_q] (l.42, 52)
(defun ftl-prev (st in)
  (nth (if (equal (ftl-read in) 1) (ftl-rlane in) (ftl-pg st)) (ftl-acc st)))

; ---------------------------------------------------------------------------
; 4. One clock edge of the tile.
; ---------------------------------------------------------------------------
(defun ftl-next (st in)
  (let ((kill (ftl-kill in)) (begin (ftl-begin in)) (accept (ftl-accept in))
        (busy (ftl-busy st)) (slice (ftl-slice st)))
    (ftl-mk-st
     (ftl-next-busy kill begin accept busy slice)
     (ftl-next-slice kill begin accept busy slice)
     (ftl-next-bfirst kill begin accept (ftl-first in) (ftl-bfirst st))
     (ftl-next-blast kill begin accept (ftl-last in) (ftl-blast st))
     (ftl-next-opv kill begin accept busy)
     (ftl-next-opg kill begin accept busy slice (ftl-opg st))
     (ftl-next-opf kill begin accept busy (ftl-first in) (ftl-bfirst st) (ftl-opf st))
     (ftl-next-opl kill begin accept busy (ftl-last in) (ftl-blast st) (ftl-opl st))
     (ftl-next-pv kill begin (ftl-opv st))
     (ftl-next-pg kill begin (ftl-opg st))
     (ftl-next-pf kill begin (ftl-opf st))
     (ftl-next-pl kill begin (ftl-opl st))
     (ftl-next-lanes begin (ftl-vlanes in) (ftl-lanes st))
     (ftl-next-tail accept busy (ftl-weights in) (ftl-tail st))
     (ftl-next-act accept (ftl-actin in) (ftl-act st))
     (ftl-next-wq kill begin accept busy (ftl-weights in) (ftl-tail st) (ftl-wq st))
     (ftl-next-pq (ftl-opv st) (ftl-mul (ftl-wq st) (ftl-act st)) (ftl-pq st))
     (ftl-acc-next-list 0 (ftl-acc st) kill begin (ftl-read in) (ftl-pv st)
                        (ftl-pg st) (ftl-pf st) (ftl-pq st))
     (ftl-bank-next-list 0 (ftl-mult st) (ftl-mw in) (ftl-mlane in) (ftl-mmult in))
     (ftl-bank-next-list 0 (ftl-mexp st) (ftl-mw in) (ftl-mlane in) (ftl-mexpin in))
     (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-acc st)) (ftl-dot st))
     (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-mult st)) (ftl-mo st))
     (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-mexp st)) (ftl-eo st))
     (ftl-next-done kill begin (ftl-pv st) (ftl-pl st) (ftl-pg st))
     (ftl-next-fault kill begin accept (ftl-weights in) (ftl-lanes st)
                     (ftl-actin in) busy (ftl-read in) (ftl-opv st) (ftl-pv st)
                     (ftl-pf st) (ftl-pq st) (ftl-prev st in) (ftl-fault st)))))

; The output ports (all five are registers).
(defun ftl-out-dot (st) (ftl-dot st))
(defun ftl-out-multiplier (st) (ftl-mo st))
(defun ftl-out-exponent (st) (ftl-eo st))
(defun ftl-out-done (st) (ftl-done st))
(defun ftl-out-fault (st) (ftl-fault st))

; ---------------------------------------------------------------------------
; 5. Facts about the records.
; ---------------------------------------------------------------------------
(defthm ftl-fields-of-mk-st
  (let ((s (ftl-mk-st busy slice bfirst blast opv opg opf opl pv pg pf pl lanes
                      tail act wq pq acc mult mexp dot mo eo done fault)))
    (and (equal (ftl-busy s) busy) (equal (ftl-slice s) slice)
         (equal (ftl-bfirst s) bfirst) (equal (ftl-blast s) blast)
         (equal (ftl-opv s) opv) (equal (ftl-opg s) opg)
         (equal (ftl-opf s) opf) (equal (ftl-opl s) opl)
         (equal (ftl-pv s) pv) (equal (ftl-pg s) pg)
         (equal (ftl-pf s) pf) (equal (ftl-pl s) pl)
         (equal (ftl-lanes s) lanes) (equal (ftl-tail s) tail)
         (equal (ftl-act s) act) (equal (ftl-wq s) wq) (equal (ftl-pq s) pq)
         (equal (ftl-acc s) acc) (equal (ftl-mult s) mult)
         (equal (ftl-mexp s) mexp) (equal (ftl-dot s) dot)
         (equal (ftl-mo s) mo) (equal (ftl-eo s) eo)
         (equal (ftl-done s) done) (equal (ftl-fault s) fault))))
(defthm ftl-fields-of-mk-in
  (let ((i (ftl-mk-in kill begin vlanes accept first last actin weights mw mlane
                      mmult mexpin read rlane)))
    (and (equal (ftl-kill i) kill) (equal (ftl-begin i) begin)
         (equal (ftl-vlanes i) vlanes) (equal (ftl-accept i) accept)
         (equal (ftl-first i) first) (equal (ftl-last i) last)
         (equal (ftl-actin i) actin) (equal (ftl-weights i) weights)
         (equal (ftl-mw i) mw) (equal (ftl-mlane i) mlane)
         (equal (ftl-mmult i) mmult) (equal (ftl-mexpin i) mexpin)
         (equal (ftl-read i) read) (equal (ftl-rlane i) rlane))))

; A state record is the record of its fields.
(defun ftl-st-p (s)
  (equal s (ftl-mk-st (ftl-busy s) (ftl-slice s) (ftl-bfirst s) (ftl-blast s)
                      (ftl-opv s) (ftl-opg s) (ftl-opf s) (ftl-opl s)
                      (ftl-pv s) (ftl-pg s) (ftl-pf s) (ftl-pl s) (ftl-lanes s)
                      (ftl-tail s) (ftl-act s) (ftl-wq s) (ftl-pq s) (ftl-acc s)
                      (ftl-mult s) (ftl-mexp s) (ftl-dot s) (ftl-mo s) (ftl-eo s)
                      (ftl-done s) (ftl-fault s))))
(defthm ftl-st-p-of-mk-st
  (ftl-st-p (ftl-mk-st busy slice bfirst blast opv opg opf opl pv pg pf pl lanes
                       tail act wq pq acc mult mexp dot mo eo done fault))
  :hints (("Goal" :in-theory (e/d (ftl-st-p) (ftl-mk-st)))))
(defthm ftl-st-p-of-next
  (ftl-st-p (ftl-next st in))
  :hints (("Goal" :in-theory (e/d (ftl-next) (ftl-mk-st ftl-st-p)))))

(deftheory ftl-field-functions
  '(ftl-busy ftl-slice ftl-bfirst ftl-blast ftl-opv ftl-opg ftl-opf ftl-opl
    ftl-pv ftl-pg ftl-pf ftl-pl ftl-lanes ftl-tail ftl-act ftl-wq ftl-pq
    ftl-acc ftl-mult ftl-mexp ftl-dot ftl-mo ftl-eo ftl-done ftl-fault))

; Two state records with the same 25 fields are equal.  The step books use
; this to state "every register equals the model next" as one equality.
(defthm ftl-st-equal-by-fields
  (implies (and (ftl-st-p x) (ftl-st-p y)
                (equal (ftl-busy x) (ftl-busy y)) (equal (ftl-slice x) (ftl-slice y))
                (equal (ftl-bfirst x) (ftl-bfirst y)) (equal (ftl-blast x) (ftl-blast y))
                (equal (ftl-opv x) (ftl-opv y)) (equal (ftl-opg x) (ftl-opg y))
                (equal (ftl-opf x) (ftl-opf y)) (equal (ftl-opl x) (ftl-opl y))
                (equal (ftl-pv x) (ftl-pv y)) (equal (ftl-pg x) (ftl-pg y))
                (equal (ftl-pf x) (ftl-pf y)) (equal (ftl-pl x) (ftl-pl y))
                (equal (ftl-lanes x) (ftl-lanes y)) (equal (ftl-tail x) (ftl-tail y))
                (equal (ftl-act x) (ftl-act y)) (equal (ftl-wq x) (ftl-wq y))
                (equal (ftl-pq x) (ftl-pq y)) (equal (ftl-acc x) (ftl-acc y))
                (equal (ftl-mult x) (ftl-mult y)) (equal (ftl-mexp x) (ftl-mexp y))
                (equal (ftl-dot x) (ftl-dot y)) (equal (ftl-mo x) (ftl-mo y))
                (equal (ftl-eo x) (ftl-eo y)) (equal (ftl-done x) (ftl-done y))
                (equal (ftl-fault x) (ftl-fault y)))
           (equal x y))
  :hints (("Goal" :use ((:instance ftl-st-p (s x)) (:instance ftl-st-p (s y)))
           :in-theory (disable ftl-mk-st ftl-st-p ftl-field-functions)))
  :rule-classes nil)

; Entry j of a memory after the edge.
(defun ftl-list-ind (i j lst)
  (if (or (zp j) (atom lst))
      (list i j lst)
    (ftl-list-ind (+ 1 i) (1- j) (cdr lst))))
(defthm ftl-nth-of-acc-next-list
  (implies (and (natp i) (natp j) (< j (len lst)))
           (equal (nth j (ftl-acc-next-list i lst kill begin read pv pg pf pq))
                  (ftl-next-acc-entry (+ i j) kill begin read pv pg pf pq
                                      (nth j lst))))
  :hints (("Goal" :induct (ftl-list-ind i j lst)
           :in-theory (disable ftl-next-acc-entry))))
(defthm ftl-nth-of-bank-next-list
  (implies (and (natp i) (natp j) (< j (len lst)))
           (equal (nth j (ftl-bank-next-list i lst mw mlane val))
                  (ftl-next-bank-entry (+ i j) mw mlane val (nth j lst))))
  :hints (("Goal" :induct (ftl-list-ind i j lst)
           :in-theory (disable ftl-next-bank-entry))))
(defthm ftl-len-of-acc-next-list
  (equal (len (ftl-acc-next-list i lst kill begin read pv pg pf pq)) (len lst)))
(defthm ftl-len-of-bank-next-list
  (equal (len (ftl-bank-next-list i lst mw mlane val)) (len lst)))

; ---------------------------------------------------------------------------
; 6. The fields of the next state (rewrite rules; ftl-next can stay closed).
; ---------------------------------------------------------------------------
(deftheory ftl-next-functions
  '(ftl-next-busy ftl-next-slice ftl-next-bfirst ftl-next-blast ftl-next-opv
    ftl-next-opg ftl-next-opf ftl-next-opl ftl-next-pv ftl-next-pg ftl-next-pf
    ftl-next-pl ftl-next-lanes ftl-next-tail ftl-next-act ftl-next-wq
    ftl-next-pq ftl-acc-next-list ftl-bank-next-list ftl-next-read
    ftl-next-done ftl-next-fault ftl-prev ftl-mul))
(defthm ftl-fields-of-next
  (let ((n (ftl-next st in)))
    (and (equal (ftl-busy n) (ftl-next-busy (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                            (ftl-busy st) (ftl-slice st)))
         (equal (ftl-slice n) (ftl-next-slice (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                              (ftl-busy st) (ftl-slice st)))
         (equal (ftl-bfirst n) (ftl-next-bfirst (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                                (ftl-first in) (ftl-bfirst st)))
         (equal (ftl-blast n) (ftl-next-blast (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                              (ftl-last in) (ftl-blast st)))
         (equal (ftl-opv n) (ftl-next-opv (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                          (ftl-busy st)))
         (equal (ftl-opg n) (ftl-next-opg (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                          (ftl-busy st) (ftl-slice st) (ftl-opg st)))
         (equal (ftl-opf n) (ftl-next-opf (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                          (ftl-busy st) (ftl-first in) (ftl-bfirst st)
                                          (ftl-opf st)))
         (equal (ftl-opl n) (ftl-next-opl (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                          (ftl-busy st) (ftl-last in) (ftl-blast st)
                                          (ftl-opl st)))
         (equal (ftl-pv n) (ftl-next-pv (ftl-kill in) (ftl-begin in) (ftl-opv st)))
         (equal (ftl-pg n) (ftl-next-pg (ftl-kill in) (ftl-begin in) (ftl-opg st)))
         (equal (ftl-pf n) (ftl-next-pf (ftl-kill in) (ftl-begin in) (ftl-opf st)))
         (equal (ftl-pl n) (ftl-next-pl (ftl-kill in) (ftl-begin in) (ftl-opl st)))
         (equal (ftl-lanes n) (ftl-next-lanes (ftl-begin in) (ftl-vlanes in) (ftl-lanes st)))
         (equal (ftl-tail n) (ftl-next-tail (ftl-accept in) (ftl-busy st) (ftl-weights in)
                                            (ftl-tail st)))
         (equal (ftl-act n) (ftl-next-act (ftl-accept in) (ftl-actin in) (ftl-act st)))
         (equal (ftl-wq n) (ftl-next-wq (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                        (ftl-busy st) (ftl-weights in) (ftl-tail st)
                                        (ftl-wq st)))
         (equal (ftl-pq n) (ftl-next-pq (ftl-opv st) (ftl-mul (ftl-wq st) (ftl-act st))
                                        (ftl-pq st)))
         (equal (ftl-acc n) (ftl-acc-next-list 0 (ftl-acc st) (ftl-kill in) (ftl-begin in)
                                               (ftl-read in) (ftl-pv st) (ftl-pg st)
                                               (ftl-pf st) (ftl-pq st)))
         (equal (ftl-mult n) (ftl-bank-next-list 0 (ftl-mult st) (ftl-mw in) (ftl-mlane in)
                                                 (ftl-mmult in)))
         (equal (ftl-mexp n) (ftl-bank-next-list 0 (ftl-mexp st) (ftl-mw in) (ftl-mlane in)
                                                 (ftl-mexpin in)))
         (equal (ftl-dot n) (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-acc st))
                                           (ftl-dot st)))
         (equal (ftl-mo n) (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-mult st))
                                          (ftl-mo st)))
         (equal (ftl-eo n) (ftl-next-read (ftl-read in) (nth (ftl-rlane in) (ftl-mexp st))
                                          (ftl-eo st)))
         (equal (ftl-done n) (ftl-next-done (ftl-kill in) (ftl-begin in) (ftl-pv st)
                                            (ftl-pl st) (ftl-pg st)))
         (equal (ftl-fault n) (ftl-next-fault (ftl-kill in) (ftl-begin in) (ftl-accept in)
                                              (ftl-weights in) (ftl-lanes st) (ftl-actin in)
                                              (ftl-busy st) (ftl-read in) (ftl-opv st)
                                              (ftl-pv st) (ftl-pf st) (ftl-pq st)
                                              (ftl-prev st in) (ftl-fault st)))))
  :hints (("Goal" :in-theory (e/d (ftl-next)
                                  (ftl-mk-st ftl-next-functions ftl-field-functions
                                   ftl-kill ftl-begin ftl-vlanes ftl-accept ftl-first
                                   ftl-last ftl-actin ftl-weights ftl-mw ftl-mlane
                                   ftl-mmult ftl-mexpin ftl-read ftl-rlane))
           :do-not-induct t)))
(in-theory (disable ftl-next))

; ---------------------------------------------------------------------------
; 7. done_o is a one-edge pulse.
;
; ftl-next-done does not read done_o.  With the invariant ftl-pulse-inv (a
; slice 15 just issued leaves the slice counter idle), done_o is never 1 on
; two consecutive edges.  The invariant holds after any clearing edge (all
; tags 0) and is preserved by every edge, whatever the inputs.
; ---------------------------------------------------------------------------
(defun ftl-pulse-inv (st)
  (implies (and (equal (ftl-opv st) 1) (equal (ftl-opg st) 15))
           (not (equal (ftl-busy st) 1))))
(defthm ftl-pulse-inv-of-next
  (ftl-pulse-inv (ftl-next st in))
  :hints (("Goal" :in-theory (e/d (ftl-next-busy ftl-next-opv ftl-next-opg
                                   ftl-issue ftl-clr)
                                  (ftl-field-functions)))))
(defthm ftl-done-is-a-one-edge-pulse
  (implies (ftl-pulse-inv st)
           (let* ((s2 (ftl-next st in1))
                  (s3 (ftl-next s2 in2))
                  (s4 (ftl-next s3 in3)))
             (not (and (equal (ftl-done s3) 1) (equal (ftl-done s4) 1)))))
  :hints (("Goal" :in-theory (e/d (ftl-next-done ftl-next-pv ftl-next-pg
                                   ftl-next-pl ftl-next-opv ftl-next-opg
                                   ftl-issue ftl-clr)
                                  (ftl-field-functions ftl-pulse-inv-of-next))))
  :rule-classes nil)
