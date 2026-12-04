; THE RMS SERVICE AS AN ACL2 FUNCTION OF ONE CLOCK CYCLE.
;
; Private.  See ../interfaces/rms.md.
;
; (rmq-next max st in) is what a rising clock edge writes into the registers
; of the RTL module board1_fixed_vector_rmsnorm_service
; (fixed_vector_rmsnorm0/rtl/board1_fixed_vector_rmsnorm_service.sv), of its
; read-only memory's output register (board1_fixed_rmsnorm_rom.sv), of its
; square root (board0_exact_isqrt_u45_iterative.sv) and of its divider
; (board1_rmsnorm_bounded28_divider in board1_fixed_rmsnorm_arithmetic.sv),
; from the registers st and the inputs in of the cycle before the edge.  The
; service's vector normalizer is not part of it: its outputs are inputs
; here.  It is written from the RTL text, branch by branch, in the RTL's
; order of priority.  (rmq-cycle max release st in) is the state one cycle
; later: that, when the module's reset is released through the edge, and
; otherwise that with every register the reset reaches at its reset value.
;
; Nothing here is proved.  rmq-step proves that the registers of the
; instance u_machine.u_six_layers.u_datapath.u_rmsnorm follow rmq-cycle.
;
; REGISTERS.  A state is the list of the thirty-nine registers below, in
; this order, each as the natural number of its bits (a signed register is
; read with logext where the RTL's arithmetic reads it signed).
;
;    0 state_q            13 compute_cycles_q        26 isqrt response_result_o
;    1 layer_q            14 range_fault_o           27 isqrt response_fault_o
;    2 selector_q         15 vector_mem_q            28 divider busy_q
;    3 input_exponent_q   16 vector_read_q           29 divider iteration_q
;    4 capture_index_q    17 rom coefficient_o       30 divider negative_q
;    5 lane_index_q       18 rom multiplier_o        31 divider divide_by_zero_q
;    6 square_sum_q       19 rom tensor_exponent_o   32 divider divisor_q
;    7 radicand_q         20 isqrt busy_q            33 divider dividend_shift_q
;    8 rms_q              21 isqrt iteration_q       34 divider quotient_q
;    9 rms_normalized_q   22 isqrt radicand_shift_q  35 divider remainder_q
;   10 weight_product_q   23 isqrt remainder_q       36 divider response_valid_o
;   11 raw_q              24 isqrt root_q            37 divider response_result_o
;   12 raw_source_exponent_q  25 isqrt response_valid_o  38 divider response_fault_o
;
; INPUTS, in this order:
;    0 rst_n              8 input_valid_i        16 norm_result_valid
;    1 clear_i            9 input_row_index_i    17 norm_result_row
;    2 model_lock_i      10 input_mantissa_i     18 norm_done_valid
;    3 upstream_fault_i  11 input_last_i         19 norm_fault
;    4 start_valid_i     12 result_ready_i       20 the selected entry of norm_rom
;    5 fixed_layer_i     13 done_ready_i
;    6 fixed_norm_kind_i 14 norm_start_ready
;    7 input_exponent_i  15 norm_input_ready     21 the multiplier's product
; rst_n is the level the combinational logic sees in the cycle.  Input 20 is
; the 34-bit entry of the read-only memory at the address the service
; presents in the cycle, (rmq-rom-address st).  Input 21 is the 45-bit
; output behavioral_product of the shared multiplier (the product of the
; two operands the service selects in the cycle, rmq-dsp-a and rmq-dsp-b);
; rmq-mul-step proves that it is that product.
;
; max is the module parameter MAX_COMPUTE_CYCLES.
(in-package "ACL2")
(include-book "std/util/bstar" :dir :system)
(include-book "ihs/basic-definitions" :dir :system)
(set-ignore-ok t)

; the states of the service, as the RTL numbers them:
; IDLE 0, CAPTURE 1, SQUARE_READ 2, SQUARE_ACCUM 3, SQRT_PREP 4, SQRT_ISSUE 5,
; SQRT_WAIT 6, NORM_START 7, LANE_READ 8, DIV_ISSUE 9, DIV_WAIT 10,
; MUL_WEIGHT 11, MUL_SCALE 12, RAW_ISSUE 13, NORM_WAIT 14, FAULT 31

(defmacro rmq-with-state (st in body)
  `(b* (((list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc flt
               mem vrd coef mult texp
               sb sit srs srem sroot srv srr srf
               db dit dneg dz dsor dshift dq drem drv drr drf)
         ,st)
        ((list rst clear lock upfault startv flayer kind inexp inv inidx inman
               inlast resrdy donerdy nstartrdy ninrdy nresv nrow ndonev nfault
               entry bp)
         ,in))
     ,body))

; ---------------------------------------------------------------------------
; The capture memory vector_mem_q: 256 words of 16 bits; as one number,
; word 0 is in the highest bits.
; ---------------------------------------------------------------------------
(defun rmq-cell (i mem) (loghead 16 (logtail (* 16 (- 255 i)) mem)))
(defun rmq-cell-put (i word mem)
  (let ((lsb (* 16 (- 255 i))))
    (logapp lsb mem (logapp 16 word (logtail (+ lsb 16) mem)))))
; the read-only memory norm_rom: 3328 entries of 34 bits, entry 0 highest
(defun rmq-rom-entry (a rom) (loghead 34 (logtail (* 34 (- 3327 a)) rom)))

; ---------------------------------------------------------------------------
; Combinational signals of a cycle.
; ---------------------------------------------------------------------------
; interface_live
(defun rmq-live (max st in)
  (rmq-with-state st in
    (and (equal rst 1) (equal clear 0) (equal lock 1) (equal upfault 0)
         (equal flt 0) (< cc max))))
; rom_address
(defun rmq-rom-address (st)
  (rmq-with-state st nil
    (logior (loghead 12 (ash sel 8)) lane)))
; vector_write_enable, vector_read_enable
(defun rmq-vector-write (max st in)
  (rmq-with-state st in
    (and (equal inv 1)
         (rmq-live max st in) (equal state 1)                 ; input_ready_o
         (equal inidx cap)
         (not (equal inman 32768))
         (equal inlast (if (equal cap 255) 1 0)))))
(defun rmq-vector-read (st)
  (let ((state (nth 0 st)))
    (or (equal state 2) (equal state 8))))

; The shared multiplier (board1_fixed_elementwise_dsp_lane, behavioural
; branch): one signed 27 x 18 product of two selected operands.  The service
; selects mode 3 (the square) in SQUARE_ACCUM, mode 0 (weight times
; activation) in MUL_WEIGHT and, with activation 0, in every other state,
; and mode 4 (the wide product) in MUL_SCALE.
; selected_a and selected_b, as signed numbers
(defun rmq-dsp-a (st)
  (rmq-with-state st nil
    (cond ((equal state 3) (logext 16 vrd))
          ((equal state 12) (logext 26 wp))
          (t (logext 10 coef)))))
(defun rmq-dsp-b (st)
  (rmq-with-state st nil
    (cond ((equal state 3) (logext 16 vrd))
          ((equal state 11) (logext 16 rn))
          ((equal state 12) mult)
          (t 0))))
; behavioral_product, when the multiplier multiplies
(defun rmq-dsp (st)
  (loghead 45 (* (rmq-dsp-a st) (rmq-dsp-b st))))
; dsp_product0 (32 bits) and dsp_wide_product (48 bits), from the product bp
(defun rmq-product0 (st in)
  (rmq-with-state st in
    (cond ((equal state 3) (loghead 32 (logext 45 bp)))
          ((equal state 12) 0)
          (t (loghead 32 (logext 26 bp))))))
(defun rmq-wide (st in)
  (rmq-with-state st in
    (if (equal state 12) (loghead 48 (logext 45 bp)) 0)))

; mean_square_wide: square_sum_q / 256, rounded to nearest, ties to even
(defun rmq-mean-square (sum)
  (let* ((q (logtail 8 sum))
         (r (loghead 8 sum)))
    (+ q (if (or (> r 128) (and (equal r 128) (logbitp 0 q))) 1 0))))
; epsilon_integer, from input_exponent_q
(defun rmq-epsilon (iexp)
  (let ((es (- -20 (* 2 (logext 8 iexp)))))
    (cond ((< es 0) 0)
          ((> es 44) (- (expt 2 45) 1))
          (t (ash 1 es)))))
; radicand_wide (46 bits)
(defun rmq-radicand-wide (sum iexp)
  (let ((w (+ (loghead 45 (rmq-mean-square sum)) (rmq-epsilon iexp))))
    (if (equal w 0) 1 w)))

; expected_multiplier
(defun rmq-expected-multiplier (sel)
  (case sel
    (0 18950) (1 17930) (2 18104) (3 18211) (4 18373) (5 18536) (6 18639)
    (7 19036) (8 19944) (9 19662) (10 20229) (11 20732) (12 23930)
    (otherwise 0)))
; the check of DIV_ISSUE: the entry read, or the word read, is refused
(defun rmq-lane-refused (st)
  (rmq-with-state st nil
    (or (equal coef 512)                                    ; -512
        (not (equal mult (rmq-expected-multiplier sel)))
        (and (< sel 12) (not (equal texp 248)))             ; -8
        (and (equal sel 12) (not (equal texp 249)))         ; -7
        (equal vrd 32768))))
; div_numerator (64 bits) and its magnitude
(defun rmq-div-numerator (vrd) (loghead 64 (ash (logext 16 vrd) 12)))
; div_clamped16
(defun rmq-clamp16 (drr)
  (let ((r (logext 64 drr)))
    (cond ((< r -32767) (loghead 16 -32767))
          ((> r 32767) 32767)
          (t (loghead 16 r)))))

; ---------------------------------------------------------------------------
; The square root: registers 20 to 27.
; ---------------------------------------------------------------------------
; one digit: (remainder root) after the step
(defun rmq-sqrt-step (srs srem sroot)
  (b* ((shifted (logior (loghead 47 (ash srem 2)) (logtail 44 srs)))
       (trial (logior (ash sroot 2) 1))
       (take (>= shifted trial)))
    (list (if take (- shifted trial) shifted)
          (logior (ash (loghead 22 sroot) 1) (if take 1 0)))))
(defun rmq-sqrt-ready (st in)
  (rmq-with-state st in
    (and (equal rst 1) (equal clear 0) (equal flt 0)
         (equal sb 0) (equal srv 0))))
(defun rmq-sqrt-fire (max st in)
  (and (rmq-live max st in) (equal (nth 0 st) 5) (rmq-sqrt-ready st in)))
(defun rmq-sqrt-next (max st in)
  (rmq-with-state st in
    (b* (((when (or (equal clear 1) (equal flt 1)))          ; cancel_i
          (list 0 0 0 0 0 0 0 0))
         (retire (and (equal srv 1) (equal state 6)))
         (srv1 (if retire 0 srv))
         (srr1 (if retire 0 srr))
         (srf1 (if retire 0 srf))
         ((when (rmq-sqrt-fire max st in))
          (list 1 0 rad 0 0 srv1 0 0))
         ((unless (equal sb 1))
          (list sb sit srs srem sroot srv1 srr1 srf1))
         ((list rem1 root1) (rmq-sqrt-step srs srem sroot))
         (srs1 (ash (loghead 44 srs) 2)))
      (if (equal sit 22)
          (list 0 sit srs1 rem1 root1 1 root1 0)
        (list sb (loghead 5 (+ sit 1)) srs1 rem1 root1 srv1 srr1 srf1)))))

; ---------------------------------------------------------------------------
; The divider: registers 28 to 38.
; ---------------------------------------------------------------------------
; one digit: (remainder quotient) after the step
(defun rmq-div-step (dsor dshift dq drem)
  (b* ((shifted (logior (ash (loghead 64 drem) 1) (logtail 63 dshift)))
       (take (>= shifted dsor)))
    (list (if take (- shifted dsor) shifted)
          (logior (ash (loghead 63 dq) 1) (if take 1 0)))))
; the rounded magnitude of the last step
(defun rmq-div-rounded (dsor rem1 q1)
  (b* ((twice (ash (loghead 64 rem1) 1))
       (up (or (> twice dsor) (and (equal twice dsor) (logbitp 0 q1)))))
    (loghead 64 (+ q1 (if up 1 0)))))
(defun rmq-div-ready (st in)
  (rmq-with-state st in
    (and (equal rst 1) (equal clear 0) (equal flt 0)
         (equal db 0) (equal drv 0))))
(defun rmq-div-fire (max st in)
  (and (rmq-live max st in) (equal (nth 0 st) 9) (rmq-div-ready st in)))
(defun rmq-div-next (max st in)
  (rmq-with-state st in
    (b* (((when (or (equal clear 1) (equal flt 1)))
          (list 0 0 0 0 0 0 0 0 0 0 0))
         (retire (and (equal drv 1) (equal state 10)))
         (drv1 (if retire 0 drv))
         (drr1 (if retire 0 drr))
         (drf1 (if retire 0 drf))
         (num (rmq-div-numerator vrd))
         ((when (rmq-div-fire max st in))
          (list 1 36 (if (logbitp 63 num) 1 0) (if (equal rms 0) 1 0) rms
                (loghead 64 (ash (if (logbitp 63 num) (loghead 64 (- num)) num) 36))
                0 0 drv1 0 0))
         ((unless (equal db 1))
          (list db dit dneg dz dsor dshift dq drem drv1 drr1 drf1))
         ((list rem1 q1) (rmq-div-step dsor dshift dq drem))
         (dshift1 (ash (loghead 63 dshift) 1))
         (rounded (rmq-div-rounded dsor rem1 q1)))
      (if (equal dit 63)
          (if (equal dz 1)
              (list 0 dit dneg dz dsor dshift1 q1 rem1 1 0 1)
            (list 0 dit dneg dz dsor dshift1 q1 rem1 1
                  (if (equal dneg 1) (loghead 64 (- rounded)) rounded)
                  0))
        (list db (loghead 6 (+ dit 1)) dneg dz dsor dshift1 q1 rem1 drv1 drr1 drf1)))))

; ---------------------------------------------------------------------------
; The service's own registers 0 to 14.
; ---------------------------------------------------------------------------
(defun rmq-svc-next (max st in)
  (rmq-with-state st in
    (b* ((live (rmq-live max st in))
         (active (and (not (equal state 0)) (not (equal state 31))))
         (cc1 (if active (loghead 32 (+ cc 1)) cc))
         ((when (equal clear 1)) (list 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
         ((when (equal flt 1))
          (list 31 layer sel iexp cap lane sum rad rms rn wp raw rexp cc 1))
         ((when (and active (>= cc (- max 1))))
          (list 31 layer sel iexp cap lane sum rad rms rn wp raw rexp cc 1))
         (fault (list 31 layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 1))
         ((when (or (equal upfault 1)
                    (and active (not (equal lock 1)))
                    (and (equal startv 1) (not (equal lock 1)))
                    (equal nfault 1)
                    (and (equal srv 1) (not (equal state 6)))
                    (and (equal drv 1) (not (equal state 10)))
                    (and (equal nresv 1) (not (equal (logtail 8 nrow) 0)))
                    (and (or (equal nresv 1) (equal ndonev 1))
                         (not (equal state 14)))))
          fault)
         ((when (and (equal startv 1) (not (equal state 0)))) fault)
         ((when (and (equal inv 1) (not (equal state 1)))) fault)
         (p0 (rmq-product0 st in)))
      (cond
       ((equal state 0)
        (if (and (equal startv 1) live)
            (if (or (not (and (< flayer 6)
                              (or (< kind 2)
                                  (and (equal kind 2) (equal flayer 5)))))
                    (not (and (<= -32 (logext 8 inexp)) (<= (logext 8 inexp) 31))))
                (list 31 layer sel iexp cap lane sum rad rms rn wp raw rexp 0 1)
              (list 1 flayer
                    (if (equal kind 2) 12 (loghead 4 (+ (ash flayer 1) kind)))
                    inexp 0 0 0 rad rms rn wp raw rexp 0 flt))
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp 0 flt)))
       ((equal state 1)
        (if (and (equal inv 1) live)
            (cond ((or (not (equal inidx cap))
                       (not (equal inlast (if (equal cap 255) 1 0)))
                       (equal inman 32768))
                   fault)
                  ((equal cap 255)
                   (list 2 layer sel iexp cap 0 0 rad rms rn wp raw rexp cc1 flt))
                  (t
                   (list state layer sel iexp (+ cap 1) lane sum rad rms rn wp raw
                         rexp cc1 flt)))
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt)))
       ((equal state 2)
        (list 3 layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt))
       ((equal state 3)
        (if (or (logbitp 31 p0)
                (>= (loghead 39 (+ sum p0)) (expt 2 38)))
            fault
          (list (if (equal lane 255) 4 2) layer sel iexp cap
                (if (equal lane 255) lane (+ lane 1))
                (loghead 38 (+ sum (loghead 31 p0)))
                rad rms rn wp raw rexp cc1 flt)))
       ((equal state 4)
        (b* ((w (rmq-radicand-wide sum iexp)))
          (if (logbitp 45 w)
              fault
            (list 5 layer sel iexp cap lane sum (loghead 45 w) rms rn wp raw rexp
                  cc1 flt))))
       ((equal state 5)
        (list (if (rmq-sqrt-fire max st in) 6 5)
              layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt))
       ((equal state 6)
        (if (equal srv 1)
            (if (or (equal srf 1) (equal srr 0))
                fault
              (list 7 layer sel iexp cap 0 sum rad srr rn wp raw rexp cc1 flt))
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt)))
       ((equal state 7)
        (list (if (and live (equal nstartrdy 1)) 8 7)
              layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt))
       ((equal state 8)
        (list 9 layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt))
       ((equal state 9)
        (cond ((rmq-lane-refused st) fault)
              ((rmq-div-fire max st in)
               (list 10 layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt))
              (t (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1
                       flt))))
       ((equal state 10)
        (if (equal drv 1)
            (if (equal drf 1)
                fault
              (list 11 layer sel iexp cap lane sum rad rms (rmq-clamp16 drr) wp raw
                    rexp cc1 flt))
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt)))
       ((equal state 11)
        (list 12 layer sel iexp cap lane sum rad rms rn (loghead 26 p0) raw rexp
              cc1 flt))
       ((equal state 12)
        (b* ((rawwide (logext 48 (rmq-wide st in)))
             (sew (- (logext 8 texp) 27)))
          (if (or (< rawwide (- (- (expt 2 39) 1)))
                  (> rawwide (- (expt 2 39) 1))
                  (< sew -128)
                  (> sew 127))
              fault
            (list 13 layer sel iexp cap lane sum rad rms rn wp (loghead 50 rawwide)
                  (loghead 8 sew) cc1 flt))))
       ((equal state 13)
        (if (and live (equal ninrdy 1))
            (list (if (equal lane 255) 14 8) layer sel iexp cap
                  (if (equal lane 255) lane (+ lane 1))
                  sum rad rms rn wp raw rexp cc1 flt)
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt)))
       ((equal state 14)
        (if (and (equal ndonev 1) (equal donerdy 1))
            (list 0 layer sel iexp cap lane sum rad rms rn wp raw rexp 0 flt)
          (list state layer sel iexp cap lane sum rad rms rn wp raw rexp cc1 flt)))
       (t fault)))))

; ---------------------------------------------------------------------------
; The capture memory, its read register and the read-only memory's output
; register (no reset): registers 15 to 19.
; ---------------------------------------------------------------------------
(defun rmq-mem-next (max st in)
  (rmq-with-state st in
    (if (rmq-vector-write max st in)
        (rmq-cell-put inidx inman mem)
      mem)))
(defun rmq-vrd-next (st)
  (if (rmq-vector-read st)
      (rmq-cell (nth 5 st) (nth 15 st))
    (nth 16 st)))
(defun rmq-rom-next (st in)
  (rmq-with-state st in
    (if (and (equal state 8) (< (rmq-rom-address st) 3328))
        (list (loghead 10 entry) (loghead 16 (logtail 10 entry))
              (loghead 8 (logtail 26 entry)))
      (list coef mult texp))))

; ---------------------------------------------------------------------------
; One cycle.
; ---------------------------------------------------------------------------
(defun rmq-next (max st in)
  (append (rmq-svc-next max st in)
          (list (rmq-mem-next max st in) (rmq-vrd-next st))
          (rmq-rom-next st in)
          (rmq-sqrt-next max st in)
          (rmq-div-next max st in)))
; release: the module's reset is released in the cycle and through the edge
(defun rmq-cycle (max release st in)
  (if release
      (rmq-next max st in)
    (append (list 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
            (list (rmq-mem-next max st in) (rmq-vrd-next st))
            (rmq-rom-next st in)
            (list 0 0 0 0 0 0 0 0)
            (list 0 0 0 0 0 0 0 0 0 0 0))))

; ---------------------------------------------------------------------------
; The outputs of a cycle, in this order:
;    0 start_ready_o     5 result_exponent_o (from the normalizer)  10 norm_input_valid
;    1 input_ready_o     6 result_last_o (from the normalizer)      11 norm_result_ready
;    2 result_valid_o    7 done_valid_o                             12 norm_done_ready
;    3 result_row_index_o  8 busy_o                                 13 the normalizer's clear_i
;    4 (unused)          9 norm_start_valid                         14 the normalizer's upstream_fault_i
;   15 the normalizer's input_row_index_i   16 the normalizer's input_last_i
;   17 the multiplier's selected_a (27 bits)  18 the multiplier's selected_b (18 bits)
; ---------------------------------------------------------------------------
(defun rmq-outs (max st in)
  (rmq-with-state st in
    (b* ((live (rmq-live max st in)))
      (list (if (and live (equal state 0)) 1 0)
            (if (and live (equal state 1)) 1 0)
            (if (and live (equal state 14) (equal nresv 1)) 1 0)
            (loghead 8 nrow)
            0
            0
            0
            (if (and live (equal state 14) (equal ndonev 1)) 1 0)
            (if (and (not (equal state 0)) (not (equal state 31))) 1 0)
            (if (and live (equal state 7)) 1 0)
            (if (and live (equal state 13)) 1 0)
            (if (and (equal state 14) (equal resrdy 1)) 1 0)
            (if (and (equal state 14) (equal donerdy 1)) 1 0)
            (if (or (equal clear 1) (equal flt 1)) 1 0)
            (if (or (equal upfault 1) (equal flt 1)) 1 0)
            lane
            (if (equal lane 255) 1 0)
            (loghead 27 (rmq-dsp-a st))
            (loghead 18 (rmq-dsp-b st))))))
