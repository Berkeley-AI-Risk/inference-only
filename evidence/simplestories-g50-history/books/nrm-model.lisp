; THE VECTOR NORMALIZER AS AN ACL2 FUNCTION OF ONE CLOCK CYCLE.
;
; (nrm-next max st in) is what a rising clock edge writes into the registers
; of the RTL module board1_fixed_vector_normalizer
; (rtl/normalizer_pipeline.sv) and of its rounding shifter
; board1_fixed_vector_rne_shift_pipeline1 (rtl/candidate.sv), from the
; registers st and the inputs in of the cycle before the edge.  It is written
; from the RTL text, branch by branch, in the RTL's order of priority.
; (nrm-cycle max release st in) is the state one cycle later: that, when the
; module's reset is released through the edge, and otherwise that with every
; register the reset reaches at its reset value.
;
; Nothing here is proved.  The books nrm-*-step prove, for an instance of the
; module in the probe hierarchy, that the instance's registers follow
; nrm-cycle in every clock cycle.
;
; REGISTERS.  A state is the list of the thirty-four registers below, in
; this order.  A register the RTL declares signed is read here as the signed
; integer it holds, and an unsigned one as a natural number; where the RTL's
; arithmetic is cut to a register's width the function says so with loghead
; or logext.
;
;    0 state_q             11 any_nonzero_q         22 u_shift.state_q
;    1 fit_length_pipe_q   12 all_fit_q             23 u_shift.response_valid_o
;    2 fit_source_pipe_q   13 shift_client_q        24 u_shift.response_result_o
;    3 fit_zero_pipe_q     14 compute_cycles_q      25 u_shift.response_fault_o
;    4 fit_first_pipe_q    15 record_mem_q          26 u_shift.source_q
;    5 layer_q             16 record_read_q         27 u_shift.low_q
;    6 job_q               17 result_row_index_o    28 u_shift.shifted_q
;    7 rows_q              18 result_mantissa_o     29 u_shift.amount_q
;    8 capture_index_q     19 result_exponent_o     30 u_shift.left_q
;    9 scan_index_q        20 result_last_o         31 u_shift.negative_q
;   10 candidate_q         21 range_fault_o         32 u_shift.force_zero_q
;                                                   33 u_shift.bad_count_q
;
; INPUTS.  The inputs are the module's input ports except clk, in the order
;    0 rst_n              5 fixed_layer_i          10 input_source_exponent_i
;    1 clear_i            6 fixed_job_i            11 input_last_i
;    2 model_lock_i       7 input_valid_i          12 result_ready_i
;    3 upstream_fault_i   8 input_row_index_i      13 done_ready_i
;    4 start_valid_i      9 input_raw_i
; rst_n is the level the combinational logic sees in the cycle.
;
; max is the module parameter MAX_COMPUTE_CYCLES.
(in-package "ACL2")
(include-book "std/util/bstar" :dir :system)
(include-book "ihs/basic-definitions" :dir :system)
; a function below names every register and uses the ones it needs
(set-ignore-ok t)

; ---------------------------------------------------------------------------
; The states of the two state machines, as the RTL numbers them.
; ---------------------------------------------------------------------------
(defmacro nrm-idle () 0)
(defmacro nrm-capture () 1)
(defmacro nrm-select-read () 2)
(defmacro nrm-select-eval () 3)
(defmacro nrm-find-read () 4)
(defmacro nrm-find-issue () 5)
(defmacro nrm-shift-wait () 6)
(defmacro nrm-write-read () 7)
(defmacro nrm-write-issue () 8)
(defmacro nrm-result () 9)
(defmacro nrm-done () 10)
(defmacro nrm-select-bits () 11)
(defmacro nrm-select-exp () 12)
(defmacro nrm-fault () 15)
; the shifter: IDLE 0, LOW 1, HIGH 2, ROUND 3, HOLD 5

; the registers and the inputs of a state, by name
(defmacro nrm-with-state (st in body)
  `(b* (((list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
               anynz allfit client cycles mem rd ridx rman rexp rlast fault
               sstate svalid sresult sfault ssource slow sshifted samount sleft
               sneg szero sbad)
         ,st)
        ((list rst clear lock upfault startv flayer fjob inv inidx inraw inexp
               inlast resrdy donerdy)
         ,in))
     ,body))

; ---------------------------------------------------------------------------
; The pieces.
; ---------------------------------------------------------------------------
; rows_for_job
(defun nrm-rows-for-job (job)
  (cond ((or (equal job 0) (equal job 3) (equal job 6)) 256)
        ((or (equal job 1) (equal job 2)) 128)
        ((or (equal job 4) (equal job 5)) 682)
        (t 0)))

; The record memory record_mem_q: 682 words of 58 bits; as one number, word 0
; is in the highest bits.  A word is {source exponent, raw value}: the raw
; value in bits [49:0], the exponent in bits [57:50].
(defun nrm-slot (i mem) (loghead 58 (logtail (* 58 (- 681 i)) mem)))
(defun nrm-slot-put (i word mem)
  (let ((lsb (* 58 (- 681 i))))
    (logapp lsb mem (logapp 58 word (logtail (+ lsb 58) mem)))))
(defun nrm-record (raw exponent) (logapp 50 raw (loghead 8 exponent)))
(defun nrm-record-raw (word) (logext 50 word))
(defun nrm-record-exponent (word) (logext 8 (logtail 50 word)))

; first_fit_length50: the number of bits of the magnitude
(defun nrm-fit-length (raw) (integer-length (abs raw)))
; first_fit_from_length
(defun nrm-first-fit (len source zero)
  (if (equal zero 1)
      -32
    (let ((required (+ source len -15)))
      (cond ((< required -32) -32)
            ((> required 31) 31)
            (t required)))))

; reverse_bits: the n low bits of x in the opposite order, above acc
(defun nrm-reverse-onto (n x acc)
  (if (zp n)
      acc
    (nrm-reverse-onto (- n 1) (logcdr x) (logcons (logcar x) acc))))
(defun nrm-reverse128 (x) (nrm-reverse-onto 128 x 0))

; The shifter's answer in its ROUND state, from its registers:
; (mv fault result).
(defun nrm-shift-answer (shifted left negative force-zero bad-count)
  (b* ((left-result (nrm-reverse128 shifted))
       (left-overflow (not (equal (logtail 64 left-result)
                                  (if (logbitp 63 left-result) (- (expt 2 64) 1) 0))))
       (round-up (and (logbitp 63 shifted)
                      (or (not (equal (loghead 63 shifted) 0))
                          (logbitp 64 shifted))))
       (signed-right (loghead 64 (+ (logxor (loghead 64 (logtail 64 shifted))
                                            (if (equal negative 1) (- (expt 2 64) 1) 0))
                                    (if (equal (if round-up 1 0) negative) 0 1))))
       (fault (or (equal bad-count 1)
                  (and (equal left 1) left-overflow))))
    (mv (if fault 1 0)
        (cond ((or fault (equal force-zero 1)) 0)
              ((equal left 1) (logext 64 left-result))
              (t (logext 64 signed-right))))))

; ---------------------------------------------------------------------------
; Combinational signals of a cycle.
; ---------------------------------------------------------------------------
; interface_live
(defun nrm-live (max st in)
  (nrm-with-state st in
    (and (equal rst 1) (equal clear 0) (equal lock 1) (equal upfault 0)
         (equal fault 0) (< cycles max))))
; the row index of the last row, rows_q - 1 in ten bits
(defun nrm-last-row (st) (loghead 10 (- (nth 7 st) 1)))
; selected_raw, selected_source_exponent: the record last read
(defun nrm-selected-raw (st) (nrm-record-raw (nth 16 st)))
(defun nrm-selected-source (st) (nrm-record-exponent (nth 16 st)))
; requested_shift: candidate minus the record's source exponent
(defun nrm-requested-shift (st) (- (nth 10 st) (nrm-selected-source st)))
; the shifter accepts a request
(defun nrm-shift-fire (max st in)
  (nrm-with-state st in
    (and (nrm-live max st in)
         (or (equal state (nrm-find-issue)) (equal state (nrm-write-issue)))
         ;; request_ready_o, with the shifter's clear_i = clear_i || range_fault_o
         (equal rst 1)
         (not (or (equal clear 1) (equal fault 1)))
         (or (equal sstate 0) (equal sstate 5))
         (equal svalid 0))))
; record_write_enable, record_read_enable
(defun nrm-record-write (max st in)
  (nrm-with-state st in
    (and (equal inv 1)
         (nrm-live max st in) (equal state (nrm-capture))     ; input_ready_o
         (equal inidx cap)
         (equal inlast (if (equal cap (nrm-last-row st)) 1 0)))))
(defun nrm-record-read (st)
  (let ((state (nth 0 st)))
    (or (equal state (nrm-select-read))
        (equal state (nrm-find-read))
        (equal state (nrm-write-read)))))

; ---------------------------------------------------------------------------
; The record memory and its read register (no reset).
; ---------------------------------------------------------------------------
(defun nrm-mem-next (max st in)
  (nrm-with-state st in
    (if (nrm-record-write max st in)
        (nrm-slot-put inidx (nrm-record inraw inexp) mem)
      mem)))
(defun nrm-rd-next (st)
  (if (nrm-record-read st)
      (nrm-slot (nth 9 st) (nth 15 st))
    (nth 16 st)))

; ---------------------------------------------------------------------------
; The shifter: registers 22 to 33, in that order.
; ---------------------------------------------------------------------------
(defun nrm-shift-next (max st in)
  (nrm-with-state st in
    (b* ((fire (nrm-shift-fire max st in))
         (value (nrm-selected-raw st))            ; request_value_i
         (shift (nrm-requested-shift st))         ; request_shift_i
         (shift-clear (or (equal clear 1) (equal fault 1)))
         (response-ready (equal state (nrm-shift-wait)))
         ;; the payload registers (no reset)
         (ssource-next (cond ((not fire) ssource)
                             ((< shift 0) (nrm-reverse128 (loghead 128 value)))
                             (t (ash (abs value) 64))))
         (samount-next (if fire (loghead 6 (abs shift)) samount))
         (sleft-next (if fire (if (< shift 0) 1 0) sleft))
         (sneg-next (if fire (if (< value 0) 1 0) sneg))
         (sbad-next (if fire (if (< shift -62) 1 0) sbad))
         (szero-next (if fire (if (> shift 62) 1 0) szero))
         (slow-next (if (equal sstate 1) (logtail (loghead 3 samount) ssource) slow))
         (sshifted-next (if (equal sstate 2)
                            (logtail (* 8 (logtail 3 samount)) slow)
                          sshifted))
         ;; the state and the response registers
         ((mv answer-fault answer-result)
          (nrm-shift-answer sshifted sleft sneg szero sbad))
         ((mv sstate-next svalid-next sresult-next sfault-next)
          (cond (shift-clear (mv 0 0 0 0))
                ((equal sstate 0) (mv (if fire 1 0) svalid sresult sfault))
                ((equal sstate 1) (mv 2 svalid sresult sfault))
                ((equal sstate 2) (mv 3 svalid sresult sfault))
                ((equal sstate 3) (mv 5 1 answer-result answer-fault))
                ((equal sstate 5) (if response-ready
                                      (mv 0 0 0 0)
                                    (mv 5 svalid sresult sfault)))
                (t (mv 5 1 0 1)))))
      (list sstate-next svalid-next sresult-next sfault-next ssource-next slow-next
            sshifted-next samount-next sleft-next sneg-next szero-next sbad-next))))

; ---------------------------------------------------------------------------
; The controller: registers 0 to 14 and 17 to 21, in that order (twenty).
; ---------------------------------------------------------------------------
(defun nrm-control-next (max st in)
  (nrm-with-state st in
    (b* ((active (and (not (equal state (nrm-idle))) (not (equal state (nrm-fault)))))
         (live (nrm-live max st in))
         (start-ready (and live (equal state (nrm-idle))))
         (input-ready (and live (equal state (nrm-capture))))
         (result-valid (and live (equal state (nrm-result))))
         (done-valid (and live (equal state (nrm-done))))
         (selected-raw (nrm-selected-raw st))
         (selected-source (nrm-selected-source st))
         (selected-nonzero (equal fitzero 0))
         (selected-last (equal scan (nrm-last-row st)))
         (selected-candidate (if (> fitfirst cand) fitfirst cand))
         (descriptor-valid (and (< flayer 6) (not (equal (nrm-rows-for-job fjob) 0))))
         (shift-fits (and (equal sfault 0) (<= -32767 sresult) (<= sresult 32767)))
         (shift-fire (nrm-shift-fire max st in))
         (record-write (nrm-record-write max st in))
         ;; CLEAR
         ((when (equal clear 1))
          (list (nrm-idle) 0 0 1 -32 0 0 0 0 0 -32 0 1 0 0 0 0 0 0 0))
         ;; a latched fault holds the controller in FAULT
         ((when (equal fault 1))
          (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap scan
                cand anynz allfit client cycles ridx rman rexp rlast 1))
         ;; the watchdog
         ((when (and active (>= cycles (- max 1))))
          (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap scan
                cand anynz allfit client cycles ridx rman rexp rlast 1))
         (cycles (if active (loghead 32 (+ cycles 1)) cycles))
         ;; protocol faults
         ((when (or (equal upfault 1)
                    (and active (not (equal lock 1)))
                    (and (equal startv 1) (not (equal lock 1)))
                    (and (equal startv 1) (not (equal state (nrm-idle))))
                    (and (equal inv 1) (not (equal state (nrm-capture))))))
          (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap scan
                cand anynz allfit client cycles ridx rman rexp rlast 1)))
      ;; the state machine; `fault` is 0 here
      (case state
        (0 ;; IDLE
         (b* ((cycles 0)
              ((unless (and (equal startv 1) start-ready))
               (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan
                     cand anynz allfit client cycles ridx rman rexp rlast fault))
              ((unless descriptor-valid)
               (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap
                     scan cand anynz allfit client cycles ridx rman rexp rlast 1)))
           (list (nrm-capture) fitlen fitsrc fitzero fitfirst flayer fjob
                 (nrm-rows-for-job fjob) 0 scan cand anynz allfit client cycles
                 ridx rman rexp rlast fault)))
        (1 ;; CAPTURE
         (b* (((unless (and (equal inv 1) input-ready))
               (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan
                     cand anynz allfit client cycles ridx rman rexp rlast fault))
              ((unless record-write)
               (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap
                     scan cand anynz allfit client cycles ridx rman rexp rlast 1))
              ((when (equal inlast 1))
               (list (nrm-select-read) fitlen fitsrc fitzero fitfirst layer job rows
                     cap 0 -32 0 1 client cycles ridx rman rexp rlast fault)))
           (list state fitlen fitsrc fitzero fitfirst layer job rows
                 (loghead 10 (+ cap 1)) scan cand anynz allfit client cycles
                 ridx rman rexp rlast fault)))
        (2 ;; SELECT_READ
         (list (nrm-select-bits) fitlen fitsrc fitzero fitfirst layer job rows cap
               scan cand anynz allfit client cycles ridx rman rexp rlast fault))
        (11 ;; SELECT_BITS
         (list (nrm-select-exp) (nrm-fit-length selected-raw) selected-source
               (if (equal selected-raw 0) 1 0) fitfirst layer job rows cap scan
               cand anynz allfit client cycles ridx rman rexp rlast fault))
        (12 ;; SELECT_EXP
         (list (nrm-select-eval) fitlen fitsrc fitzero
               (nrm-first-fit fitlen fitsrc fitzero) layer job rows cap scan cand
               anynz allfit client cycles ridx rman rexp rlast fault))
        (3 ;; SELECT_EVAL
         (b* ((anynz-next (if selected-nonzero 1 anynz))
              (cand-next (if (and selected-nonzero (> fitfirst cand)) fitfirst cand))
              ((unless selected-last)
               (list (nrm-select-read) fitlen fitsrc fitzero fitfirst layer job rows
                     cap (loghead 10 (+ scan 1)) cand-next anynz-next allfit client
                     cycles ridx rman rexp rlast fault))
              ((when (and (equal anynz 0) (not selected-nonzero)))
               (list (nrm-write-read) fitlen fitsrc fitzero fitfirst layer job rows
                     cap 0 0 anynz-next 1 client cycles ridx rman rexp rlast fault)))
           (list (nrm-find-read) fitlen fitsrc fitzero fitfirst layer job rows cap
                 0 selected-candidate anynz-next 1 client cycles ridx rman rexp
                 rlast fault)))
        (4 ;; FIND_READ
         (list (nrm-find-issue) fitlen fitsrc fitzero fitfirst layer job rows cap
               scan cand anynz allfit client cycles ridx rman rexp rlast fault))
        (5 ;; FIND_ISSUE
         (if shift-fire
             (list (nrm-shift-wait) fitlen fitsrc fitzero fitfirst layer job rows cap
                   scan cand anynz allfit 0 cycles ridx rman rexp rlast fault)
           (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
                 anynz allfit client cycles ridx rman rexp rlast fault)))
        (7 ;; WRITE_READ
         (list (nrm-write-issue) fitlen fitsrc fitzero fitfirst layer job rows cap
               scan cand anynz allfit client cycles ridx rman rexp rlast fault))
        (8 ;; WRITE_ISSUE
         (if shift-fire
             (list (nrm-shift-wait) fitlen fitsrc fitzero fitfirst layer job rows cap
                   scan cand anynz allfit 1 cycles ridx rman rexp rlast fault)
           (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
                 anynz allfit client cycles ridx rman rexp rlast fault)))
        (6 ;; SHIFT_WAIT
         (b* (((unless (equal svalid 1))
               (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan
                     cand anynz allfit client cycles ridx rman rexp rlast fault))
              ((when (equal client 1))
               ;; the response to a WRITE request
               (if (not shift-fits)
                   (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows
                         cap scan cand anynz allfit client cycles ridx rman rexp
                         rlast 1)
                 (list (nrm-result) fitlen fitsrc fitzero fitfirst layer job rows cap
                       scan cand anynz allfit client cycles scan (logext 16 sresult)
                       cand (if selected-last 1 0) fault)))
              ;; the response to a FIND request
              (allfit-next (if shift-fits allfit 0))
              ((unless selected-last)
               (if (equal sfault 1)
                   (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows
                         cap scan cand anynz allfit-next client cycles ridx rman
                         rexp rlast 1)
                 (list (nrm-find-read) fitlen fitsrc fitzero fitfirst layer job rows
                       cap (loghead 10 (+ scan 1)) cand anynz allfit-next client
                       cycles ridx rman rexp rlast fault)))
              ((when (and (equal allfit 1) shift-fits))
               (list (nrm-write-read) fitlen fitsrc fitzero fitfirst layer job rows
                     cap 0 cand anynz allfit-next client cycles ridx rman rexp rlast
                     fault))
              ((when (or (equal sfault 1) (equal cand 31)))
               (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap 0
                     cand anynz allfit-next client cycles ridx rman rexp rlast 1)))
           (list (nrm-find-read) fitlen fitsrc fitzero fitfirst layer job rows cap 0
                 (logext 8 (+ cand 1)) anynz 1 client cycles ridx rman rexp rlast
                 fault)))
        (9 ;; RESULT
         (b* (((unless (and result-valid (equal resrdy 1)))
               (list state fitlen fitsrc fitzero fitfirst layer job rows cap scan
                     cand anynz allfit client cycles ridx rman rexp rlast fault))
              ((when (equal rlast 1))
               (list (nrm-done) fitlen fitsrc fitzero fitfirst layer job rows cap
                     scan cand anynz allfit client cycles ridx rman rexp rlast
                     fault)))
           (list (nrm-write-read) fitlen fitsrc fitzero fitfirst layer job rows cap
                 (loghead 10 (+ scan 1)) cand anynz allfit client cycles ridx rman
                 rexp rlast fault)))
        (10 ;; DONE
         (list (if (and done-valid (equal donerdy 1)) (nrm-idle) state)
               fitlen fitsrc fitzero fitfirst layer job rows cap scan cand anynz
               allfit client cycles ridx rman rexp rlast fault))
        (otherwise ;; FAULT, and the two unused codes
         (list (nrm-fault) fitlen fitsrc fitzero fitfirst layer job rows cap scan
               cand anynz allfit client cycles ridx rman rexp rlast 1))))))

; ---------------------------------------------------------------------------
; One clock edge, and one cycle.
; ---------------------------------------------------------------------------
(defun nrm-next (max st in)
  (b* ((control (nrm-control-next max st in)))
    (append (take 15 control)
            (list (nrm-mem-next max st in) (nrm-rd-next st))
            (nthcdr 15 control)
            (nrm-shift-next max st in))))

; The state the asynchronous reset leaves in the registers it reaches (the
; record memory, its read register and the shifter's payload registers have
; no reset: they keep what they hold).
(defun nrm-reset-state (st)
  (b* (((list & & & & & & & & & & & & & & & mem rd & & & & &
              & & & & ssource slow sshifted samount sleft sneg szero sbad)
        st))
    (list (nrm-idle) 0 0 1 -32 0 0 0 0 0 -32 0 1 0 0 mem rd 0 0 0 0 0
          0 0 0 0 ssource slow sshifted samount sleft sneg szero sbad)))

; One clock cycle: `release` says the module's reset is released in the cycle
; and stays released through the edge that ends it.
(defun nrm-cycle (max release st in)
  (if release
      (nrm-next max st in)
    (nrm-reset-state (nrm-next max st in))))

; ---------------------------------------------------------------------------
; The module's outputs in a cycle, as functions of state and inputs:
; start_ready_o, input_ready_o, result_valid_o, done_valid_o, busy_o.
; (The result and fault outputs are registers of the state.)
; ---------------------------------------------------------------------------
(defun nrm-start-ready (max st in)
  (if (and (nrm-live max st in) (equal (nth 0 st) (nrm-idle))) 1 0))
(defun nrm-input-ready (max st in)
  (if (and (nrm-live max st in) (equal (nth 0 st) (nrm-capture))) 1 0))
(defun nrm-result-valid (max st in)
  (if (and (nrm-live max st in) (equal (nth 0 st) (nrm-result))) 1 0))
(defun nrm-done-valid (max st in)
  (if (and (nrm-live max st in) (equal (nth 0 st) (nrm-done))) 1 0))
(defun nrm-busy (st)
  (if (and (not (equal (nth 0 st) (nrm-idle))) (not (equal (nth 0 st) (nrm-fault)))) 1 0))
