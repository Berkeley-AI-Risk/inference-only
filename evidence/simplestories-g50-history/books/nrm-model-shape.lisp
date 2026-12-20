; THE MODEL'S NEXT STATE, REGISTER BY REGISTER.
;
; nrm-model assembles a cycle's next state from the controller's twenty
; registers, the record memory, its read register and the shifter's twelve.
; This book states the assembly once, as the list of the thirty-four
; registers:  nrm-cycle-register-by-register.  The step books prove each
; register of the circuit equal to the corresponding entry.
(in-package "ACL2")
(include-book "nrm-model")
(set-ignore-ok t)
(local (in-theory (disable (tau-system))))

(local
 (defthm nrm-control-next-is-a-list-of-20
   (let ((c (nrm-control-next max st in)))
     (equal c
            (list (nth 0 c) (nth 1 c) (nth 2 c) (nth 3 c) (nth 4 c) (nth 5 c) (nth 6 c)
                  (nth 7 c) (nth 8 c) (nth 9 c) (nth 10 c) (nth 11 c) (nth 12 c)
                  (nth 13 c) (nth 14 c) (nth 15 c) (nth 16 c) (nth 17 c) (nth 18 c)
                  (nth 19 c))))
   :hints (("Goal" :in-theory (union-theories '(nrm-control-next nth) (set-difference-theories (theory 'ground-zero) '((:e tau-system))))))
   :rule-classes nil))
(local
 (defthm nrm-shift-next-is-a-list-of-12
   (let ((s (nrm-shift-next max st in)))
     (equal s
            (list (nth 0 s) (nth 1 s) (nth 2 s) (nth 3 s) (nth 4 s) (nth 5 s) (nth 6 s)
                  (nth 7 s) (nth 8 s) (nth 9 s) (nth 10 s) (nth 11 s))))
   :hints (("Goal" :in-theory (union-theories '(nrm-shift-next nth) (set-difference-theories (theory 'ground-zero) '((:e tau-system))))))
   :rule-classes nil))

(defthm nrm-cycle-register-by-register
  (equal (nrm-cycle max release st in)
         (b* ((c (nrm-control-next max st in))
              (s (nrm-shift-next max st in)))
           (list (if release (nth 0 c) 0)         ; state_q
                 (if release (nth 1 c) 0)         ; fit_length_pipe_q
                 (if release (nth 2 c) 0)         ; fit_source_pipe_q
                 (if release (nth 3 c) 1)         ; fit_zero_pipe_q
                 (if release (nth 4 c) -32)       ; fit_first_pipe_q
                 (if release (nth 5 c) 0)         ; layer_q
                 (if release (nth 6 c) 0)         ; job_q
                 (if release (nth 7 c) 0)         ; rows_q
                 (if release (nth 8 c) 0)         ; capture_index_q
                 (if release (nth 9 c) 0)         ; scan_index_q
                 (if release (nth 10 c) -32)      ; candidate_q
                 (if release (nth 11 c) 0)        ; any_nonzero_q
                 (if release (nth 12 c) 1)        ; all_fit_q
                 (if release (nth 13 c) 0)        ; shift_client_q
                 (if release (nth 14 c) 0)        ; compute_cycles_q
                 (nrm-mem-next max st in)         ; record_mem_q
                 (nrm-rd-next st)                 ; record_read_q
                 (if release (nth 15 c) 0)        ; result_row_index_o
                 (if release (nth 16 c) 0)        ; result_mantissa_o
                 (if release (nth 17 c) 0)        ; result_exponent_o
                 (if release (nth 18 c) 0)        ; result_last_o
                 (if release (nth 19 c) 0)        ; range_fault_o
                 (if release (nth 0 s) 0)         ; u_shift.state_q
                 (if release (nth 1 s) 0)         ; u_shift.response_valid_o
                 (if release (nth 2 s) 0)         ; u_shift.response_result_o
                 (if release (nth 3 s) 0)         ; u_shift.response_fault_o
                 (nth 4 s)                        ; u_shift.source_q
                 (nth 5 s)                        ; u_shift.low_q
                 (nth 6 s)                        ; u_shift.shifted_q
                 (nth 7 s)                        ; u_shift.amount_q
                 (nth 8 s)                        ; u_shift.left_q
                 (nth 9 s)                        ; u_shift.negative_q
                 (nth 10 s)                       ; u_shift.force_zero_q
                 (nth 11 s))))                    ; u_shift.bad_count_q
  :hints (("Goal"
           :use ((:instance nrm-control-next-is-a-list-of-20)
                 (:instance nrm-shift-next-is-a-list-of-12))
           :in-theory (e/d (nrm-cycle nrm-next nrm-reset-state)
                           (nrm-control-next nrm-shift-next nrm-mem-next nrm-rd-next))))
  :rule-classes nil)

; A row is written to the record memory only at the capture index.
(defthm nrm-record-write-is-at-the-capture-index
  (implies (nrm-record-write max st in)
           (equal (nth 8 in) (nth 8 st)))          ; input_row_index_i, capture_index_q
  :hints (("Goal" :in-theory (e/d (nrm-record-write) (nrm-live nrm-last-row))))
  :rule-classes nil)
