(in-package "SV")
(include-book "board-pins" :dir :fit14-source-front
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Source-level state and memory ports. Conditional writes to the nine scalar
; registers use the common store strobe. K/V bank selects and macro enables
; are downstream of the four named K/V gates.
(defconst *s260-source-access-controls*
  '("issue" "store" "done" "tape_read" "weight_read" "rotary_read"
    "token_fetch" "ss_fetch" "den_fetch" "a_fetch" "b_fetch" "c_fetch"
    "e_fetch" "best_fetch" "winner_fetch"
    "x_re" "x_we" "n_re" "n_we" "q_re" "q_we" "k_re" "k_we"
    "v_re" "v_we" "out_re" "out_we" "kc_re" "kc_we" "vc_re" "vc_we"
    "score_re" "score_we" "prob_re" "prob_we" "max_re" "max_we"
    "sum_re" "sum_we" "att_re" "att_we" "gate_re" "gate_we" "up_re" "up_we"
    "logit_re" "logit_we"))
(defconst *s260-source-leaf-controls*
  (list (make-svar :name '("divider" . "request_valid_i"))
        (make-svar :name '("divider" . "response_ready_i"))
        (make-svar :name '("root" . "request_valid_i"))
        (make-svar :name '("root" . "response_ready_i"))
        (make-svar :name '("exponential" . "request_valid_i"))))

(defun s260-source-control-expressions (names env)
  (if (endp names) nil
    (cons (s14-node (car names) 1 env)
          (s260-source-control-expressions (cdr names) env))))

(defconst *s260-core-control-expressions*
  (let ((env (s14-settle '(("live" 1) ("slow" 1) ("final_age" 1) ("issue" 1) ("store" 1))
                         nil)))
    (s260-source-control-expressions
     (append *s260-source-access-controls* *s260-source-leaf-controls*) env)))

(defun s260-force-control (signals pin value)
  (if (endp signals) nil
    (cons (let ((binding (list (cons pin value))))
            (with-fast-alist binding (svex-rewrite-top (svex-compose (car signals) binding))))
          (s260-force-control (cdr signals) pin value))))

(defthm s260-force-control-correct
  (implies (svar-p pin)
    (equal (svexlist-eval (s260-force-control signals pin value) env)
           (svexlist-eval signals (acons pin (svex-eval value env) env))))
  :hints (("Goal" :induct (s260-force-control signals pin value)
           :in-theory (enable svexlist-eval svex-alist-eval)))
  :rule-classes nil)

(defconst *s260-core-quiet* (repeat (len *s260-core-control-expressions*) 0))
(assert-event
 (and (equal (len *s260-core-quiet*) 52)
      (equal (s260-force-control *s260-core-control-expressions* "rst_n" 0) *s260-core-quiet*)
      (equal (s260-force-control *s260-core-control-expressions* "cancel" 1) *s260-core-quiet*)
      (equal (s260-force-control *s260-core-control-expressions* "busy" 0) *s260-core-quiet*)
      (equal (s260-force-control *s260-core-control-expressions* "fault" 1) *s260-core-quiet*)))

(local
 (defthm s260-evaluate-zero-controls
   (equal (svexlist-eval (repeat n 0) env) (repeat n 0))
   :hints (("Goal" :induct (repeat n 0) :in-theory (enable repeat svexlist-eval)))))

(defthm stories260k-rtl-core-work-gates-are-quiet-on-reset-cancel-idle-or-fault
  (and (equal (svexlist-eval *s260-core-control-expressions* (acons "rst_n" 0 env)) *s260-core-quiet*)
       (equal (svexlist-eval *s260-core-control-expressions* (acons "cancel" 1 env)) *s260-core-quiet*)
       (equal (svexlist-eval *s260-core-control-expressions* (acons "busy" 0 env)) *s260-core-quiet*)
       (equal (svexlist-eval *s260-core-control-expressions* (acons "fault" 1 env)) *s260-core-quiet*))
  :hints (("Goal"
           :use ((:instance s260-force-control-correct (signals *s260-core-control-expressions*) (pin "rst_n") (value 0))
                 (:instance s260-force-control-correct (signals *s260-core-control-expressions*) (pin "cancel") (value 1))
                 (:instance s260-force-control-correct (signals *s260-core-control-expressions*) (pin "busy") (value 0))
                 (:instance s260-force-control-correct (signals *s260-core-control-expressions*) (pin "fault") (value 1)))
           :in-theory (disable svex-eval svexlist-eval)))
  :rule-classes nil)
