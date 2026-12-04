(in-package "SV")
(include-book "board-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defconst *s14-decode-fields* '(("op" 4) ("block_first" 8) ("block_last" 1)
                                  ("ni" 10) ("nj" 10) ("nk" 10) ("use_w10" 1)))
(defun s14-decode-rhs (fields env)
  (if (endp fields) nil
    (cons (s14-node (caar fields) (cadar fields) env)
          (s14-decode-rhs (cdr fields) env))))
(defun s14-hardware-table (n)
  (if (zp n) nil
    (cons (s14-decode-rhs *s14-decode-fields* (list (cons "pc" (1- n))))
          (s14-hardware-table (1- n)))))
(defconst *s14-hardware-table* (reverse (s14-hardware-table 104)))
(defconst *s14-operation-order*
 '(:copy :embed :lut :add :sub :mul :mac :msub :abs :div :sat :isqrt :max :sign-select :winner))
(defun s14-op-code (op names)
  (cond ((endp names) -16)
        ((equal op (car names)) 0)
        (t (1+ (s14-op-code op (cdr names))))))
(defun s14-expected-decode (body dims first)
  (if (endp body) nil
    (let* ((instr (car body)) (op (car instr)) (args (cddr instr))
           (w10 (and (eq op :mac) (eq (car (cadr args)) :rom))))
      (cons (list (s14-op-code op *s14-operation-order*) first
                  (if (endp (cdr body)) 1 0)
                  (or (car dims) 1) (or (cadr dims) 1) (or (caddr dims) 1) (if w10 1 0))
            (s14-expected-decode (cdr body) dims first)))))
(defun s14-expected-blocks (plan pc)
  (if (endp plan) nil
    (let* ((block (car plan)) (body (cadr block)))
      (append (s14-expected-decode body (car block) pc)
              (s14-expected-blocks (cdr plan) (+ (nfix pc) (len body)))))))
(defun s14-program-template (ell pos)
  (append (take 2 (acl2::tp-position pos)) (acl2::tp-layer ell pos) (acl2::tp-head pos)))
(defun s14-eval-decode-table (table pos)
  (if (endp table) nil
    (cons (svexlist-eval (car table) (list (cons "pos" pos)))
          (s14-eval-decode-table (cdr table) pos))))
(defun s14-decode-agrees (pos)
  (equal (s14-eval-decode-table *s14-hardware-table* pos)
         (s14-expected-blocks (s14-program-template 0 pos) 0)))
(defun s14-all-decodes (n)
  (and (s14-decode-agrees n) (or (zp n) (s14-all-decodes (1- n)))))
(assert-event (and (equal (len *s14-hardware-table*) 104) (s14-all-decodes 127)))
(defthmd s14-same-layer-decode
 (equal (s14-expected-blocks (s14-program-template ell pos) 0)
        (s14-expected-blocks (s14-program-template 0 pos) 0))
 :hints (("Goal" :in-theory (enable s14-expected-blocks s14-program-template
                      acl2::tp-position acl2::tp-layer acl2::tp-head acl2::tp-block)
                :do-not-induct t)))
(defthmd s14-decode-at-smaller-position
 (implies (and (natp n) (natp pos) (<= pos n) (s14-all-decodes n))
          (s14-decode-agrees pos))
 :hints (("Goal" :induct (s14-all-decodes n) :in-theory (disable s14-decode-agrees))))
(defthm s14-fitted-opcode-loops-and-weight-mode
 (implies (unsigned-byte-p 7 pos)
          (equal (s14-eval-decode-table *s14-hardware-table* pos)
                 (s14-expected-blocks (s14-program-template ell pos) 0)))
 :hints (("Goal" :use ((:instance s14-decode-at-smaller-position (n 127)) s14-same-layer-decode)
          :in-theory (e/d (s14-decode-agrees) (s14-eval-decode-table s14-expected-blocks
                       s14-program-template (:definition s14-all-decodes) (acl2::tau-system)))))
 :rule-classes nil)
(defconst *s14-cursor-fields*
 '(("busy" 1) ("fault" 1) ("pc" 8) ("age" 7) ("ii" 10) ("jj" 10) ("kk" 10)
   ("ell" 3) ("pos" 7) ("last_q" 7)))
(defconst *s14-cursor-inputs*
 (append (strip-cars *s14-cursor-fields*)
 '("rst_n" "cancel" "start" "first_pos" "last_pos" "op" "block_first" "block_last" "ni" "nj" "nk"
   "div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault"
   "exp_valid" "exp_fault" "exp_range")))
(defconst *s14-cursor-combination*
 (s14-settle '(("live" 1) ("slow" 1) ("final_age" 1) ("issue" 1) ("store" 1)
               ("tape_read" 1) ("done" 1) ("bad_issue" 1) ("bad_result" 1))
             (acons "clk" 0 (s14-symbolic-wires *s14-cursor-inputs*))))
(defconst *s14-cursor-registers*
 (s14-rhs-list *s14-cursor-fields*
  (s14-regs *s14-cursor-fields* (acons "clk" 1 (s14-delay *s14-cursor-combination*)))))
(defconst *s14-cursor-observed*
 (s14-rhs-list '(("live" 1) ("issue" 1) ("store" 1) ("tape_read" 1) ("done" 1)
                 ("bad_issue" 1) ("bad_result" 1)) *s14-cursor-combination*))
(assert-event
 (subsetp-equal (svexlist-vars (append *s14-cursor-registers* *s14-cursor-observed*))
                *s14-cursor-inputs*))
(defun s14-b (x) (if x 1 0))
(defun s14-control-expected (s rst clear start first last op first-pc lastp ni nj nk
                               dr dv df rr rv rf ev ef erange)
 (b* (((list busy fault pc age i j k ell pos limit) s)
      (running (and (eql rst 1) (eql clear 0) (eql busy 1) (eql fault 0)))
      (slow (member op '(9 11)))
      (commit (and running (eql age (if slow 127 7))))
      (issue (and running (eql age 2)))
      (bad-issue (and issue (or (and (eql op 9) (eql dr 0)) (and (eql op 11) (eql rr 0))
                                (and (eql op 2) (or (eql ev 0) (eql ef 1) (eql erange 1))))))
      (bad-result (and commit (or (and (eql op 9) (or (eql dv 0) (eql df 1)))
                                  (and (eql op 11) (or (eql rv 0) (eql rf 1))))))
      (obs (list (s14-b running) (s14-b issue) (s14-b commit)
                 (s14-b (and running (eql age 0) (eql pc 0)))
                 (s14-b (and commit (eql pc 103) (eql (1+ i) ni))) (s14-b bad-issue) (s14-b bad-result)))
      (next
       (cond ((or (eql rst 0) (eql clear 1)) '(0 0 0 0 0 0 0 0 0 0))
             ((or bad-issue bad-result) (list busy 1 pc age i j k ell pos limit))
             ((and (eql start 1) (eql busy 0)) (list 1 fault 0 0 0 0 0 0 first last))
             ((not running) s)
             ((not commit) (list 1 0 pc (loghead 7 (1+ age)) i j k ell pos limit))
             ((eql lastp 0) (list 1 0 (loghead 8 (1+ pc)) 0 i j k ell pos limit))
             ((< (1+ k) nk) (list 1 0 first-pc 0 i j (1+ k) ell pos limit))
             ((< (1+ j) nj) (list 1 0 first-pc 0 i (1+ j) 0 ell pos limit))
             ((< (1+ i) ni) (list 1 0 first-pc 0 (1+ i) 0 0 ell pos limit))
             ((eql pc 103) (list 0 0 pc 0 0 0 0 ell pos limit))
             ((not (eql pc 89)) (list 1 0 (loghead 8 (1+ pc)) 0 0 0 0 ell pos limit))
             ((< ell 4) (list 1 0 2 0 0 0 0 (1+ ell) pos limit))
             ((< pos limit) (list 1 0 0 0 0 0 0 0 (1+ pos) limit))
             (t (list 1 0 90 0 0 0 0 0 pos limit)))))
    (list obs next)))
(fgl::def-fgl-thm s14-actual-cursor-advance-and-handshake
 (implies (and (bitp busy) (bitp fault) (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age)
               (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
               (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
               (bitp rst) (bitp clear) (bitp start) (unsigned-byte-p 7 first) (unsigned-byte-p 7 last)
               (unsigned-byte-p 4 op) (unsigned-byte-p 8 first-pc) (bitp lastp)
               (unsigned-byte-p 10 ni) (unsigned-byte-p 10 nj) (unsigned-byte-p 10 nk)
               (bitp dr) (bitp dv) (bitp df) (bitp rr) (bitp rv) (bitp rf)
               (bitp ev) (bitp ef) (bitp erange))
 (let* ((s (list busy fault pc age i j k ell pos limit))
        (env (pairlis$ *s14-cursor-inputs*
                      (append s (list rst clear start first last op first-pc lastp ni nj nk
                                      dr dv df rr rv rf ev ef erange)))))
   (equal (list (svexlist-eval *s14-cursor-observed* env) (svexlist-eval *s14-cursor-registers* env))
          (s14-control-expected s rst clear start first last op first-pc lastp ni nj nk
                                dr dv df rr rv rf ev ef erange))))
 :rule-classes nil)
; Enter an eight-edge active slot. Before cancellation the published busy flag
; is high. After cancellation the serial engine may see arbitrary busy levels.
(defun s14-slot-serial-history (n rx p active pins sendings busies dones lengths)
  (if (zp n) nil
    (let* ((busy (if (or (eql active 1) (logbitp 0 busies)) 1 0))
           (sample (list 1 (logcar pins) (logcar sendings) busy (logcar dones) (loghead 8 lengths)))
           (front (list rx p))
           (env (s14-front-env front sample))
           (start (with-fast-alist env (svex-eval (nth 2 *s14-dispatch-eqs*) env)))
           (row (s14-clear-step front sample))
           (next (cadr row))
           (clear (car row)))
      (cons (list sample start clear)
            (s14-slot-serial-history (1- n) (car next) (cadr next)
                (if (eql clear 1) 0 active) (ash pins -1) (ash sendings -1) (ash busies -1)
                (ash dones -1) (ash lengths -8))))))
(defun s14-no-step-in (rows)
  (if (endp rows) t
    (and (equal (cadar rows) 0) (s14-no-step-in (cdr rows)))))
(fgl::def-fgl-thm s14-serial-cannot-restart-rms-slot
 (let ((rx (list phase count idx shift meta sync valid byte))
       (p (list pidx op lo hi crc)))
 (implies (and (s14-rx-widths rx) (unsigned-byte-p 3 pidx) (< pidx 5)
               (unsigned-byte-p 8 op) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
               (unsigned-byte-p 8 pins) (unsigned-byte-p 8 sendings) (unsigned-byte-p 8 busies)
               (unsigned-byte-p 8 dones) (unsigned-byte-p 64 lengths))
          (s14-no-step-in (s14-slot-serial-history 8 rx p 1 pins sendings busies dones lengths))))
 :rule-classes nil)
