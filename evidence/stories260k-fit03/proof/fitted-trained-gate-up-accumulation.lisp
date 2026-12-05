; Connect trained W1 and W3 products to their addressed physical accumulators and frame the original input vectors.
(in-package "SV")
(include-book "fitted-trained-normalized-matrix-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-fw-norm-writers* '(9 66 97))
(defun ts-fw-write-enable () (ts-qd-selected (ts-ret-inactive *ts-fw-norm-writers*) (ts-head-activation-write-enable)))
(ts-factor-compare (ts-fw-write-enable) (ts-sscan-zero) ts-fw-the-three-normalizers-are-the-only-enabled-writers)
(local (defthmd ts-fw-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fw-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-fw-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-fw-known-equality ts-fw-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-fw-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-fw-reached-nonwriter
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (integer-listp writers) (unsigned-byte-p 8 pc) (not (member-equal pc writers)))
     (equal (svex-eval (ts-ret-inactive writers) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-inactive ts-fw-sites-equality ts-fw-known-equality
      ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fw-bitand ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fw-write-off
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-fw-norm-writers*)))
    (equal (svex-eval (ts-head-activation-write-enable) env) 0)))
 :hints (("Goal" :use (ts-fw-the-three-normalizers-are-the-only-enabled-writers
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-inactive *ts-fw-norm-writers*)) (rhs (ts-head-activation-write-enable))))
    :in-theory (union-theories '(ts-fw-write-enable ts-sscan-zero ts-fw-reached-nonwriter ts-row-eval-of-integer ts-qd-selected
         (:e integer-listp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells
 (let ((pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-fw-norm-writers*)))
     (equal (ts-head-activation-column-word probe (ts-row-state-after prior p)) (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :use ((:instance ts-fw-write-off (env (ts-qn-env p prior)))
       (:instance ts-head-activation-write-clock-is-the-physical-update (rst (car p)) (rx (cadr p)))
       (:instance ts-head-activation-write-syntax-denotes-the-port (env (ts-qn-env p prior)))
       (:instance ts-head-activation-register-is-observed-from-the-physical-state (name "ram_MEM") (rst (car p)) (rx (cadr p)))
       (:instance ts-head-activation-column-ignores-framing (column probe)
           (word (svex-eval (ts-head-activation-current-register "ram_MEM") (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-head-activation-column-word ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons
       (:e member-equal) (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-fw-slot-p (n pc row pins prior)
 (if (zp n) t (let ((i (1- n))) (and (ts-qn-bits-p (nth i pins))
     (ts-gw-clock-p (equal pc 68) pc i row (ts-mp-env-at i pins prior)) (ts-fw-slot-p i pc row pins prior)))))
(local (defun ts-fw-count (n) (if (zp n) 0 (1+ (ts-fw-count (1- n))))))

(local (defthmd ts-fw-slot-has-the-common-schedule
 (implies (ts-fw-slot-p n pc row pins prior) (ts-ssm-window-p n pc pins prior))
 :hints (("Goal" :induct (ts-fw-count n)
      :in-theory (union-theories '((:induction ts-fw-count) ts-fw-slot-p ts-ssm-window-p ts-gw-clock-p zp) (theory 'minimal-theory))))))
(local (defthmd ts-fw-slot-clock
 (implies (and (natp n) (natp i) (< i n) (ts-fw-slot-p n pc row pins prior))
    (and (ts-qn-bits-p (nth i pins)) (ts-gw-clock-p (equal pc 68) pc i row (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-fw-count n) :in-theory (union-theories '((:induction ts-fw-count) ts-fw-slot-p natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fw-ordinary-and-opposite
 (implies (and (member-equal pc '(68 72)) (booleanp gatep))
  (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-fw-norm-writers*))
       (implies (not (equal gatep (equal pc 68))) (not (member-equal pc (ts-gw-writers gatep))))))
 :hints (("Goal" :cases (gatep (equal pc 68)) :in-theory (enable booleanp member-equal ts-gw-writers)))))
(local (defthmd ts-fw-physical-next
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-fw-edge
 (let* ((st (ts-mp-state-at i pins prior)) (env (ts-mp-env-at i pins prior))
        (data (svex-eval (ts-head-score-word-form "head_score" 40) env)))
 (implies (and (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe) (natp i) (ts-qn-bits-p (nth i pins))
          (ts-gw-clock-p (equal pc 68) pc i row env))
     (equal (ts-gw-word gatep probe (ts-mp-state-at (1+ i) pins prior))
       (if (and (equal gatep (equal pc 68)) (equal i 7) (equal probe row)) (4vec-concat 40 data 0) (ts-gw-word gatep probe st)))))
 :hints (("Goal" :use (ts-fw-ordinary-and-opposite
      (:instance ts-gw-the-gate-and-up-writers-install-the-full-forty-bit-result-and-preserve-all-other-rows (age i)
        (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
      (:instance ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell (p (nth i pins)) (prior (ts-mp-state-at i pins prior))) ts-fw-physical-next)
   :cases ((equal gatep (equal pc 68)))
   :in-theory (union-theories '(ts-fw-physical-next ts-mp-env-at ts-gw-clock-p ts-factor-clock-p
     car-cons cdr-cons endp (:e natp) (:e zp) (:e equal) (:e endp) (:e consp) (:e binary-+)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fw-early-count
 (implies (and (posp n) (<= n 7))
    (and (natp (1- n)) (<= (1- n) 7) (not (equal (1- n) 7)) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd ts-fw-early-memory
 (implies (and (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe) (natp n) (<= n 7) (ts-fw-slot-p n pc row pins prior))
    (equal (ts-gw-word gatep probe (ts-mp-state-at n pins prior)) (ts-gw-word gatep probe prior)))
 :hints (("Goal" :induct (ts-fw-count n) :in-theory (union-theories '((:induction ts-fw-count) ts-fw-slot-p zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-fw-early-count (:instance ts-fw-edge (i (1- n))))
      :in-theory (union-theories '(ts-fw-slot-p posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-fw-eight-clocks-contain-the-first-seven
 (implies (ts-fw-slot-p 8 pc row pins prior) (ts-fw-slot-p 7 pc row pins prior))
 :hints (("Goal" :expand ((ts-fw-slot-p 8 pc row pins prior)) :in-theory (union-theories '((:e zp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-fw-slot-updates-a-single-cell
 (let ((data (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior))))
 (implies (and (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe) (ts-fw-slot-p 8 pc row pins prior))
    (equal (ts-gw-word gatep probe (ts-mp-state-at 8 pins prior))
       (if (and (equal gatep (equal pc 68)) (equal probe row)) (4vec-concat 40 data 0) (ts-gw-word gatep probe prior)))))
 :hints (("Goal" :use (ts-fw-eight-clocks-contain-the-first-seven (:instance ts-fw-early-memory (n 7)) (:instance ts-fw-edge (i 7)) (:instance ts-fw-slot-clock (i 7) (n 8)))
    :in-theory (union-theories '((:e binary-+) (:e natp) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fw-names
 (implies (member-equal pc '(68 72))
    (equal (ts-fr-word (ts-fr-weight-bank pc) row prior) (ts-gw-word (equal pc 68) row prior)))
 :hints (("Goal" :cases ((equal pc 68)) :in-theory (enable ts-fr-word ts-fr-plane-word ts-gw-word ts-gw-plane ts-fr-path ts-gw-path
           ts-fr-weight-bank ts-fr-bank-name member-equal)))))
(local (fgl::def-fgl-thm ts-fw-storing-low-forty-bits
 (equal (4vec-concat 40 (loghead 40 v) 0) (loghead 40 v))))
(defun ts-fw-increment (pc ell row col ram tape prior)
 (let ((w (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape)))
   (* w (logext 16 (ts-head-activation-column-word col prior)))))
(defthmd ts-fw-gate-and-up-macs-add-the-trained-product-to-the-original-cell-and-retain-every-other-cell
 (let ((acc (ts-gw-word (equal pc 68) row prior)))
 (implies (and (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe)
       (ts-fu-coordinate-p pc ell row col pins prior) (ts-fw-slot-p 8 pc row pins prior)
       (unsigned-byte-p 40 acc) (unsigned-byte-p 16 (ts-head-activation-column-word col prior)))
   (equal (ts-gw-word gatep probe (ts-mp-state-at 8 pins prior))
      (if (and (equal gatep (equal pc 68)) (equal probe row))
         (loghead 40 (+ acc (ts-fw-increment pc ell row col ram tape prior))) (ts-gw-word gatep probe prior)))))
 :hints (("Goal" :use ((:instance ts-fw-storing-low-forty-bits (v (+ (ts-gw-word (equal pc 68) row prior) (ts-fw-increment pc ell row col ram tape prior))))
      ts-fw-names ts-fw-slot-updates-a-single-cell (:instance ts-fw-slot-has-the-common-schedule (n 8))
      ts-fu-the-five-matrix-instructions-send-the-trained-dot-product-step-to-the-write-bus)
    :in-theory (union-theories '(ts-fw-increment) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fw-frame-edge
 (let ((st (ts-mp-state-at i pins prior)) (out (ts-mp-state-at (1+ i) pins prior)))
 (implies (and (member-equal pc '(68 72)) (unsigned-byte-p 6 probe) (natp i) (ts-qn-bits-p (nth i pins))
     (ts-gw-clock-p (equal pc 68) pc i row (ts-mp-env-at i pins prior)))
    (and (equal (ts-head-activation-column-word probe out) (ts-head-activation-column-word probe st))
         (equal (ts-x-word probe out) (ts-x-word probe st)))))
 :hints (("Goal" :use ((:instance ts-fw-every-instruction-outside-the-three-normalizers-preserves-all-normalized-activation-cells
          (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
      (:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :cases ((equal pc 68))
   :in-theory (union-theories '(ts-fw-physical-next ts-gw-clock-p ts-factor-clock-p ts-mp-env-at member-equal car-cons cdr-cons
       (:e unsigned-byte-p) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fw-previous (implies (posp n) (and (natp (1- n)) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defthmd ts-fw-gate-and-up-multiplications-preserve-the-normalized-vector-and-original-residual
 (implies (and (member-equal pc '(68 72)) (unsigned-byte-p 6 probe) (natp n) (ts-fw-slot-p n pc row pins prior))
    (and (equal (ts-head-activation-column-word probe (ts-mp-state-at n pins prior)) (ts-head-activation-column-word probe prior))
         (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior))))
 :hints (("Goal" :induct (ts-fw-count n) :in-theory (union-theories '((:induction ts-fw-count) ts-fw-slot-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fw-previous (:instance ts-fw-frame-edge (i (1- n))))
     :in-theory (union-theories '(ts-fw-slot-p zp posp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(zp natp (:e zp)) (theory 'minimal-theory)))))
