; Preserve the common divisor and original X vector while producing all 64 trained vocabulary activations.
(in-package "SV")
(include-book "fitted-normalizer-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Identify every program counter capable of writing either retained input.
(defconst *ts-ret-x-writers* '(1 58 89))
(defconst *ts-ret-den-writers* '(4 5 61 62 92 93))
(defun ts-ret-inactive (writers)
 (m5d-vg-all (list (ts-head-clock-sized 8 (ts-launch-observe :pc)) (m5d-vg-test '=== (ts-gm-sites writers) 0))))
(defun ts-ret-x-enable () (ts-qd-selected (ts-ret-inactive *ts-ret-x-writers*) (ts-sscan-enable)))
(ts-factor-compare (ts-ret-x-enable) (ts-sscan-zero) ts-ret-every-other-instruction-disables-x-ram-writes)
(defun ts-ret-den-enable () (m5d-vg-all (list (ts-ret-inactive *ts-ret-den-writers*) (ts-head-clock-sized 48 (ts-mp-den t nil)))))
(defun ts-ret-den (next) (ts-qd-selected (ts-ret-den-enable) (ts-mp-den t next)))
(ts-factor-compare (ts-ret-den t) (ts-ret-den nil) ts-ret-every-other-instruction-holds-the-denominator)

(local (defthmd ts-ret-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ret-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ret-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ret-known-equality ts-ret-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-ret-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-ret-reached-nonwriter
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (integer-listp writers) (unsigned-byte-p 8 pc) (not (member-equal pc writers)))
     (equal (svex-eval (ts-ret-inactive writers) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-inactive ts-ret-sites-equality ts-ret-known-equality
      ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-ret-bitand ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-disabled-write
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*))) (equal (svex-eval (ts-sscan-enable) env) 0)))
 :hints (("Goal" :use (ts-ret-every-other-instruction-disables-x-ram-writes
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-inactive *ts-ret-x-writers*)) (rhs (ts-sscan-enable))))
  :in-theory (union-theories '(ts-ret-x-enable ts-sscan-zero ts-ret-reached-nonwriter ts-row-eval-of-integer
      ts-qd-selected (:e integer-listp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-physical-write-shape
 (equal (svex-eval (ts-x-storage t) env) (svex-eval (ts-sscan-write-form) env))
 :hints (("Goal" :in-theory (union-theories '((:e ts-x-storage) (:e ts-sscan-write-form) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-inactive-write-selects-storage
 (implies (equal (svex-eval form env) 0)
   (equal (svex-eval (svex-call '?* (list form yes no)) env) (svex-eval no env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 4vec-? 3vec-?*)))))
(local (defthmd ts-ret-ram-frame
 (implies (and (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (not (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-ret-x-writers*)))
     (equal (svex-eval (ts-x-storage t) env) (4vec-concat 16384 (svex-eval (ts-x-storage nil) env) 0)))
 :hints (("Goal" :use (ts-ret-physical-write-shape ts-ret-disabled-write)
    :in-theory (union-theories '(ts-sscan-write-form ts-ret-inactive-write-selects-storage ts-row-eval-constant-width-concat
      ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-memory-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe)
          (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)))
          (not (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ret-x-writers*)))
     (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-ret-ram-frame (env (ts-qn-env p prior)))
        (:instance ts-row-state-form-denotes-actual-observed-clock (name '("core" "x_mem_x_mem_0_0_s" . "ram_MEM"))
             (rst (car p)) (rx (cadr p)))
        (:instance ts-head-activation-column-ignores-framing (column probe) (word (svex-eval (ts-x-storage nil) (ts-qn-env p prior))))
        ts-ret-memory-binding)
   :in-theory (union-theories '(ts-x-word ts-x-storage ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ret-den-gate
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-den-writers*)) (unsigned-byte-p 48 (svex-eval (ts-mp-den t nil) env)))
     (equal (svex-eval (ts-ret-den-enable) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-enable ts-ret-reached-nonwriter ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-ret-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand)
     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ret-only-six-instructions-can-overwrite-a-defined-denominator
 (let* ((env (ts-qn-env p prior)) (pc (svex-eval (ts-launch-observe :pc) env)))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-den-writers*))
               (unsigned-byte-p 48 (ts-rad-value p prior)))
    (equal (ts-rad-value q (ts-row-state-after prior p)) (ts-rad-value p prior))))
 :hints (("Goal" :use ((:instance ts-ret-den-gate (env (ts-qn-env p prior)))
     (:instance ts-ret-every-other-instruction-holds-the-denominator (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-den-enable)) (rhs (ts-mp-den t nil)) (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-ret-den-enable)) (rhs (ts-mp-den t t)) (env (ts-qn-env p prior)))
     (:instance ts-rad-a-physical-state-word-follows-one-clock (path '("core" . "den_q")) (width 48)))
    :in-theory (union-theories '(ts-rad-value ts-mp-den ts-ret-den ts-qd-selected ts-factor-rising-env
       (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Carry the input RAM and divisor through each reached row, including the denominator fetch.
(local (defthmd ts-ret-den-word
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun ts-ret-den-value (prior) (ts-rad-value nil prior))
(local (defthmd ts-ret-den-independent-of-pins
 (equal (ts-rad-value p prior) (ts-ret-den-value prior))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-value ts-ret-den-word) (theory 'minimal-theory))))))
(local (defthmd ts-ret-program-counter-field
 (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp)
          (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ret-all-four-row-instructions-are-nonwriters
 (implies (ts-frame-slot-p slot) (let ((pc (nth 2 (ts-frame-stop-state slot row pos))))
     (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-x-writers*)) (not (member-equal pc *ts-ret-den-writers*)))))
 :hints (("Goal" :in-theory (union-theories '(ts-frame-slot-p ts-frame-stop-state ts-frame-coordinate ts-norm-cursor
      unsigned-byte-p integer-range-p nth (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e expt)
      (:e car) (:e cdr) (:e endp) (:e consp) (:e integerp) (:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-one-final-row-clock
 (implies (and (ts-frame-slot-p slot) (ts-nw-aligned-p slot row pos p prior) (ts-qn-bits-p p)
           (unsigned-byte-p 6 probe) (unsigned-byte-p 48 (ts-ret-den-value prior)))
   (and (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior))
        (equal (ts-ret-den-value (ts-row-state-after prior p)) (ts-ret-den-value prior))))
 :hints (("Goal" :use (ts-ret-all-four-row-instructions-are-nonwriters (:instance ts-ret-program-counter-field (env (ts-qn-env p prior)))
    ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
    (:instance ts-ret-only-six-instructions-can-overwrite-a-defined-denominator (q nil)))
   :in-theory (union-theories '(ts-nw-aligned-p ts-ret-den-independent-of-pins) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-row-lengths
 (implies (and (natp slot) (consp pins) (<= (+ slot (len pins)) 152))
    (and (ts-frame-slot-p slot) (natp (1+ slot)) (<= (+ (1+ slot) (len (cdr pins))) 152)))
 :hints (("Goal" :expand (len pins) :in-theory (enable ts-frame-slot-p unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(defthmd ts-ret-a-final-normalization-row-preserves-both-original-inputs
 (implies (and (natp slot) (<= (+ slot (len pins)) 152) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
     (ts-run-contacts-p pins prior) (ts-nw-aligned-p slot row pos (car (append pins future)) prior)
     (unsigned-byte-p 6 probe) (unsigned-byte-p 48 (ts-ret-den-value prior)))
   (and (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior))
        (equal (ts-ret-den-value (ts-row-replay pins prior)) (ts-ret-den-value prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct slot pins prior)
   :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-run-contacts-p ts-row-replay binary-append
          ts-qn-bits-p ts-qn-env endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
           (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-ret-row-lengths (:instance ts-ret-one-final-row-clock (p (car pins)))
     (:instance ts-nw-one-real-clock-advances-the-row-and-divider-together (pin (car pins)) (future (car (append (cdr pins) future)))))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ret-prefix-pcs
 (let ((pc (ts-mp-pc-at i))) (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-den-writers*)) ))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-pc-at (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ret-prefix-step
 (implies (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-mp-pc-at i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))
               (unsigned-byte-p 48 (ts-ret-den-value (ts-mp-state-at i pins prior))))
    (equal (ts-ret-den-value (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)))
           (ts-ret-den-value (ts-mp-state-at i pins prior))))
 :hints (("Goal" :use (ts-ret-prefix-pcs (:instance ts-ret-only-six-instructions-can-overwrite-a-defined-denominator
         (q nil) (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-factor-clock-p ts-mp-env-at ts-ret-den-independent-of-pins) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-ret-count (n) (if (zp n) 0 (1+ (ts-ret-count (1- n))))))
(local (defthmd ts-ret-prefix-den
 (implies (and (ts-mp-prefix-p n pins prior) (unsigned-byte-p 48 (ts-ret-den-value prior)))
  (equal (ts-ret-den-value (ts-mp-state-at n pins prior)) (ts-ret-den-value prior)))
 :hints (("Goal" :induct (ts-ret-count n) :in-theory (union-theories '((:induction ts-ret-count) ts-mp-prefix-p ts-mp-state-at)
      (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-ret-prefix-step (i (1- n))))))))
(local (defthmd ts-ret-den-from-named-state
 (equal (svex-eval (ts-mp-den t nil) (ts-mp-env-at n pins prior)) (ts-ret-den-value (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-ret-den-independent-of-pins (p (nth n pins)) (prior (ts-mp-state-at n pins prior))))
      :in-theory (union-theories '(ts-rad-value ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ret-the-divisor-fetched-for-each-column-is-the-row-entry-denominator
 (let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
       (ts-nw-aligned-p 0 row pos (car pins) prior) (unsigned-byte-p 48 (ts-ret-den-value prior)))
     (equal (ts-mp-denominator parts prior) (ts-ret-den-value prior))))
 :hints (("Goal" :use (ts-nw-the-normalization-preparation-uses-144-clocks
    (:instance ts-mp-the-reached-normalization-row-establishes-its-first-eighteen-clock-conditions (n 16) (pins (ts-nw-prep parts)))
    (:instance ts-ret-prefix-den (n 16) (pins (ts-nw-prep parts))))
   :in-theory (union-theories '(ts-mp-denominator ts-ret-den-from-named-state (:e <) (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ret-record-p (record prior)
 (let* ((parts (car record)) (prep (ts-nw-prep parts)) (clip (cadr record)))
  (and (ts-nw-layout-p parts) (equal (len clip) 8) (ts-run-contacts-p prep prior)
       (ts-run-contacts-p clip (ts-row-replay prep prior)))))
(defun ts-ret-first-pin (record) (car (ts-nw-prep (car record))))
(local (defthmd ts-ret-prep-starts
 (implies (ts-nw-layout-p parts) (consp (ts-nw-prep parts)))
 :hints (("Goal" :cases ((consp (ts-nw-prep parts))) :use (ts-nw-the-normalization-preparation-uses-144-clocks)
    :expand ((len (ts-nw-prep parts))) :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-append-head
 (implies (consp a) (equal (car (append a b)) (car a)))
 :hints (("Goal" :in-theory (enable binary-append)))))
(local (defthmd ts-ret-len-consp
 (implies (equal (len clip) 8) (consp clip)) :hints (("Goal" :expand (len clip) :in-theory (enable endp)))))
(defthmd ts-ret-a-row-keeps-its-original-x-cell-and-divisor-for-the-following-column
 (let* ((p (car record)) (prep (ts-nw-prep p)) (after (ts-nw-next record prior)))
 (implies (and (ts-ret-record-p record prior) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
     (ts-nw-aligned-p 0 row pos (car prep) prior) (unsigned-byte-p 48 (ts-ret-den-value prior)))
   (and (equal (ts-x-word probe after) (ts-x-word probe prior)) (equal (ts-ret-den-value after) (ts-ret-den-value prior))
        (ts-nw-aligned-p 152 row pos next after))))
 :hints (("Goal" :use ((:instance ts-nw-the-normalization-preparation-uses-144-clocks (parts (car record)))
     (:instance ts-nw-the-reached-engine-supplies-the-entire-row-clock-history (slot 0) (stop 144)
          (pins (ts-nw-prep (car record))) (future (cadr record)))
     (:instance ts-nw-the-reached-engine-supplies-the-entire-row-clock-history (slot 144) (stop 152)
          (pins (cadr record)) (future (list next)) (prior (ts-row-replay (ts-nw-prep (car record)) prior)))
     (:instance ts-ret-a-final-normalization-row-preserves-both-original-inputs (slot 0)
          (pins (ts-nw-prep (car record))) (future (cadr record)))
     (:instance ts-ret-a-final-normalization-row-preserves-both-original-inputs (slot 144)
          (pins (cadr record)) (future (list next)) (prior (ts-row-replay (ts-nw-prep (car record)) prior))))
   :in-theory (union-theories '(ts-ret-record-p ts-nw-next ts-frame-next-row ts-ret-append-head ts-ret-prep-starts ts-ret-len-consp
        car-cons (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ret-47-fits-48
 (implies (unsigned-byte-p 47 d) (unsigned-byte-p 48 d))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-ret-each-normalized-row-uses-the-entry-x-word-gain-and-common-divisor
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
          (ts-ret-record-p record prior) (ts-nw-aligned-p 0 row pos (ts-ret-first-pin record) prior)
          (unsigned-byte-p 16 (ts-x-word row prior)) (posp (ts-ret-den-value prior)) (unsigned-byte-p 47 (ts-ret-den-value prior)))
    (equal (ts-head-activation-column-word probe (ts-nw-next record prior))
      (if (equal probe row) (ts-x-normalized-word row prior (ts-ret-den-value prior)) (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :use ((:instance ts-x-final-normalization-uses-the-addressed-activation-and-the-trained-gain
             (parts (car record)) (clip (cadr record)))
         (:instance ts-ret-the-divisor-fetched-for-each-column-is-the-row-entry-denominator (parts (car record)))
         (:instance ts-ret-47-fits-48 (d (ts-ret-den-value prior))))
   :in-theory (union-theories '(ts-ret-record-p ts-ret-first-pin ts-nw-next) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Apply all 64 trained gain coefficients to the entry vector in order.
(local (defthmd ts-ret-index-bounds
 (implies (and (posp n) (<= n 64))
  (and (unsigned-byte-p 6 (- 64 n)) (natp (1- n)) (<= (1- n) 64)
       (equal (1+ (- 64 n)) (- 64 (1- n))) (equal (< (- 64 n) 63) (< 1 n))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-ret-one-row-preserves-the-input-vector
 (implies (and (natp n) (<= n 64) (ts-ret-record-p record prior) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
   (ts-nw-aligned-p 0 row pos (ts-ret-first-pin record) prior) (unsigned-byte-p 48 (ts-ret-den-value prior)))
  (equal (ts-sscan-vector n (ts-nw-next record prior)) (ts-sscan-vector n prior)))
 :hints (("Goal" :induct (ts-ret-count n) :in-theory (union-theories '((:induction ts-ret-count) ts-sscan-vector zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-ret-index-bounds
      (:instance ts-ret-a-row-keeps-its-original-x-cell-and-divisor-for-the-following-column (probe (- 64 n)) (next nil)))
      :in-theory (union-theories '(ts-ret-first-pin ts-sscan-vector zp natp posp) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(defun ts-ret-trace-p (n records prior)
 (if (zp n) (endp records)
   (and (consp records) (ts-ret-record-p (car records) prior)
        (ts-ret-trace-p (1- n) (cdr records) (ts-nw-next (car records) prior)))))
(defun ts-ret-after (n records prior)
 (if (zp n) prior (ts-ret-after (1- n) (cdr records) (ts-nw-next (car records) prior))))
(defun ts-ret-next-pin (records future) (if (consp records) (ts-ret-first-pin (car records)) future))
(defun ts-ret-aligned (n records pos future prior)
 (let ((p (ts-ret-next-pin records future)))
  (if (zp n) (equal (ts-body-state (ts-qn-env p prior)) (list 1 0 98 0 0 0 0 0 pos pos))
       (ts-nw-aligned-p 0 (- 64 n) pos p prior))))
(local (defthmd ts-ret-trace-opens
 (implies (and (posp n) (ts-ret-trace-p n records prior))
 (and (consp records) (ts-ret-record-p (car records) prior)
      (ts-ret-trace-p (1- n) (cdr records) (ts-nw-next (car records) prior))))
 :hints (("Goal" :expand ((ts-ret-trace-p n records prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-ret-at-end-of-row
 (implies (and (posp n) (<= n 64)
               (ts-nw-aligned-p 152 (- 64 n) pos (ts-ret-next-pin records future) prior))
    (ts-ret-aligned (1- n) records pos future prior))
 :hints (("Goal" :use (ts-ret-index-bounds)
    :in-theory (union-theories '(ts-ret-aligned ts-nw-aligned-p ts-frame-stop-state ts-frame-after-row
         natp posp zp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-one-probe-keeps-the-same-formula
 (implies (and (equal (ts-x-word probe after) (ts-x-word probe prior))
               (equal (ts-ret-den-value after) (ts-ret-den-value prior)))
   (equal (ts-x-normalized-word probe after (ts-ret-den-value after))
          (ts-x-normalized-word probe prior (ts-ret-den-value prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-x-normalized-word) (theory 'minimal-theory))))))
(defun ts-ret-eligible (n records pos future prior)
 (and (ts-ret-trace-p n records prior) (ts-ret-aligned n records pos future prior)
      (ts-sscan-defined-p (ts-sscan-vector n prior)) (posp (ts-ret-den-value prior)) (unsigned-byte-p 47 (ts-ret-den-value prior))))
(local (defthmd ts-ret-reached-row-establishes-the-following-row
 (let ((after (ts-nw-next (car records) prior)) (row (- 64 n)))
  (implies (and (posp n) (<= n 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe) (ts-ret-eligible n records pos future prior))
   (and (ts-ret-eligible (1- n) (cdr records) pos future after)
        (equal (ts-ret-den-value after) (ts-ret-den-value prior))
        (equal (ts-x-normalized-word probe after (ts-ret-den-value after)) (ts-x-normalized-word probe prior (ts-ret-den-value prior)))
        (equal (ts-head-activation-column-word probe after)
             (if (equal probe row) (ts-x-normalized-word row prior (ts-ret-den-value prior)) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use (ts-ret-index-bounds ts-ret-trace-opens
    (:instance ts-ret-47-fits-48 (d (ts-ret-den-value prior)))
    (:instance ts-ret-at-end-of-row (prior (ts-nw-next (car records) prior)) (records (cdr records)))
    (:instance ts-ret-one-probe-keeps-the-same-formula (after (ts-nw-next (car records) prior)))
    (:instance ts-ret-one-row-preserves-the-input-vector (n (1- n)) (record (car records)) (row (- 64 n)))
    (:instance ts-ret-a-row-keeps-its-original-x-cell-and-divisor-for-the-following-column
        (next (ts-ret-next-pin (cdr records) future)) (record (car records)) (row (- 64 n)))
    (:instance ts-ret-each-normalized-row-uses-the-entry-x-word-gain-and-common-divisor (record (car records)) (row (- 64 n))))
   :expand ((ts-sscan-vector n prior))
   :in-theory (union-theories '(ts-ret-eligible ts-ret-aligned ts-ret-next-pin ts-ret-first-pin ts-sscan-defined-p
         endp car-cons cdr-cons natp posp zp (:e endp) (:e consp) (:e car) (:e cdr) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ret-probe-index
 (implies (and (posp n) (<= n 64) (unsigned-byte-p 6 probe))
   (and (equal (<= (- 64 (1- n)) probe) (< (- 64 n) probe))
        (equal (<= (- 64 n) probe) (or (equal (- 64 n) probe) (< (- 64 n) probe)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp)))))
(defthmd ts-ret-the-remaining-columns-contain-their-original-word-with-trained-gain-and-common-divisor
 (let ((after (ts-ret-after n records prior)))
 (implies (and (natp n) (<= n 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-ret-eligible n records pos future prior))
    (and (equal (ts-head-activation-column-word probe after)
            (if (<= (- 64 n) probe) (ts-x-normalized-word probe prior (ts-ret-den-value prior))
                    (ts-head-activation-column-word probe prior)))
         (equal (ts-body-state (ts-qn-env future after)) (list 1 0 98 0 0 0 0 0 pos pos)))))
 :hints (("Goal" :induct (ts-ret-after n records prior)
     :in-theory (union-theories '((:induction ts-ret-after) ts-ret-after zp natp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-ret-reached-row-establishes-the-following-row ts-ret-index-bounds ts-ret-probe-index)
   :expand ((ts-ret-after n records prior))
   :in-theory (union-theories '(posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-ret-eligible ts-ret-aligned ts-ret-next-pin ts-ret-trace-p ts-ret-after
        endp natp zp unsigned-byte-p integer-range-p (:e expt) (:e binary-+) (:e unary--) (:e <) (:e zp) (:e equal))
         (theory 'minimal-theory)))))
(defthmd ts-ret-all-sixty-four-trained-normalization-results-reach-the-vocabulary-frame
 (let ((after (ts-ret-after 64 records prior)))
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe) (ts-ret-eligible 64 records pos future prior))
    (and (equal (ts-head-activation-column-word probe after) (ts-x-normalized-word probe prior (ts-ret-den-value prior)))
         (equal (ts-body-state (ts-qn-env future after)) (list 1 0 98 0 0 0 0 0 pos pos)))))
 :hints (("Goal" :use ((:instance ts-ret-the-remaining-columns-contain-their-original-word-with-trained-gain-and-common-divisor (n 64)))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e <) (:e unary--) (:e binary-+) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
