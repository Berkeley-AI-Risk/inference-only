; Trace the input activation from the actual 16-bit X RAM cell at final normalization row entry.
(in-package "SV")
(include-book "fitted-normalization-gain" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-x-storage (next)
 (if next (ts-row-fitted-state-form '("core" "x_mem_x_mem_0_0_s" . "ram_MEM"))
     (svex-var (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")))))
(defun ts-x-out (next) (ts-launch-word 16 '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync") next))
(defun ts-x-address ()
 (svex-call 'concat (list 4 0 (s14-public-limit-term 6 (ts-gain-row)))))

; Reconstruct the fitted memory primitive's output and check its enable and address.
(defun ts-x-qreg (next) (let ((name '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync")))
  (if next (ts-row-fitted-state-form name) (svex-var (s14-public-register-key name)))))
(defun ts-x-first-lane ()
 (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-x-qreg t)))))
(defun ts-x-enable () (ts-head-activation-argument 0 (ts-x-first-lane)))
(defun ts-x-base () (ts-head-activation-argument 0 (ts-head-activation-argument 1 (ts-x-first-lane))))
(defun ts-x-framed () (svex-call 'concat (list 16384 (ts-x-storage nil) (4vec-x))))
(defun ts-x-lanes () (ts-row-read-lanes 16 0 (ts-x-base) (ts-x-enable) (ts-x-framed) (ts-x-qreg nil)))
(defun ts-x-whole-output ()
 (svex-call 'concat (list 32 (svex-call 'concat (list 16 (ts-x-lanes) (svex-call 'rsh (list 16 (ts-x-qreg nil))))) 0)))
(defthmd ts-x-the-reconstructed-word-is-the-fitted-memory-output
 (equal (svex-eval (ts-x-qreg t) env) (svex-eval (ts-x-whole-output) env))
 :hints (("Goal" :use ((:instance svex-rewrite-top-correct (x (ts-x-qreg t))) (:instance svex-rewrite-top-correct (x (ts-x-whole-output))))
  :in-theory (union-theories '((:e ts-x-qreg) (:e ts-x-whole-output) (:e svex-rewrite-top) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-x-sixteen-output-bits-come-from-the-physical-read-lanes
 (equal (svex-eval (ts-x-out t) env) (4vec-concat 16 (svex-eval (ts-x-lanes) env) 0))
 :hints (("Goal" :use (ts-x-the-reconstructed-word-is-the-fitted-memory-output)
   :in-theory (union-theories '(ts-x-out ts-launch-word ts-x-qreg s14-public-limit-term ts-x-whole-output ts-row-eval-constant-width-concat
         ts-row-eval-of-integer ts-head-activation-low-word-ignores-upper-concats (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defun ts-x-physical-control (age address actual)
 (ts-qd-selected (ts-gain-enabled age)
   (if address (if actual (ts-x-base) (ts-x-address)) (if actual (ts-x-enable) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-x-physical-control 0 t t) (ts-x-physical-control 0 t nil) ts-x-the-read-bit-address-is-the-normalization-row-times-sixteen)
(ts-factor-compare (ts-x-physical-control 0 nil t) (ts-x-physical-control 0 nil nil) ts-x-the-row-entry-asserts-memory-read)
(ts-factor-compare (ts-x-physical-control 1 nil t) (ts-x-physical-control 1 nil nil) ts-x-the-next-clock-clears-memory-read)

; Interpret the structural read as a word-valued operation.
(local (defthmd ts-x-six-bit-limit-is-identity
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-x-the-sized-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-x-six-bit-limit-is-identity ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-x-physical-read-control
 (implies (and (equal (svex-eval (ts-gain-enabled 0) env) 1) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)))
    (and (equal (svex-eval (ts-x-enable) env) 1) (equal (svex-eval (ts-x-base) env) (* 16 (svex-eval (ts-gain-row) env)))))
 :hints (("Goal" :use (ts-x-the-read-bit-address-is-the-normalization-row-times-sixteen ts-x-the-row-entry-asserts-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-x-address)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-x-base)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 0)) (rhs 1)))
   :in-theory (union-theories '(ts-x-physical-control ts-qd-selected ts-x-the-sized-row-offset ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-x-physical-hold-control
 (implies (equal (svex-eval (ts-gain-enabled 1) env) 1) (equal (svex-eval (ts-x-enable) env) 0))
 :hints (("Goal" :use (ts-x-the-next-clock-clears-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gain-enabled 1)) (rhs 0)))
   :in-theory (union-theories '(ts-x-physical-control ts-qd-selected ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-x-a-qualified-bank-read-loads-the-actual-addressed-activation
 (let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (equal (svex-eval (ts-gain-enabled 0) env) 1))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env)))))
 :hints (("Goal" :use (ts-x-physical-read-control ts-x-sixteen-output-bits-come-from-the-physical-read-lanes
      (:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env)))
      (:instance ts-head-activation-read-ignores-padding-at-a-valid-column (col (svex-eval (ts-gain-row) env)) (word (svex-eval (ts-x-storage nil) env)))
      (:instance ts-row-read-lanes-form-selected-slice (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable)) (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-framed ts-row-eval-constant-width-concat ts-row-eval-of-integer svex-eval-of-quoted
             (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp (:e bitp) (:e unsigned-byte-p) fix acl2::unicity-of-0 acl2::commutativity-of-+  (:e integerp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-x-a-qualified-hold-retains-all-sixteen-read-bits
 (implies (equal (svex-eval (ts-gain-enabled 1) env) 1) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env)))
 :hints (("Goal" :use (ts-x-sixteen-output-bits-come-from-the-physical-read-lanes ts-x-physical-hold-control
    (:instance ts-head-activation-disabled-lanes-hold-without-address (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable))
           (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-out ts-launch-word ts-x-qreg s14-public-limit-term ts-row-eval-constant-width-concat
        ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen (:e natp) (:e integerp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Follow the word across two actual clocks and through the remainder of the row.
(defun ts-x-word (row prior)
  (4vec-part-select (* 16 row) 16
     (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior)))

(local (defthmd ts-x-storage-is-the-physical-state-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-x-read-output-follows-one-physical-clock
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-x-out nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-x-out t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
     (name '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync")) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-x-out ts-launch-word
       s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
       svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp)
       mv-nth car-cons cdr-cons (:e natp) (:e integerp) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix)
       (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-x-two-physical-clocks-deliver-the-addressed-ram-cell
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
       (unsigned-byte-p 6 (svex-eval (ts-gain-row) read))
       (equal (svex-eval (ts-gain-enabled 0) read) 1)
       (equal (svex-eval (ts-gain-enabled 1) hold) 1))
     (equal (svex-eval (ts-factor-x) issue) (ts-x-word (svex-eval (ts-gain-row) read) prior))))
 :hints (("Goal" :use (ts-x-read-output-follows-one-physical-clock
   (:instance ts-x-read-output-follows-one-physical-clock (p q) (q r) (prior (ts-row-state-after prior p)))
   (:instance ts-x-a-qualified-bank-read-loads-the-actual-addressed-activation (env (ts-qn-env p prior)))
   (:instance ts-x-a-qualified-hold-retains-all-sixteen-read-bits (env (ts-factor-rising-env p q prior))))
   :in-theory (union-theories '(ts-x-word ts-x-storage-is-the-physical-state-binding ts-factor-rising-env
      ts-factor-x ts-x-out (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-x-the-normalization-multiplier-issues-the-entry-states-addressed-cell
 (let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (ts-run-contacts-p pins prior)
                (ts-nw-aligned-p 0 row pos (car pins) prior) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
    (equal (svex-eval (ts-factor-x) (ts-mp-env-at 2 pins prior)) (ts-x-word row prior))))
 :hints (("Goal" :use (ts-gain-a-reached-row-enables-its-activation-and-weight-reads
   (:instance ts-x-two-physical-clocks-deliver-the-addressed-ram-cell (p (car (ts-nw-prep parts)))
     (q (cadr (ts-nw-prep parts))) (r (caddr (ts-nw-prep parts)))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defun ts-x-normalized-word (row prior denominator)
 (let* ((activation (logext 16 (ts-x-word row prior)))
        (gain (nth (+ 259968 row) (s14-fixed-weight-words)))
        (numerator (* 512 (* activation gain)))
        (quotient (acl2::tp-value :div (list (list :immediate numerator) (list :immediate denominator)))))
   (loghead 16 (acl2::tp-value :sat (list (list :a quotient))))))

(defthmd ts-x-final-normalization-uses-the-addressed-activation-and-the-trained-gain
 (let ((prep (ts-nw-prep parts)) (denominator (ts-mp-denominator parts prior)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8)
        (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior)
        (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (unsigned-byte-p 16 (ts-x-word row prior)) (posp denominator) (unsigned-byte-p 47 denominator))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-x-normalized-word row prior denominator)
            (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use (ts-x-the-normalization-multiplier-issues-the-entry-states-addressed-cell
                        ts-gain-the-reached-normalization-row-uses-the-trained-gain-directly-from-fixed-rom)
           :in-theory (union-theories '(ts-gain-reference-activation ts-gain-scaled-activation ts-x-normalized-word)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
