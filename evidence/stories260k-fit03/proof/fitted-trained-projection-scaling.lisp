; Check the 64 scaled results of each trained output projection against the physical memories.
(in-package "SV")
(include-book "fitted-projection-division" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "trained-projection" :dir :fit14-health :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Recover the accumulator read at every projection consumer.
(defconst *ts-pr-readers* '(54 55 57 85 86 88))
(defun ts-pr-clock-p (pc age row env)
 (and (member-equal pc *ts-pr-readers*) (ts-factor-clock-p pc age env) (unsigned-byte-p 6 row) (equal (svex-eval (ts-gain-row) env) row)))
(defun ts-pr-read-guard (age) (m5d-vg-all (list (ts-gm-clock *ts-pr-readers* age) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-pr-port (bank age address actual)
 (ts-qd-selected (ts-pr-read-guard age)
    (if address (if actual (ts-add-read-base bank) (ts-add-base32))
        (if actual (ts-add-read-enable bank) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-pr-port nil 0 t t) (ts-pr-port nil 0 t nil) ts-pr-bank-low-address)
(ts-factor-compare (ts-pr-port nil 0 nil t) (ts-pr-port nil 0 nil nil) ts-pr-bank-low-read)
(ts-factor-compare (ts-pr-port nil 1 nil t) (ts-pr-port nil 1 nil nil) ts-pr-bank-low-hold)
(ts-factor-compare (ts-pr-port t 0 t t) (ts-pr-port t 0 t nil) ts-pr-bank-high-address)
(ts-factor-compare (ts-pr-port t 0 nil t) (ts-pr-port t 0 nil nil) ts-pr-bank-high-read)
(ts-factor-compare (ts-pr-port t 1 nil t) (ts-pr-port t 1 nil nil) ts-pr-bank-high-hold)

(local (defthmd ts-pr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-pr-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-pr-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-pr-known-equality ts-pr-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-pr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-pr-six-bit-limit
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-pr-width
 (implies (unsigned-byte-p 6 row) (unsigned-byte-p 9 row)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-pr-base32
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-add-base32) env) (* 32 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-add-base32 ts-row-eval-constant-width-concat ts-pr-six-bit-limit
    ts-pr-width ts-sampler-row-base-numerical-value ts-row-eval-of-integer (:e integerp) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-read-guard-is-one
 (implies (and (member-equal age '(0 1)) (ts-pr-clock-p pc age row env)) (equal (svex-eval (ts-pr-read-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-pr-clock-p ts-pr-read-guard ts-gm-clock ts-factor-clock-p ts-pr-sites-equality
    ts-pr-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-pr-eval-bitand
    ts-row-eval-of-integer member-equal endp (:e integer-listp) (:e integerp) (:e natp) (:e 4vec-bitand)
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-both-ports-at-read-or-hold
 (implies (and (booleanp bank) (member-equal age '(0 1)) (implies address (equal age 0)) (booleanp address))
   (equal (svex-eval (ts-pr-port bank age address t) env) (svex-eval (ts-pr-port bank age address nil) env)))
 :hints (("Goal" :use (ts-pr-bank-low-address ts-pr-bank-low-read ts-pr-bank-low-hold ts-pr-bank-high-address ts-pr-bank-high-read ts-pr-bank-high-hold)
  :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pr-all-six-consumers-read-the-current-projection-row-and-hold-it
 (implies (and (ts-pr-clock-p pc age row env) (member-equal age '(0 1)) (booleanp bank))
   (and (equal (svex-eval (ts-add-read-enable bank) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (ts-add-read-base bank) env) (* 32 row)))))
 :hints (("Goal" :use (ts-pr-read-guard-is-one (:instance ts-pr-both-ports-at-read-or-hold (address nil))
       (:instance ts-pr-both-ports-at-read-or-hold (address t))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pr-read-guard age)) (rhs (ts-add-read-enable bank)))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pr-read-guard age)) (rhs (ts-add-read-base bank)))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pr-read-guard age)) (rhs (ts-add-base32)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pr-read-guard age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pr-read-guard age)) (rhs 0)))
   :cases (bank (equal age 0))
   :in-theory (union-theories '(ts-pr-clock-p ts-pr-port ts-qd-selected ts-pr-base32
      ts-row-eval-of-integer (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-pr-a-qualified-read-loads-the-addressed-projection-plane
 (implies (and (booleanp high) (ts-pr-clock-p pc 0 row env))
  (equal (svex-eval (ts-add-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-add-bank high) env))))
 :hints (("Goal" :use (ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-pr-all-six-consumers-read-the-current-projection-row-and-hold-it (age 0) (bank high))
       (:instance ts-row-word-ignores-upper-end-of-physical-plane (word (svex-eval (ts-add-bank high) env)))
       ts-pr-width ts-row-base-is-an-eligible-read-address
       (:instance ts-row-read-lanes-form-selected-slice (n 32) (bit 0) (base (ts-add-read-base high)) (en (ts-add-read-enable high))
                  (raw (ts-add-framed high)) (q (ts-add-q high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-pr-clock-p booleanp ts-add-plane-next ts-add-lanes ts-add-framed ts-row-eval-constant-width-concat
       ts-row-eval-of-integer svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp fix
       acl2::unicity-of-0 acl2::commutativity-of-+ (:e integerp) (:e natp) (:e binary-+) (:e bitp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-pr-low-plane-hold
 (equal (4vec-concat 32 (4vec-part-select 0 32 word) 0) (4vec-concat 32 word 0))))
(defthmd ts-pr-a-qualified-hold-keeps-the-projection-output
 (implies (and (booleanp high) (ts-pr-clock-p pc 1 row env))
   (equal (svex-eval (ts-add-q high t) env) (4vec-concat 32 (svex-eval (ts-add-q high nil) env) 0)))
 :hints (("Goal" :use (ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-pr-all-six-consumers-read-the-current-projection-row-and-hold-it (age 1) (bank high))
       (:instance ts-head-activation-disabled-lanes-hold-without-address (n 32) (bit 0) (base (ts-add-read-base high))
           (en (ts-add-read-enable high)) (raw (ts-add-framed high)) (q (ts-add-q high nil))))
    :cases (high)
    :in-theory (union-theories '(booleanp ts-add-plane-next ts-add-lanes ts-row-eval-constant-width-concat ts-row-eval-of-integer
         (:e integerp) (:e natp) (:e member-equal) (:e equal) ts-pr-low-plane-hold)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-pr-projection-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-add-bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp ts-add-bank ts-add-reg ts-add-out-path
    ts-qn-env ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
    svex-env-lookup-of-append svar-fix-when-svar-p (:e ts-machine-tables) (:e s14-public-register-key)
    (:e svex-env-boundp) (:e svar-fix) (:e svar-p) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-projection-read-register-follows-the-clock
 (implies (and (booleanp high) (ts-qn-bits-p p))
   (equal (svex-eval (ts-add-q high nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-add-q high t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (high) :use ((:instance ts-row-state-form-denotes-actual-observed-clock
     (name (ts-add-out-path high "bp_reg_sync")) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(booleanp ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-add-q ts-add-reg ts-add-out-path
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
       svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp)
       mv-nth car-cons cdr-cons (:e natp) (:e integerp) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix)
       (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-two-clocks-deliver-the-original-plane
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
       (ts-pr-clock-p pc 0 row read) (ts-pr-clock-p pc 1 row hold))
    (equal (svex-eval (ts-add-q high nil) issue) (4vec-concat 32 (ts-addr-plane-word high row prior) 0))))
 :hints (("Goal" :use (
       ts-pr-projection-read-register-follows-the-clock
       (:instance ts-pr-projection-read-register-follows-the-clock (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-pr-a-qualified-read-loads-the-addressed-projection-plane (env (ts-qn-env p prior)))
       (:instance ts-pr-a-qualified-hold-keeps-the-projection-output (env (ts-factor-rising-env p q prior))))
    :in-theory (union-theories '(ts-pr-clock-p ts-addr-plane-word ts-pr-projection-ram-binding ts-factor-rising-env)
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pr-pack-ignores-upper-framing
 (equal (ts-addr-pack (4vec-concat 32 low 0) (4vec-concat 32 high 0)) (ts-addr-pack low high))))
(local (defthmd ts-pr-pack-is-the-joined-operand
 (equal (svex-eval (ts-add-out next) env) (ts-addr-pack (svex-eval (ts-add-q nil next) env) (svex-eval (ts-add-q t next) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-add-out ts-add-q ts-add-reg ts-launch-word ts-addr-pack s14-public-limit-term
          ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pr-every-projection-reader-receives-the-original-addressed-forty-bit-word
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-pr-clock-p pc 0 row read) (ts-pr-clock-p pc 1 row hold))
    (equal (svex-eval (ts-add-out nil) issue) (ts-addr-projection-word row prior))))
 :hints (("Goal" :use ((:instance ts-pr-two-clocks-deliver-the-original-plane (high nil))
               (:instance ts-pr-two-clocks-deliver-the-original-plane (high t)))
   :in-theory (union-theories '(ts-addr-projection-word ts-pr-pack-is-the-joined-operand ts-pr-pack-ignores-upper-framing (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



; Connect the read to its divide, clipping write and the frame for untouched cells.
(defun ts-pr-fetch-state (read hold prior) (ts-row-state-after (ts-row-state-after prior read) hold))
(defun ts-pr-prefetch-p (pc row read hold prior)
 (and (ts-qn-bits-p read) (ts-qn-bits-p hold) (ts-pr-clock-p pc 0 row (ts-qn-env read prior))
      (ts-pr-clock-p pc 1 row (ts-factor-rising-env read hold prior))))
(defun ts-pr-division-pins (read hold issue digits terminal held store)
 (list* read hold (ts-qn-window-pins issue digits terminal held store)))
(defun ts-pr-division-rows-hold-p (pc pins prior)
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (equal (svex-eval (ts-launch-observe :pc) (ts-qn-env (car pins) prior)) pc)
       (ts-pr-division-rows-hold-p pc (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-pr-the-division-cannot-change-an-output-cell
 (implies (and (member-equal pc '(55 86)) (ts-pr-division-rows-hold-p pc pins prior) (unsigned-byte-p 6 probe))
   (equal (ts-addr-projection-word probe (ts-row-replay pins prior)) (ts-addr-projection-word probe prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-pr-division-rows-hold-p endp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-pv-only-the-six-projection-writers-can-change-an-output-cell (p (car pins))))
     :in-theory (union-theories '(ts-row-replay ts-pr-division-rows-hold-p endp member-equal car-cons cdr-cons
         (:e car) (:e cdr) (:e endp) (:e consp) (:e member-equal) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-prefetch-establishes-the-operation-input
 (implies (ts-pr-prefetch-p pc row read hold prior)
   (equal (svex-eval (ts-add-out nil) (ts-qn-env issue (ts-pr-fetch-state read hold prior))) (ts-addr-projection-word row prior)))
 :hints (("Goal" :use ((:instance ts-pr-every-projection-reader-receives-the-original-addressed-forty-bit-word (p read) (q hold) (r issue)))
   :in-theory (union-theories '(ts-pr-prefetch-p ts-pr-fetch-state ts-factor-rising-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-all-division-clocks-are-contiguous
 (equal (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)
        (ts-row-replay (ts-qn-window-pins issue digits terminal held store) (ts-pr-fetch-state read hold prior)))
 :hints (("Goal" :expand ((:free (p ps st) (ts-row-replay (cons p ps) st)))
      :in-theory (union-theories '(ts-pr-division-pins ts-pr-fetch-state endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))))))
(defun ts-pr-scale-row-p (pc row read hold issue digits terminal held store clips prior)
 (let* ((pins (ts-pr-division-pins read hold issue digits terminal held store)) (start (ts-pr-fetch-state read hold prior))
        (before (ts-row-replay pins prior)))
  (and (member-equal pc '(55 86)) (ts-pr-prefetch-p pc row read hold prior)
       (equal (len held) 60) (ts-pd-window-p pc issue digits terminal held store start)
       (ts-pr-division-rows-hold-p pc pins prior) (equal (len clips) 8) (ts-ps-window-p 8 (1+ pc) row clips before))))
(defun ts-pr-finish-row (read hold issue digits terminal held store clips prior)
 (ts-mp-state-at 8 clips (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))
(defun ts-pr-reference-result (raw) (ts-pd-model-clip (ts-pd-model-scale raw)))
(defthmd ts-pr-the-136-clock-projection-row-scales-its-own-input-and-preserves-all-other-rows
 (let* ((raw (ts-addr-projection-word row prior)) (after (ts-pr-finish-row read hold issue digits terminal held store clips prior))
        (result (ts-pr-reference-result raw)))
  (implies (and (ts-pr-scale-row-p pc row read hold issue digits terminal held store clips prior)
       (unsigned-byte-p 40 raw) (unsigned-byte-p 6 probe))
    (and (equal (ts-addr-projection-word probe after) (if (equal row probe) (loghead 40 result) (ts-addr-projection-word probe prior)))
         (implies (equal row probe) (equal (logext 40 (ts-addr-projection-word probe after)) result)))))
 :hints (("Goal" :use (ts-pr-prefetch-establishes-the-operation-input
       (:instance ts-pr-the-division-cannot-change-an-output-cell (pins (ts-pr-division-pins read hold issue digits terminal held store)))
       (:instance ts-pd-complete-division-and-saturation-write-the-trained-projection-result (prior (ts-pr-fetch-state read hold prior))))
   :in-theory (union-theories '(ts-pr-finish-row ts-pr-scale-row-p ts-pr-reference-result ts-pr-all-division-clocks-are-contiguous)
                               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Compare all 64 rows with the executable output-weight and feed-forward projections.
(defun ts-pr-weights (pc) (if (equal pc 55) :wo :w2))
(defun ts-pr-input-bank (pc) (if (equal pc 55) :att :gate))
(defun ts-pr-columns (pc) (if (equal pc 55) 64 172))
(defun ts-pr-dot (pc ell row ram tape)
 (acl2::s14-dot-scan (acl2::s14-project-terms (ts-pr-columns pc) 0 (ts-pr-weights pc) (ts-pr-input-bank pc)
    ell row ram (acl2::stories260k-fixed-rom) tape) 0))
(defun ts-pr-program-output (pc ell pos ram tape)
 (acl2::tp-run-plan (acl2::tp-project (ts-pr-weights pc) (ts-pr-input-bank pc) :out 64 (ts-pr-columns pc) 512 ell pos)
      ram (acl2::stories260k-fixed-rom) tape))
(defun ts-pr-program-input-p (pc ell ram tape)
 (and (natp ell) (member-equal pc '(55 86))
   (acl2::s14-a16-source-span-p (ts-pr-columns pc) 0 (ts-pr-input-bank pc) ram (acl2::stories260k-fixed-rom) tape)))
(local (defthmd ts-pr-coordinate-range
 (implies (unsigned-byte-p 6 probe) (and (natp probe) (< probe 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(defthmd ts-pr-the-two-executable-projections-scale-their-trained-dots
 (let* ((out (ts-pr-program-output pc ell pos ram tape)) (dot (ts-pr-dot pc ell probe ram tape))
        (expected (acl2::tp-read (list :out probe) out (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 probe))
    (and (equal expected (acl2::s14-saturated-ratio dot 512)) (signed-byte-p 16 expected) (signed-byte-p 40 dot))))
 :hints (("Goal" :use (ts-pr-coordinate-range
      (:instance acl2::s14-trained-project-every-row-equals-its-saturated-fixed-dot
         (acl2::w (ts-pr-weights pc)) (acl2::q probe) (acl2::ell ell) (acl2::pos pos) (acl2::rows 64)
         (acl2::cols (ts-pr-columns pc)) (acl2::div 512) (acl2::src (ts-pr-input-bank pc)) (acl2::dst :out)
         (acl2::ram ram) (acl2::tape tape)))
    :in-theory (union-theories '(ts-pr-program-input-p ts-pr-program-output ts-pr-dot ts-pr-columns ts-pr-weights ts-pr-input-bank
              (:e member-equal) (:e member-eq) (:e posp) (:e integerp) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-pr-agreement-at (done pc ell pos ram tape probe prior)
 (let ((actual (ts-addr-projection-word probe prior))
       (expected (if (< probe done) (acl2::tp-read (list :out probe) (ts-pr-program-output pc ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
                                   (ts-pr-dot pc ell probe ram tape))))
   (and (unsigned-byte-p 40 actual) (equal (logext 40 actual) expected))))
(defun-sk ts-pr-agrees-p (done pc ell pos ram tape prior)
 (forall probe (implies (unsigned-byte-p 6 probe) (ts-pr-agreement-at done pc ell pos ram tape probe prior))))
(defmacro ts-pr-record-call (fn prefix record prior)
 `(,fn ,@prefix (nth 0 ,record) (nth 1 ,record) (nth 2 ,record) (nth 3 ,record)
       (nth 4 ,record) (nth 5 ,record) (nth 6 ,record) (nth 7 ,record) ,prior))
(defun ts-pr-run-record (rec prior) (ts-pr-record-call ts-pr-finish-row () rec prior))
(defun ts-pr-record-p (pc row rec prior) (ts-pr-record-call ts-pr-scale-row-p (pc row) rec prior))
(local (defthmd ts-pr-reached-record-matches-the-reference-for-one-probe
 (let ((next (ts-pr-run-record rec prior)) (raw (ts-addr-projection-word row prior)))
  (implies (and (ts-pr-record-p pc row rec prior) (unsigned-byte-p 40 raw) (unsigned-byte-p 6 probe))
    (and (equal (ts-addr-projection-word probe next) (if (equal probe row) (loghead 40 (ts-pr-reference-result raw))
                                                                           (ts-addr-projection-word probe prior)))
         (implies (equal probe row) (equal (logext 40 (ts-addr-projection-word probe next)) (ts-pr-reference-result raw))))))
 :hints (("Goal" :use ((:instance ts-pr-the-136-clock-projection-row-scales-its-own-input-and-preserves-all-other-rows
     (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec)) (digits (nth 3 rec)) (terminal (nth 4 rec))
     (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
   :in-theory (union-theories '(ts-pr-record-p ts-pr-run-record) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pr-row-boundary
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe))
   (and (not (< row row)) (equal (< probe (1+ row)) (or (< probe row) (equal probe row)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-pr-physical-and-model-scaling-agree
 (equal (ts-pr-reference-result raw) (acl2::s14-saturated-ratio (logext 40 raw) 512))
 :hints (("Goal" :in-theory (union-theories '(ts-pr-reference-result ts-pd-model-clip ts-pd-model-scale acl2::s14-saturated-ratio)
                                           (theory 'minimal-theory))))))
(local (defthmd ts-pr-one-row-advances-every-coordinate-agreement
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
       (ts-pr-record-p pc row rec prior) (ts-pr-agrees-p row pc ell pos ram tape prior))
  (ts-pr-agreement-at (1+ row) pc ell pos ram tape probe (ts-pr-run-record rec prior)))
 :hints (("Goal" :use (ts-pr-reached-record-matches-the-reference-for-one-probe
       ts-pr-row-boundary (:instance ts-pr-agrees-p-necc (done row)) (:instance ts-pr-agrees-p-necc (done row) (probe row))
       (:instance ts-pr-the-two-executable-projections-scale-their-trained-dots (probe row)))
    :cases ((equal probe row))
    :in-theory (union-theories '(ts-pr-agreement-at ts-pr-physical-and-model-scaling-agree bitops::unsigned-byte-p-of-loghead
                (:e nfix) (:e <) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pr-a-reached-projection-row-advances-the-complete-trained-vector
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row)
       (ts-pr-record-p pc row rec prior) (ts-pr-agrees-p row pc ell pos ram tape prior))
  (ts-pr-agrees-p (1+ row) pc ell pos ram tape (ts-pr-run-record rec prior)))
 :hints (("Goal" :use ((:instance ts-pr-one-row-advances-every-coordinate-agreement
     (probe (ts-pr-agrees-p-witness (1+ row) pc ell pos ram tape (ts-pr-run-record rec prior)))))
     :expand ((ts-pr-agrees-p (1+ row) pc ell pos ram tape (ts-pr-run-record rec prior))) :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t)))
(defun ts-pr-complete-p (n row pc records prior)
 (if (zp n) (endp records)
    (and (consp records) (unsigned-byte-p 6 row) (ts-pr-record-p pc row (car records) prior)
         (ts-pr-complete-p (1- n) (1+ row) pc (cdr records) (ts-pr-run-record (car records) prior)))))
(defun ts-pr-after (n records prior)
 (if (zp n) prior (ts-pr-after (1- n) (cdr records) (ts-pr-run-record (car records) prior))))
(local (defthmd ts-pr-incremented-row-plus-shorter-tail
 (implies (and (integerp row) (integerp n)) (equal (+ (1+ row) (1- n)) (+ row n)))
 :hints (("Goal" :in-theory (enable natp)))))
(defthmd ts-pr-all-visited-rows-are-model-outputs-and-the-unvisited-rows-still-hold-their-original-dots
 (implies (and (natp n) (natp row) (ts-pr-program-input-p pc ell ram tape) (ts-pr-complete-p n row pc records prior)
             (ts-pr-agrees-p row pc ell pos ram tape prior))
      (ts-pr-agrees-p (+ row n) pc ell pos ram tape (ts-pr-after n records prior)))
 :hints (("Goal" :induct (ts-pr-complete-p n row pc records prior)
   :in-theory (union-theories '((:induction ts-pr-complete-p) ts-pr-complete-p ts-pr-after zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-pr-a-reached-projection-row-advances-the-complete-trained-vector (rec (car records))))
    :in-theory (union-theories '(ts-pr-complete-p ts-pr-after posp natp zp ts-pr-incremented-row-plus-shorter-tail (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-pr-after zp natp fix acl2::commutativity-of-+ acl2::unicity-of-0 (:e zp)) (theory 'minimal-theory)))))
(defthmd ts-pr-both-complete-scaling-sweeps-establish-the-trained-vector-for-the-residual
 (let ((out (ts-pr-program-output pc ell pos ram tape)) (after (ts-pr-after 64 records prior)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-pr-complete-p 64 0 pc records prior)
          (ts-pr-agrees-p 0 pc ell pos ram tape prior))
    (ts-pv-output-agrees-p after out tape)))
 :hints (("Goal" :use ((:instance ts-pr-all-visited-rows-are-model-outputs-and-the-unvisited-rows-still-hold-their-original-dots (n 64) (row 0))
    (:instance ts-pr-agrees-p-necc (done 64) (prior (ts-pr-after 64 records prior))
      (probe (ts-pv-output-agrees-p-witness (ts-pr-after 64 records prior) (ts-pr-program-output pc ell pos ram tape) tape)))
    (:instance ts-pr-coordinate-range
      (probe (ts-pv-output-agrees-p-witness (ts-pr-after 64 records prior) (ts-pr-program-output pc ell pos ram tape) tape))))
   :expand ((ts-pv-output-agrees-p (ts-pr-after 64 records prior) (ts-pr-program-output pc ell pos ram tape) tape))
   :in-theory (union-theories '(ts-pr-agreement-at (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
