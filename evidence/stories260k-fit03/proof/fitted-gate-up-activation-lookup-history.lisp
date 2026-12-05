; Establish the activation lookup state from the initial gate clear across both trained projections and connect it to the selected token.
(in-package "SV")
(include-book "fitted-gate-up-flat-history-to-sampled-token" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-dual-lut-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-ff-frame-pcs*) (m5d-vg-test '=== (ts-control-cancel-form) 0)
     (m5d-vg-test '=== (ts-exp-field "exp_valid" nil) 0)
     (m5d-vg-test '=== (ts-exp-field "exp_range" nil) 0)
     (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" nil))
     (ts-head-clock-sized 31 (ts-engine-lut-high-word 0)))))
(defun ts-dual-lut-result (kind)
 (case kind (:valid (ts-exp-field "exp_valid" t)) (:range (ts-exp-field "exp_range" t))
    (:endpoint (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" t)))
    (otherwise (ts-head-clock-sized 31 (ts-exp-next-payload 0)))))
(defun ts-dual-lut-port (kind actual)
 (ts-qd-selected (ts-dual-lut-guard) (if actual (ts-dual-lut-result kind) (if (member-equal kind '(:valid :range)) 0 -1))))
(ts-factor-compare (ts-dual-lut-port :valid t) (ts-dual-lut-port :valid nil) ts-dual-lut-valid)
(ts-factor-compare (ts-dual-lut-port :range t) (ts-dual-lut-port :range nil) ts-dual-lut-range)
(ts-factor-compare (ts-dual-lut-port :endpoint t) (ts-dual-lut-port :endpoint nil) ts-dual-lut-endpoint)
(ts-factor-compare (ts-dual-lut-port :payload t) (ts-dual-lut-port :payload nil) ts-dual-lut-payload)


(local (defthmd ts-dual-lut-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-dual-lut-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-dual-lut-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-dual-lut-known-equality ts-dual-lut-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-dual-lut-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(defun ts-dual-lut-idle (env)
 (and (equal (svex-eval (ts-exp-field "exp_valid" nil) env) 0)
      (equal (svex-eval (ts-exp-field "exp_range" nil) env) 0)
      (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" nil) env))
      (unsigned-byte-p 31 (svex-eval (ts-engine-lut-high-word 0) env))))
(local (defthmd ts-dual-lut-ready-guard
 (implies (and (ts-dual-lut-idle env) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-ff-frame-pcs*)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
    (equal (svex-eval (ts-dual-lut-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-dual-lut-idle ts-dual-lut-guard ts-dual-lut-sites-equality ts-dual-lut-known-equality
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-dual-lut-eval-bitand ts-row-eval-of-integer
     (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-lut-sized
 (implies (member-equal w '(1 31))
  (iff (equal (svex-eval (ts-head-clock-sized w form) env) -1) (unsigned-byte-p w (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-exp-num-symbolic-test-is-the-unsigned-type (term form)))
  :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-dual-lut-next-values
 (implies (equal (svex-eval (ts-dual-lut-guard) env) 1)
    (and (equal (svex-eval (ts-exp-field "exp_valid" t) env) 0) (equal (svex-eval (ts-exp-field "exp_range" t) env) 0)
         (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" t) env))
         (unsigned-byte-p 31 (svex-eval (ts-exp-next-payload 0) env))))
 :hints (("Goal" :use (ts-dual-lut-valid ts-dual-lut-range ts-dual-lut-endpoint ts-dual-lut-payload
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs 0))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs -1))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs (ts-exp-field "exp_valid" t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs (ts-exp-field "exp_range" t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" t))))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-dual-lut-guard)) (rhs (ts-head-clock-sized 31 (ts-exp-next-payload 0)))))
  :in-theory (union-theories '(ts-dual-lut-port ts-dual-lut-result ts-qd-selected ts-dual-lut-sized ts-row-eval-of-integer
      (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-dual-lut-each-live-projection-clock-preserves-the-idle-exponential-pipeline
 (implies (and (ts-qn-bits-p p) (ts-dual-lut-idle (ts-qn-env p prior))
      (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ff-frame-pcs*)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
     (ts-dual-lut-idle (ts-factor-rising-env p q prior)))
 :hints (("Goal" :use ((:instance ts-dual-lut-ready-guard (env (ts-qn-env p prior))) (:instance ts-dual-lut-next-values (env (ts-qn-env p prior)))
   (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_valid") (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
   (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_range") (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
   (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "endpoint_select_q") (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
   (:instance ts-exp-actual-edge-observes-the-packed-payload (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-dual-lut-idle ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-row-state-after
      car-cons cdr-cons (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-dual-lut-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-lut-register-word
 (implies (and (natp width) (ts-head-weight-path-compatible-p path))
   (equal (svex-eval (ts-launch-word width path nil) (ts-qn-env p prior))
          (4vec-concat width (svex-env-lookup (s14-public-register-key path) prior) 0)))
 :hints (("Goal" :use (ts-dual-lut-old-register-lookup)
   :in-theory (union-theories '(ts-launch-word ts-add-reg s14-public-limit-term ts-row-eval-constant-width-concat
         ts-row-eval-of-integer natp (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-dual-lut-ready-p (prior) (ts-dual-lut-idle (ts-qn-env nil prior)))
(defthmd ts-dual-lut-its-idle-condition-reads-only-registered-state
 (equal (ts-dual-lut-idle (ts-qn-env p prior)) (ts-dual-lut-ready-p prior))
 :hints (("Goal" :expand ((ts-engine-lut-high-word 0) (ts-engine-lut-high-word 1) (ts-engine-lut-high-word 2) (ts-engine-lut-high-word 3) (ts-engine-lut-high-word 4) (ts-engine-lut-high-word 5) (ts-engine-lut-high-word 6) (ts-engine-lut-high-word 7))
  :in-theory (union-theories '(ts-dual-lut-idle ts-dual-lut-ready-p ts-engine-lut-bank ts-exp-field ts-dual-lut-register-word
     ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e ts-head-weight-path-compatible-p) (:e str::natstr)
      (:e string-append) (:e string-append-lst) (:e eql) (:e nfix) car-cons cdr-cons (:e natp) (:e integerp)
      (:e <) (:e consp) (:e cons) (:e car) (:e cdr) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-dual-lut-a-projection-clock-retains-the-registered-exponential-conditions
 (implies (and (ts-qn-bits-p p) (ts-dual-lut-ready-p prior)
      (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ff-frame-pcs*)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
     (ts-dual-lut-ready-p (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-dual-lut-each-live-projection-clock-preserves-the-idle-exponential-pipeline (q nil)))
  :in-theory (union-theories '(ts-factor-rising-env ts-dual-lut-its-idle-condition-reads-only-registered-state) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-dual-factor-clock
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-qn-bits-p p) (ts-factor-clock-p pc age (ts-qn-env p prior))
      (ts-dual-lut-ready-p prior)) (ts-dual-lut-ready-p (ts-row-state-after prior p)))
 :hints (("Goal" :use (ts-dual-lut-a-projection-clock-retains-the-registered-exponential-conditions)
   :in-theory (union-theories '(ts-factor-clock-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-dual-count (n) (if (zp n) 0 (1+ (ts-dual-count (1- n))))))

(local (defthmd ts-dual-clock-bound
 (implies (and (posp n) (<= n 8)) (and (natp (1- n)) (unsigned-byte-p 7 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-dual-short-instruction
 (implies (and (natp n) (<= n 8) (member-equal pc *ts-ff-frame-pcs*)
       (or (ts-fc-window-p n pc row pins prior) (ts-fw-slot-p n pc row pins prior)) (ts-dual-lut-ready-p prior))
      (ts-dual-lut-ready-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-dual-count n)
   :in-theory (union-theories '((:induction ts-dual-count) ts-fc-window-p ts-fw-slot-p ts-mp-state-at natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-dual-clock-bound (:instance ts-dual-factor-clock
      (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-fw-slot-p n pc row pins prior) (ts-fc-window-p n pc row pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-gw-clock-p ts-mp-env-at posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-dual-clears
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fc-clear-rows-p n pc row clears prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-sscan-finish n clears prior)))
 :hints (("Goal" :induct (ts-fc-clear-rows-p n pc row clears prior)
    :in-theory (union-theories '((:induction ts-fc-clear-rows-p) ts-fc-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-dual-short-instruction (pins (car clears)) (n 8)))
    :in-theory (union-theories '(ts-fc-clear-rows-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-columns
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fq-run-p n pc ell row col chunks prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-sscan-finish n chunks prior)))
 :hints (("Goal" :induct (ts-fq-run-p n pc ell row col chunks prior)
    :in-theory (union-theories '((:induction ts-fq-run-p) ts-fq-run-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-dual-short-instruction (pins (car chunks)) (n 8)))
    :in-theory (union-theories '(ts-fq-run-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-rows
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fm-rows-p n row pc ell rows prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-fm-after n rows prior)))
 :hints (("Goal" :induct (ts-fm-rows-p n row pc ell rows prior)
    :in-theory (union-theories '((:induction ts-fm-rows-p) ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-dual-columns (chunks (car rows)) (n 64) (col 0)))
    :in-theory (union-theories '(ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-divider
 (implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior) (ts-clearing-clock-pins-p pins prior)
               (ts-dual-lut-ready-p prior))
     (ts-dual-lut-ready-p (ts-row-replay pins prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-pr-division-rows-hold-p ts-clearing-clock-pins-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-dual-lut-a-projection-clock-retains-the-registered-exponential-conditions (p (car pins))))
    :in-theory (union-theories '(ts-row-replay ts-pr-division-rows-hold-p ts-clearing-clock-pins-p ts-qn-env endp
       member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-dual-append-live
 (equal (ts-clearing-clock-pins-p (append xs ys) prior)
    (and (ts-clearing-clock-pins-p xs prior) (ts-clearing-clock-pins-p ys (ts-row-replay xs prior))))
 :hints (("Goal" :induct (ts-row-replay xs prior) :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-clearing-clock-pins-p binary-append endp car-cons cdr-cons (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-dual-running-live
 (implies (ts-qn-running-pins-p pins prior) (ts-clearing-clock-pins-p pins prior))
 :hints (("Goal" :induct (ts-row-replay pins prior) :in-theory (union-theories '((:induction ts-row-replay) ts-qn-running-pins-p ts-clearing-clock-pins-p ts-qn-running-p ts-row-replay endp (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-dual-held-live
 (implies (ts-qn-held-pins-p pins prior) (ts-clearing-clock-pins-p pins prior))
 :hints (("Goal" :induct (ts-row-replay pins prior) :in-theory (union-theories '((:induction ts-row-replay) ts-qn-held-pins-p ts-clearing-clock-pins-p ts-qn-hold-p ts-qn-env ts-qn-bits-p ts-row-replay endp (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-dual-live-cons
 (equal (ts-clearing-clock-pins-p (cons p ps) prior)
   (and (ts-qn-bits-p p) (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0)
        (ts-clearing-clock-pins-p ps (ts-row-state-after prior p))))
 :hints (("Goal" :expand ((ts-clearing-clock-pins-p (cons p ps) prior))
    :in-theory (union-theories '(ts-qn-bits-p ts-qn-env car-cons cdr-cons (:e consp) endp) (theory 'minimal-theory))))))
(local (defthmd ts-dual-the-scaling-record-is-live
 (implies (and (ts-fr-read-p pc bank row read hold prior)
       (ts-fd-window-p pc issue digits terminal held store (ts-pr-fetch-state read hold prior)))
    (ts-clearing-clock-pins-p (ts-pr-division-pins read hold issue digits terminal held store) prior))
 :hints (("Goal" :expand ((:free (st) (ts-clearing-clock-pins-p nil st)))
   :in-theory (union-theories '(ts-fd-window-p ts-fd-request-p ts-fd-retire-p ts-fr-read-p ts-fr-clock-p ts-factor-clock-p
     ts-qn-running-p ts-factor-rising-env ts-pr-division-pins ts-qn-window-pins ts-pr-fetch-state
     ts-dual-live-cons ts-dual-append-live ts-dual-running-live ts-dual-held-live (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-finish-row
 (implies (and (ts-ff-scale-scale-row-p pc row read hold issue digits terminal held store clips prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-pr-finish-row read hold issue digits terminal held store clips prior)))
 :hints (("Goal" :use ((:instance ts-dual-the-scaling-record-is-live (bank (ts-fr-weight-bank (1- pc))))
      (:instance ts-dual-divider (pins (ts-pr-division-pins read hold issue digits terminal held store)))
      (:instance ts-dual-short-instruction (n 8) (pc (1+ pc)) (pins clips)
          (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior))))
   :cases ((equal pc 69)) :in-theory (union-theories '(ts-ff-scale-scale-row-p ts-pr-finish-row member-equal
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-scale-record-after
 (implies (and (ts-ff-scale-record-p pc row rec prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-pr-run-record rec prior)))
 :hints (("Goal" :use ((:instance ts-dual-finish-row (read (nth 0 rec)) (hold (nth 1 rec)) (issue (nth 2 rec))
      (digits (nth 3 rec)) (terminal (nth 4 rec)) (held (nth 5 rec)) (store (nth 6 rec)) (clips (nth 7 rec))))
    :in-theory (union-theories '(ts-ff-scale-record-p ts-pr-run-record) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-scaled-rows
 (implies (and (ts-ff-scaling-p n row pc records prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-pr-after n records prior)))
 :hints (("Goal" :induct (ts-ff-scaling-p n row pc records prior) :in-theory (union-theories '((:induction ts-ff-scaling-p)
      ts-ff-scaling-p ts-pr-after ts-dual-scale-record-after zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-dual-scale-record-after (pc (1+ pc)) (rec (car records))))
      :in-theory (union-theories '(ts-ff-scaling-p ts-pr-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-dual-one-projection
 (implies (and (ts-ff-project-p pc ell clears rows scales prior) (ts-dual-lut-ready-p prior))
   (ts-dual-lut-ready-p (ts-ff-project-after clears rows scales prior)))
 :hints (("Goal" :cases ((equal pc 68))
   :use ((:instance ts-dual-clears (pc (ts-fm-clear-pc pc)) (n 172) (row 0))
         (:instance ts-dual-rows (n 172) (row 0) (prior (ts-sscan-finish 172 clears prior)))
         (:instance ts-dual-scaled-rows (n 172) (row 0) (records scales) (prior (ts-ff-products clears rows prior))))
   :in-theory (union-theories '(ts-ff-project-p ts-ff-project-after ts-ff-products ts-fm-clear-pc member-equal car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-dual-one-pass
 (implies (and (ts-ff-pass-p pc ell rec prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-ff-pass-after rec prior)))
 :hints (("Goal" :use ((:instance ts-dual-one-projection (clears (nth 0 rec)) (rows (nth 1 rec)) (scales (nth 2 rec))))
  :in-theory (union-theories '(ts-ff-pass-p ts-ff-pass-after) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-dual-both-projections-preserve-the-registered-lookup-pipeline-through-all-clears-multiplies-and-rounded-writes
 (implies (and (ts-ff-both-passes-p ell w1 w3 prior) (ts-dual-lut-ready-p prior))
    (ts-dual-lut-ready-p (ts-ff-after-both w1 w3 prior)))
 :hints (("Goal" :use ((:instance ts-dual-one-pass (pc 68) (rec w1))
   (:instance ts-dual-one-pass (pc 72) (rec w3) (prior (ts-ff-pass-after w1 prior))))
   :in-theory (union-theories '(ts-ff-both-passes-p ts-ff-after-both) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-dual-bit
 (implies (unsigned-byte-p 1 n) (bitp n))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p bitp)))))
(local (defthmd ts-dual-at-activation
 (implies (and (ts-matrix-aligned-p 75 0 0 0 ell pos limit env) (ts-dual-lut-idle env))
   (ts-exp-matches-p env))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-matches-p ts-exp-state-ready-p ts-dual-lut-idle ts-dual-bit
    ts-exp-cursor-at-p ts-matrix-aligned-p ts-matrix-coordinate nth car-cons cdr-cons (:e bitp) (:e car) (:e cdr)
    (:e endp) (:e consp) (:e zp) (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear
 (implies (and (ts-matrix-site-p 68 0 0 ell pos limit) (ts-matrix-aligned-p 67 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 225664 pins prior))
   (ts-exp-matches-p (ts-mp-env-at 225664 pins prior)))
 :hints (("Goal" :use (ts-scale-one-clear-entry-and-225664-clocks-execute-both-gate-and-up-projections-before-activation
      (:instance ts-dual-both-projections-preserve-the-registered-lookup-pipeline-through-all-clears-multiplies-and-rounded-writes
        (w1 (ts-scale-pass pins)) (w3 (ts-scale-pass (nthcdr 112832 pins))))
      (:instance ts-dual-at-activation (env (ts-mp-env-at 225664 pins prior))))
  :in-theory (union-theories '(ts-mp-env-at ts-dual-lut-its-idle-condition-reads-only-registered-state) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
 (let* ((rom (acl2::stories260k-fixed-rom)) (input (ts-fj-layer-state 32 4 pos ram tape))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-head-logit-frame-realizes-reference-normalization-p prior input tape) (ts-ref-x-ram-agrees-p prior input tape)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 258688) (i 225664))
     (:instance ts-dual-the-225664-clock-projections-establish-the-activation-lookup-invariant-from-the-first-clear (ell 4) (limit pos))
     ts-pair-258688-gate-up-and-activation-clocks-through-sampling-commit-the-trained-token)
   :in-theory (union-theories '(ts-matrix-site-p (:e ts-matrix-columns) (:e ts-matrix-row-count)
     (:e unsigned-byte-p) (:e member-equal) (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
