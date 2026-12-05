; Connect the trained normalization operands to all restoring-divider digits, the rounded quotient and its physical writeback.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-divider-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-middle-divide-sites* '(8 65 96))
(defun ts-middiv-gate (store)
 (let ((base (ts-gm-clock *ts-middle-divide-sites* (if store 127 2))))
  (if store (m5d-vg-all (list base (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
      (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil))))
    (m5d-vg-all (list base (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
      (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0) (ts-head-clock-sized 64 (ts-div-source :a))
      (ts-head-clock-sized 47 (ts-div-source :den)))))))
(defun ts-middiv-issued (field)
 (case field (:divisor (ts-div-source :den)) (:shift (ts-qd-mag (ts-div-source :a)))
    (:sign (ts-qd-signed-bit (ts-div-source :a))) (:zero (m5d-vg-test '=== (ts-div-source :den) 0)) (otherwise 0)))
(defun ts-middiv-port (field actual)
 (ts-qd-selected (ts-middiv-gate (equal field :store))
  (if (equal field :store) (if actual (ts-norm-a "a_q" t) (ts-qd-answer nil))
    (if actual (ts-qd-reg field t) (ts-middiv-issued field)))))
(ts-factor-compare (ts-middiv-port :divisor t) (ts-middiv-port :divisor nil) ts-middiv-checked-divisor)
(ts-factor-compare (ts-middiv-port :zero t) (ts-middiv-port :zero nil) ts-middiv-checked-zero)
(ts-factor-compare (ts-middiv-port :shift t) (ts-middiv-port :shift nil) ts-middiv-checked-shift)
(ts-factor-compare (ts-middiv-port :sign t) (ts-middiv-port :sign nil) ts-middiv-checked-sign)
(ts-factor-compare (ts-middiv-port :q t) (ts-middiv-port :q nil) ts-middiv-checked-q)
(ts-factor-compare (ts-middiv-port :remainder t) (ts-middiv-port :remainder nil) ts-middiv-checked-remainder)
(ts-factor-compare (ts-middiv-port :store t) (ts-middiv-port :store nil) ts-middiv-checked-store)

(defun ts-middiv-clock-p (pc store env)
 (and (member-equal pc *ts-middle-divide-sites*) (ts-factor-clock-p pc (if store 127 2) env)
    (if store (and (equal (svex-eval (ts-slow-field nil :valid nil) env) 1)
                   (equal (svex-eval (ts-div-flag t nil) env) 0))
      (and (equal (svex-eval (ts-slow-field nil :busy nil) env) 0)
           (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))))
(defun ts-middiv-operands-p (env)
 (let ((x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env)))
  (and (unsigned-byte-p 64 x) (unsigned-byte-p 47 d) (posp d))))
(local (defthmd ts-middiv-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-middiv-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))


(local (defthmd ts-middiv-active-gate
 (implies (and (ts-middiv-clock-p pc store env)
    (if store (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)) (ts-middiv-operands-p env)))
  (equal (svex-eval (ts-middiv-gate store) env) 1))
 :hints (("Goal" :cases (store) :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock
     (pcs *ts-middle-divide-sites*) (age (if store 127 2))))
   :in-theory (union-theories '(ts-middiv-gate ts-middiv-clock-p ts-middiv-operands-p ts-middiv-known-equality ts-middiv-eval-bitand
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer
     (:e integer-listp) (:e 4vec-bitand) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e integerp) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-middiv-the-three-normalization-requests-initialize-the-physical-divider
 (implies (and (ts-middiv-clock-p pc nil env) (ts-middiv-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-middiv-issued field) env)))
 :hints (("Goal" :use ((:instance ts-middiv-active-gate (store nil))
    ts-middiv-checked-divisor ts-middiv-checked-zero ts-middiv-checked-shift ts-middiv-checked-sign ts-middiv-checked-q ts-middiv-checked-remainder
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-middiv-gate nil)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-middiv-gate nil)) (rhs (ts-middiv-issued field))))
   :in-theory (union-theories '(ts-middiv-port ts-qd-selected member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-middiv-retirement-places-the-rounded-result-in-the-scalar-register
 (implies (and (ts-middiv-clock-p pc t env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-norm-a "a_q" t) env) (svex-eval (ts-qd-answer nil) env)))
 :hints (("Goal" :use ((:instance ts-middiv-active-gate (store t)) ts-middiv-checked-store
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-middiv-gate t)) (rhs (ts-norm-a "a_q" t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-middiv-gate t)) (rhs (ts-qd-answer nil))))
  :in-theory (union-theories '(ts-middiv-port ts-qd-selected (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-middiv-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-middiv-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-middiv-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-middiv-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-middiv-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-middiv-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-middiv-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-middiv-the-request-starts-the-signed-division-on-its-actual-operands
 (let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-middiv-clock-p pc nil env) (ts-middiv-operands-p env)) (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :divisor) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :zero) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :sign) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :shift) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :q) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-middiv-the-three-normalization-requests-initialize-the-physical-divider (field :remainder) (env (ts-row-edge-env rst rx prior)))
   (:instance ts-qn-initial-value-bits (x (svex-eval (ts-div-source :a) (ts-row-edge-env rst rx prior))) (d (svex-eval (ts-div-source :den) (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m d) (s14-div-digits 0 m d)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-middiv-issued ts-middiv-numerical-magnitude-form
    ts-middiv-operands-p ts-middiv-known-equality ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer posp bitp (:e posp) (:e zp)
    (:e <) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-middiv-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
 (implies (and (ts-qn-bits-p pin) (ts-middiv-clock-p pc t (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior)))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (path '("core" . "a_q")) (width 64) (p pin) (q next))
    (:instance ts-middiv-retirement-places-the-rounded-result-in-the-scalar-register (env (ts-qn-env pin prior))))
    :in-theory (union-theories '(ts-qn-held-result ts-factor-rising-env ts-norm-a (:e ts-head-weight-path-compatible-p) (:e natp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-middiv-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthmd ts-middiv-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-middiv-window-p (pc issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-middiv-clock-p pc nil (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-middiv-clock-p pc t (ts-qn-env store retiring)))))
(defthmd ts-middiv-the-normalization-divisions-write-the-reference-quotient
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future after))))
    (implies (and (ts-middiv-window-p pc issue digits terminal held store prior)
                  (ts-middiv-operands-p env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (

   (:instance ts-middiv-the-request-starts-the-signed-division-on-its-actual-operands (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-middiv-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register (pin store) (next future) (prior (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   (:instance ts-middiv-result-is-a-physical-word (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-middiv-window-p ts-middiv-operands-p ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-middiv-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))





(defun ts-middiv-scaled (base ell row ram tape)
 (let ((rom (acl2::stories260k-fixed-rom)))
  (* (* (acl2::tp-read (list :x row) ram rom tape) (acl2::tp-read (ts-layer-gain-address base ell row) ram rom tape)) 512)))
(local (defthmd ts-middiv-signed-operands-fit
 (implies (and (signed-byte-p 16 x) (signed-byte-p 10 gain)) (signed-byte-p 64 (* (* x gain) 512)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))
(local (fgl::def-fgl-thm ts-middiv-signed-after-wrap (equal (logext 64 (loghead 64 v)) (logext 64 v)) :rule-classes nil))
(local (defthmd ts-middiv-wrapping-the-trained-numerator-is-exact
 (let ((n (ts-middiv-scaled base ell row ram tape)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior))
    (equal (logext 64 (loghead 64 n)) n)))
 :hints (("Goal" :use ((:instance ts-middiv-signed-after-wrap (v (ts-middiv-scaled base ell row ram tape)))
       (:instance ts-ref-x-ram-agrees-p-necc (probe row))
       (:instance ts-layer-gain-two-fitted-clocks-deliver-the-trained-attention-or-feed-forward-normalization-coefficient
          (pc base) (read (nth 0 pins)) (hold (nth 1 pins)) (q (nth 2 pins)))
       (:instance ts-middiv-signed-operands-fit (x (acl2::tp-read (list :x row) ram (acl2::stories260k-fixed-rom) tape))
          (gain (acl2::tp-read (ts-layer-gain-address base ell row) ram (acl2::stories260k-fixed-rom) tape))))
   :in-theory (union-theories '(ts-middiv-scaled ts-layer-gain-fetch-p ts-layer-gain-coordinate-p acl2::logext-identity
      bitops::signed-byte-p-of-logext (:e nfix) (:e posp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-middiv-quotient-state (pins digits terminal held store prior)
 (ts-row-replay (ts-qn-window-pins (nth 18 pins) digits terminal held store) (ts-mp-state-at 18 pins prior)))
(local (defthmd ts-middiv-replay-finishes-at-the-store
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-middiv-positive-width-is-valid-for-denominator-read
 (implies (unsigned-byte-p 47 v) (unsigned-byte-p 48 v))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-middiv-the-layer-normalizer-divides-the-original-activation-times-its-trained-gain
 (let* ((den (ts-mp-at 0 (ts-mp-den t nil))) (scaled (ts-middiv-scaled base ell row ram tape))
        (entry (ts-mp-state-at 18 pins prior)) (issue (nth 18 pins))
        (out (ts-middiv-quotient-state pins digits terminal held store prior))
        (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future out))))
  (implies (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midseq-row-prefix-p base pins prior) (posp den) (unsigned-byte-p 47 den)
       (ts-middiv-window-p (+ 2 base) issue digits terminal held store entry))
    (and (unsigned-byte-p 64 word)
       (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate scaled) (list :immediate den)))))))
 :hints (("Goal" :use ((:instance ts-middiv-positive-width-is-valid-for-denominator-read (v (ts-mp-at 0 (ts-mp-den t nil))))
      ts-midseq-the-layer-divider-receives-the-scaled-trained-product-and-the-original-denominator
      ts-middiv-wrapping-the-trained-numerator-is-exact
      (:instance ts-middiv-the-normalization-divisions-write-the-reference-quotient (pc (+ 2 base))
        (issue (nth 18 pins)) (prior (ts-mp-state-at 18 pins prior))))
    :in-theory (union-theories '(ts-middiv-quotient-state ts-middiv-replay-finishes-at-the-store ts-middiv-scaled ts-middiv-operands-p ts-mp-env-at
        bitops::unsigned-byte-p-of-loghead bitops::unsigned-byte-p-incr (:e natp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
