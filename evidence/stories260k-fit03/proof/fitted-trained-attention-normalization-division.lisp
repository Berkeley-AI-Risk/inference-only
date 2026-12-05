; Follow the fitted signed attention division from its two RAM fetch clocks
; through divider issue, all 64 digits, and the held result at age 127.
(in-package "SV")
(include-book "fitted-trained-attention-weighted-value-fold" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vnd-raw-numerator () (ts-ard-bus :att))
(defun ts-vnd-word ()
 (s14-public-limit-term 64 (svex-call 'signx (list 56 (ts-vnd-raw-numerator)))))
(defun ts-vnd-denominator () (ts-hraw-q :sum nil))
; The fitted shared operand mux carries this saved bit into its four-valued cone.
(defun ts-vnd-saved-low () (s14-public-limit-term 1 (ts-rms-ss t nil)))
(defun ts-vnd-issued (field)
 (case field
  (:divisor (ts-vnd-denominator))
  (:shift (ts-qd-mag (ts-vnd-word)))
  (:sign (ts-qd-signed-bit (ts-vnd-word)))
  (:zero (m5d-vg-test '=== (ts-vnd-denominator) 0))
  (otherwise 0)))
(defun ts-vnd-issue-guard ()
 (m5d-vg-all
  (list (ts-factor-cursor 52 2)
        (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
        (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0)
        (ts-head-clock-sized 56 (ts-vnd-raw-numerator))
        (ts-head-clock-sized 38 (ts-vnd-denominator))
        (ts-head-clock-sized 1 (ts-vnd-saved-low)))))
(defun ts-vnd-checked-field (field actual)
 (ts-qd-selected (ts-vnd-issue-guard) (if actual (ts-qd-reg field t) (ts-vnd-issued field))))
(ts-factor-compare (ts-vnd-checked-field :divisor t) (ts-vnd-checked-field :divisor nil) ts-vnd-52-divisor)
(ts-factor-compare (ts-vnd-checked-field :zero t) (ts-vnd-checked-field :zero nil) ts-vnd-52-zero)
(ts-factor-compare (ts-vnd-checked-field :shift t) (ts-vnd-checked-field :shift nil) ts-vnd-52-shift)
(ts-factor-compare (ts-vnd-checked-field :sign t) (ts-vnd-checked-field :sign nil) ts-vnd-52-sign)
(ts-factor-compare (ts-vnd-checked-field :q t) (ts-vnd-checked-field :q nil) ts-vnd-52-q)
(ts-factor-compare (ts-vnd-checked-field :remainder t) (ts-vnd-checked-field :remainder nil) ts-vnd-52-remainder)
(defun ts-vnd-request-p (env)
 (and (ts-factor-clock-p 52 2 env) (equal (svex-eval (ts-slow-field nil :busy nil) env) 0) (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
(defun ts-vnd-operands-p (env)
 (let ((raw (svex-eval (ts-vnd-raw-numerator) env))
       (den (svex-eval (ts-vnd-denominator) env)))
   (and (unsigned-byte-p 56 raw) (unsigned-byte-p 38 den) (posp den)
        (unsigned-byte-p 1 (svex-eval (ts-vnd-saved-low) env)))))
(defthmd ts-vnd-the-divider-word-is-the-sign-extension-of-the-attention-bus
 (implies (integerp (svex-eval (ts-vnd-raw-numerator) env))
  (equal (svex-eval (ts-vnd-word) env)
         (loghead 64 (logext 56 (svex-eval (ts-vnd-raw-numerator) env)))))
 :hints (("Goal" :in-theory (enable ts-vnd-word s14-public-limit-term svex-eval
     svexlist-eval svex-apply 4vec-concat 4vec-sign-ext))))
(local (defthmd ts-vnd-operand-widths
 (implies (ts-vnd-operands-p env)
  (and (unsigned-byte-p 64 (svex-eval (ts-vnd-word) env))
       (unsigned-byte-p 63 (svex-eval (ts-vnd-denominator) env))))
 :hints (("Goal" :use (ts-vnd-the-divider-word-is-the-sign-extension-of-the-attention-bus
    (:instance bitops::unsigned-byte-p-incr (acl2::a 38) (acl2::b 63)
       (acl2::x (svex-eval (ts-vnd-denominator) env)))
    (:instance bitops::unsigned-byte-p-of-loghead (acl2::size 64) (acl2::size1 64)
       (acl2::i (logext 56 (svex-eval (ts-vnd-raw-numerator) env)))))
  :in-theory (union-theories '(ts-vnd-operands-p bitops::unsigned-byte-p-of-loghead bitops::unsigned-byte-p-incr
      acl2::unsigned-byte-p-forward (:e nfix) (:e natp) (:e <) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defun ts-vnd-retire-p (env)
 (and (ts-factor-clock-p 52 127 env) (equal (svex-eval (ts-slow-field nil :valid nil) env) 1) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(local (defthmd ts-vnd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-vnd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-vnd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-vnd-known-equality m5d-vg-all ts-vnd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnd-request-guard-value
 (implies (and (ts-vnd-request-p env) (ts-vnd-operands-p env)) (equal (svex-eval (ts-vnd-issue-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-vnd-issue-guard ts-vnd-request-p ts-vnd-operands-p ts-vnd-cursor-value
     ts-vnd-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-vnd-eval-bitand ts-row-eval-of-integer
     member-equal (:e 4vec-bitand) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e integerp) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnd-fields-checked
 (implies (member-equal field '(:divisor :zero :shift :sign :q :remainder))
   (equal (svex-eval (ts-vnd-checked-field field t) env) (svex-eval (ts-vnd-checked-field field nil) env)))
 :hints (("Goal" :use (ts-vnd-52-divisor ts-vnd-52-zero ts-vnd-52-shift ts-vnd-52-sign ts-vnd-52-q ts-vnd-52-remainder)
  :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum
 (implies (and (ts-vnd-request-p env) (ts-vnd-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-vnd-issued field) env)))
 :hints (("Goal" :use (ts-vnd-request-guard-value ts-vnd-fields-checked
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-vnd-issue-guard)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-vnd-issue-guard)) (rhs (ts-vnd-issued field))))
   :in-theory (union-theories '(ts-vnd-request-p ts-vnd-checked-field ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vnd-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-vnd-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-vnd-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-vnd-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-vnd-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-vnd-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-vnd-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-vnd-issue-starts-the-signed-attention-division
 (let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-vnd-word) env)) (d (svex-eval (ts-vnd-denominator) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-vnd-request-p env) (ts-vnd-operands-p env)) (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-vnd-operand-widths (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :divisor) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :zero) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :sign) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :shift) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :q) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-vnd-issue-latches-the-signed-attention-magnitude-and-positive-head-sum (field :remainder) (env (ts-row-edge-env rst rx prior)))
   (:instance ts-qn-initial-value-bits (x (svex-eval (ts-vnd-word) (ts-row-edge-env rst rx prior))) (d (svex-eval (ts-vnd-denominator) (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m d) (s14-div-digits 0 m d)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-vnd-issued ts-vnd-numerical-magnitude-form
    ts-vnd-operands-p ts-vnd-known-equality ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer posp bitp (:e posp) (:e zp)
    (:e <) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-vnd-the-two-fetch-clocks-deliver-the-original-attention-word-and-the-corresponding-head-sum
 (let* ((env (ts-factor-rising-env h issue (ts-row-state-after prior r)))
        (den (ts-ahead-word :sum 40 (logtail 3 row) prior)))
  (implies (and (ts-ard-read-p :normalize 52 row 0 0 r h prior)
                (ts-hraw-read-p 52 row r h prior)
                (unsigned-byte-p 40 den))
     (and (equal (svex-eval (ts-ard-bus :att) env) (ts-ard-word :att row prior))
          (equal (svex-eval (ts-hraw-q :sum nil) env) den))))
 :hints (("Goal" :use ((:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word
    (site :normalize) (pc 52) (head row) (col 0) (inner 0))
    (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head (pc 52)))
   :in-theory (union-theories '(ts-ard-index ts-hraw-index (:e ts-ard-bank) (:e ts-ard-component-p) (:e ts-ard-grid-p)
           (:e ts-hraw-bank) (:e ts-ahead-width) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vnd-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd ts-vnd-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-vnd-window-p (issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-vnd-request-p (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-vnd-retire-p (ts-qn-env store retiring)))))

(defun ts-vnd-retiring (issue digits terminal held prior)
 (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)))
(defthmd ts-vnd-the-divider-holds-the-rounded-attention-quotient-at-the-store
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-vnd-word) env)) (d (svex-eval (ts-vnd-denominator) env)) (word (ts-qn-held-result store (ts-vnd-retiring issue digits terminal held prior))))
   (implies (and (ts-vnd-window-p issue digits terminal held store prior) (ts-vnd-operands-p env))
     (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
          (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use ((:instance ts-vnd-operand-widths (env (ts-qn-env issue prior)))
   (:instance ts-vnd-issue-starts-the-signed-attention-division (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-vnd-word) (ts-qn-env issue prior))) (d (svex-eval (ts-vnd-denominator) (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-vnd-word) (ts-qn-env issue prior))) (d (svex-eval (ts-vnd-denominator) (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-vnd-result-is-a-physical-word (x (svex-eval (ts-vnd-word) (ts-qn-env issue prior))) (d (svex-eval (ts-vnd-denominator) (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-vnd-word) (ts-qn-env issue prior))) (d (svex-eval (ts-vnd-denominator) (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-vnd-retiring ts-vnd-window-p ts-vnd-operands-p ts-row-eval-of-integer (:e posp) ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-vnd-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
