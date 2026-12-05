; Trace signed score division through all 64 divider digits to the three physical planes of its selected score row.
(in-package "SV")
(include-book "fitted-trained-attention-score-scaling-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-scd-issued (field)
 (case field (:divisor 8388608) (:shift (ts-qd-mag (ts-norm-a "a_operand" nil)))
    (:sign (ts-qd-signed-bit (ts-norm-a "a_operand" nil))) (:zero (m5d-vg-test '=== 8388608 0)) (otherwise 0)))
(defun ts-scd-issue-guard ()
 (m5d-vg-all (list (ts-factor-cursor 45 2) (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
    (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0) (ts-head-clock-sized 64 (ts-norm-a "a_operand" nil))
    (ts-head-clock-sized 63 8388608))))
(defun ts-scd-checked-field (field actual)
 (ts-qd-selected (ts-scd-issue-guard) (if actual (ts-qd-reg field t) (ts-scd-issued field))))
(ts-factor-compare (ts-scd-checked-field :divisor t) (ts-scd-checked-field :divisor nil) ts-scd-45-divisor)
(ts-factor-compare (ts-scd-checked-field :zero t) (ts-scd-checked-field :zero nil) ts-scd-45-zero)
(ts-factor-compare (ts-scd-checked-field :shift t) (ts-scd-checked-field :shift nil) ts-scd-45-shift)
(ts-factor-compare (ts-scd-checked-field :sign t) (ts-scd-checked-field :sign nil) ts-scd-45-sign)
(ts-factor-compare (ts-scd-checked-field :q t) (ts-scd-checked-field :q nil) ts-scd-45-q)
(ts-factor-compare (ts-scd-checked-field :remainder t) (ts-scd-checked-field :remainder nil) ts-scd-45-remainder)
(defun ts-scd-read-source (age) (ts-norm-a (if (equal age 0) "a_q" "a_operand") nil))
(defun ts-scd-read-guard (age)
 (m5d-vg-all (list (ts-factor-cursor 45 age) (ts-head-clock-sized 64 (ts-scd-read-source age)))))
(defun ts-scd-read-port (age actual)
 (ts-qd-selected (ts-scd-read-guard age) (if actual (ts-norm-a "a_operand" t) (ts-scd-read-source age))))
(ts-factor-compare (ts-scd-read-port 0 t) (ts-scd-read-port 0 nil) ts-scd-read-0)
(ts-factor-compare (ts-scd-read-port 1 t) (ts-scd-read-port 1 nil) ts-scd-read-1)
(defun ts-scd-store-guard ()
 (m5d-vg-all (list (ts-factor-cursor 45 127) (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
          (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil)))))
(defun ts-scd-slice (plane)
 (svex-call 'partsel (list (ts-aw-plane-shift nil plane) (ts-aw-plane-width nil plane) (ts-qd-answer nil))))
(defun ts-scd-store-port (plane actual)
 (ts-qd-selected (ts-scd-store-guard) (if actual (ts-aw-write-word nil plane) (ts-scd-slice plane))))
(ts-factor-compare (ts-scd-store-port 0 t) (ts-scd-store-port 0 nil) ts-scd-store-0)
(ts-factor-compare (ts-scd-store-port 1 t) (ts-scd-store-port 1 nil) ts-scd-store-1)
(ts-factor-compare (ts-scd-store-port 2 t) (ts-scd-store-port 2 nil) ts-scd-store-2)

(defun ts-scd-request-p (env)
 (and (ts-factor-clock-p 45 2 env) (equal (svex-eval (ts-slow-field nil :busy nil) env) 0) (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
(defun ts-scd-operands-p (env)
 (let ((x (svex-eval (ts-norm-a "a_operand" nil) env)) (d (svex-eval 8388608 env)))
   (and (unsigned-byte-p 64 x) (unsigned-byte-p 63 d) (posp d))))
(defun ts-scd-retire-p (env)
 (and (ts-factor-clock-p 45 127 env) (equal (svex-eval (ts-slow-field nil :valid nil) env) 1) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(local (defthmd ts-scd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-scd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-scd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-scd-known-equality m5d-vg-all ts-scd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scd-request-guard-value
 (implies (and (ts-scd-request-p env) (ts-scd-operands-p env)) (equal (svex-eval (ts-scd-issue-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-scd-issue-guard ts-scd-request-p ts-scd-operands-p ts-scd-cursor-value
     ts-scd-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-scd-eval-bitand ts-row-eval-of-integer
     member-equal (:e 4vec-bitand) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e integerp) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scd-fields-checked
 (implies (member-equal field '(:divisor :zero :shift :sign :q :remainder))
   (equal (svex-eval (ts-scd-checked-field field t) env) (svex-eval (ts-scd-checked-field field nil) env)))
 :hints (("Goal" :use (ts-scd-45-divisor ts-scd-45-zero ts-scd-45-shift ts-scd-45-sign ts-scd-45-q ts-scd-45-remainder)
  :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator
 (implies (and (ts-scd-request-p env) (ts-scd-operands-p env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-scd-issued field) env)))
 :hints (("Goal" :use (ts-scd-request-guard-value ts-scd-fields-checked
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-issue-guard)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-issue-guard)) (rhs (ts-scd-issued field))))
   :in-theory (union-theories '(ts-scd-request-p ts-scd-checked-field ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-scd-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-scd-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-scd-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-scd-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-scd-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-scd-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-scd-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-scd-the-score-division-starts-the-signed-recurrence
 (let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-norm-a "a_operand" nil) env)) (d (svex-eval 8388608 env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-scd-request-p env) (ts-scd-operands-p env)) (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :divisor) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :zero) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :sign) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :shift) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :q) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-scd-the-score-division-issues-its-original-signed-numerator-and-fixed-positive-denominator (field :remainder) (env (ts-row-edge-env rst rx prior)))
   (:instance ts-qn-initial-value-bits (x (svex-eval (ts-norm-a "a_operand" nil) (ts-row-edge-env rst rx prior))) (d (svex-eval 8388608 (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m d) (s14-div-digits 0 m d)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-scd-issued ts-scd-numerical-magnitude-form
    ts-scd-operands-p ts-scd-known-equality ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer posp bitp (:e posp) (:e zp)
    (:e <) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-scd-read-cones
 (implies (member-equal age '(0 1)) (equal (svex-eval (ts-scd-read-port age t) env) (svex-eval (ts-scd-read-port age nil) env)))
 :hints (("Goal" :use (ts-scd-read-0 ts-scd-read-1) :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scd-guard-at-read
 (implies (and (member-equal age '(0 1)) (ts-factor-clock-p 45 age env) (unsigned-byte-p 64 (svex-eval (ts-scd-read-source age) env)))
   (equal (svex-eval (ts-scd-read-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-scd-read-guard ts-scd-cursor-value ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-scd-eval-bitand ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e 4vec-bitand) (:e natp) (:e car)
    (:e cdr) (:e consp) (:e integerp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scd-old-latch-follows-new
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-norm-a "a_operand" nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-norm-a "a_operand" t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-a ts-rad-a-physical-state-word-follows-one-clock (:e cons)
     (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scd-fetch-one-clock
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (src (if (equal age 0) (ts-norm-a "a_q" nil) (ts-norm-a "a_operand" nil))))
  (implies (and (ts-qn-bits-p p) (member-equal age '(0 1)) (ts-factor-clock-p 45 age env) (unsigned-byte-p 64 (svex-eval src env)))
    (equal (svex-eval (ts-norm-a "a_operand" nil) next) (svex-eval src env))))
 :hints (("Goal" :use (ts-scd-old-latch-follows-new (:instance ts-scd-guard-at-read (env (ts-qn-env p prior)))
    (:instance ts-scd-read-cones (env (ts-qn-env p prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-read-guard age)) (rhs (ts-norm-a "a_operand" t)) (env (ts-qn-env p prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-read-guard age)) (rhs (if (equal age 0) (ts-norm-a "a_q" nil) (ts-norm-a "a_operand" nil))) (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-scd-read-port ts-scd-read-source ts-qd-selected (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-scd-fetch-p (read hold prior)
 (and (ts-qn-bits-p read) (ts-qn-bits-p hold) (ts-factor-clock-p 45 0 (ts-qn-env read prior))
    (ts-factor-clock-p 45 1 (ts-factor-rising-env read hold prior))))
(defthmd ts-scd-the-two-fetch-clocks-supply-the-original-numerator
 (let ((raw (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env read prior))) (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (ts-scd-fetch-p read hold prior) (unsigned-byte-p 64 raw))
     (and (equal (svex-eval (ts-norm-a "a_operand" nil) env) raw) (ts-scd-operands-p env))))
 :hints (("Goal" :use ((:instance ts-scd-fetch-one-clock (age 0) (p read) (q hold))
     (:instance ts-scd-fetch-one-clock (age 1) (p hold) (q issue) (prior (ts-row-state-after prior read))))
  :in-theory (union-theories '(ts-scd-fetch-p ts-scd-operands-p ts-factor-rising-env ts-pr-fetch-state
     ts-row-eval-of-integer (:e integerp) (:e posp) (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-scd-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd ts-scd-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-scd-window-p (issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-scd-request-p (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-scd-retire-p (ts-qn-env store retiring)))))

(defun ts-scd-retiring (issue digits terminal held prior)
 (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)))
(defthmd ts-scd-the-divider-holds-the-rounded-score-quotient-at-the-store
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-norm-a "a_operand" nil) env)) (word (ts-qn-held-result store (ts-scd-retiring issue digits terminal held prior))))
   (implies (and (ts-scd-window-p issue digits terminal held store prior) (ts-scd-operands-p env))
     (and (equal word (s14-div-result-word x 8388608)) (unsigned-byte-p 64 word)
          (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate 8388608)))))))
 :hints (("Goal" :use (

   (:instance ts-scd-the-score-division-starts-the-signed-recurrence (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-norm-a "a_operand" nil) (ts-qn-env issue prior))) (d (svex-eval 8388608 (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-norm-a "a_operand" nil) (ts-qn-env issue prior))) (d (svex-eval 8388608 (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-scd-result-is-a-physical-word (x (svex-eval (ts-norm-a "a_operand" nil) (ts-qn-env issue prior))) (d (svex-eval 8388608 (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-norm-a "a_operand" nil) (ts-qn-env issue prior))) (d (svex-eval 8388608 (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-scd-retiring ts-scd-window-p ts-scd-operands-p ts-row-eval-of-integer (:e posp) ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-scd-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))



(local (defthmd ts-scd-retire-guard-value
 (implies (and (ts-scd-retire-p env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env))) (equal (svex-eval (ts-scd-store-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-scd-store-guard ts-scd-retire-p ts-scd-cursor-value ts-scd-known-equality
    ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-scd-eval-bitand ts-row-eval-of-integer member-equal (:e 4vec-bitand)
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scd-checked-store
 (implies (member-equal plane '(0 1 2)) (equal (svex-eval (ts-scd-store-port plane t) env) (svex-eval (ts-scd-store-port plane nil) env)))
 :hints (("Goal" :use (ts-scd-store-0 ts-scd-store-1 ts-scd-store-2)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-scd-the-three-score-ram-planes-receive-the-rounded-quotient-bits
 (let ((word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-scd-retire-p env) (unsigned-byte-p 64 word) (member-equal plane '(0 1 2)))
  (equal (svex-eval (ts-row-pack-bits (ts-aw-data :score plane)) env)
         (loghead (ts-aw-plane-width nil plane) (logtail (ts-aw-plane-shift nil plane) word)))))
 :hints (("Goal" :use (ts-scd-checked-store ts-scd-retire-guard-value
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-store-guard)) (rhs (ts-aw-write-word nil plane)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-scd-store-guard)) (rhs (ts-scd-slice plane))))
  :in-theory (union-theories '(ts-scd-store-port ts-scd-slice ts-qd-selected ts-aw-write-word svex-rewrite-top-correct ts-draw-known-slice-is-loghead-of-logtail
       acl2::unsigned-byte-p-forward ts-aw-plane-width ts-aw-plane-shift member-equal car-cons cdr-cons (:e binary-*) (:e nfix) (:e natp)
       (:e posp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-scd-pack-score
 (equal (ts-ard-pack :score (4vec-concat 16 a 0) (4vec-concat 16 b 0) (4vec-concat 16 c 0)) (ts-ard-pack :score a b c))))
(local (defthmd ts-scd-whole-word
 (equal (ts-ard-word :score probe st) (ts-ard-pack :score (ts-awr-word :score 0 probe st) (ts-awr-word :score 1 probe st) (ts-awr-word :score 2 probe st)))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-word ts-awr-word ts-scd-pack-score (:e ts-ard-width) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-scd-physical-enable
 (implies (and (member-equal pc '(44 45 46)) (member-equal plane '(0 1 2)) (ts-qa-clock-p env) (ts-factor-clock-p pc age env))
  (equal (svex-eval (ts-aw-enable :score plane) env) (if (and (equal pc 45) (equal age 127)) 1 0)))
 :hints (("Goal" :use ((:instance ts-aw-only-the-seven-fast-or-slow-attention-stores-write-these-ram-banks (bank :score)))
   :in-theory (union-theories '(ts-factor-clock-p ts-aw-write-p member-equal (:e ts-ard-planes) (:e ts-aw-fast) (:e ts-aw-slow)
     (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-scd-scaling-clocks-outside-the-quotient-store-preserve-all-1024-score-rows
 (let ((env (ts-qn-env pin prior)))
 (implies (and (member-equal pc '(44 45 46)) (not (and (equal pc 45) (equal age 127))) (ts-qn-bits-p pin)
      (ts-factor-clock-p pc age env) (ts-qa-clock-p env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-row-state-after prior pin)) (ts-ard-word :score probe prior))))
 :hints (("Goal" :use ((:instance ts-scd-physical-enable (plane 0) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 0) (bank :score))
     (:instance ts-scd-physical-enable (plane 1) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 1) (bank :score))
     (:instance ts-scd-physical-enable (plane 2) (env (ts-qn-env pin prior)))
      (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 2) (bank :score)))
  :in-theory (union-theories '(ts-scd-whole-word ts-awr-row-p (:e member-equal) (:e ts-ard-planes) (:e ts-ard-wide) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-scd-address-size
 (implies (ts-aw-addr-p 45 head col 0 env) (unsigned-byte-p 10 (ts-ard-index :score head col 0)))
 :hints (("Goal" :in-theory (e/d (ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-ard-index unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p)
   (logapp ts-factor-clock-p svex-eval))))))

(local (defthmd ts-scd-store-plane
 (let* ((env (ts-qn-env pin prior)) (row (ts-ard-index :score head col 0)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-scd-retire-p env) (ts-aw-addr-p 45 head col 0 env) (unsigned-byte-p 64 word)
               (member-equal plane '(0 1 2)) (unsigned-byte-p 10 probe))
  (equal (ts-awr-word :score plane probe (ts-row-state-after prior pin))
    (if (equal probe row) (4vec-concat 16 (loghead (ts-aw-plane-width nil plane) (logtail (ts-aw-plane-shift nil plane) word)) 0) (ts-awr-word :score plane probe prior)))))
 :hints (("Goal" :use ((:instance ts-scd-the-three-score-ram-planes-receive-the-rounded-quotient-bits (env (ts-qn-env pin prior)))
    (:instance ts-scd-physical-enable (pc 45) (age 127) (env (ts-qn-env pin prior)))
    (:instance ts-scd-address-size (env (ts-qn-env pin prior)))
    (:instance ts-aw-the-seven-physical-attention-stores-address-the-scheduled-memory-word (pc 45) (inner 0) (env (ts-qn-env pin prior)))
    (:instance ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane (bank :score) (row (ts-ard-index :score head col 0))))
   :in-theory (union-theories '(ts-scd-retire-p ts-awr-row-p (:e ts-ard-width) (:e ts-aw-site) (:e ts-ard-bank) (:e ts-ard-planes)
     (:e ts-ard-wide) (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-scd-reassemble
 (implies (integerp x)
 (equal (ts-ard-pack :score (4vec-concat 16 (loghead 16 (logtail 0 x)) 0) (4vec-concat 16 (loghead 16 (logtail 16 x)) 0)
                   (4vec-concat 16 (loghead 8 (logtail 32 x)) 0)) (loghead 40 x))) :rule-classes nil))
(defthmd ts-scd-the-rounded-quotient-replaces-exactly-the-addressed-forty-bit-score
 (let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-qd-answer nil) env)))
 (implies (and (ts-qn-bits-p pin) (ts-qa-clock-p env) (ts-scd-retire-p env) (ts-aw-addr-p 45 head col 0 env)
               (unsigned-byte-p 64 word) (unsigned-byte-p 10 probe))
    (equal (ts-ard-word :score probe (ts-row-state-after prior pin))
       (if (equal probe (ts-ard-index :score head col 0)) (loghead 40 word) (ts-ard-word :score probe prior)))))
 :hints (("Goal" :cases ((equal probe (ts-ard-index :score head col 0)))
  :use ((:instance ts-scd-store-plane (plane 0)) (:instance ts-scd-store-plane (plane 1)) (:instance ts-scd-store-plane (plane 2))
       (:instance ts-scd-reassemble (x (svex-eval (ts-qd-answer nil) (ts-qn-env pin prior)))))
  :in-theory (union-theories '(ts-scd-whole-word ts-aw-plane-width ts-aw-plane-shift acl2::unsigned-byte-p-forward (:e member-equal)
     (:e binary-*) (:e nfix) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-scd-the-original-numerator-divided-by-8388608-is-written-into-its-score-memory-row
 (let* ((start (ts-pr-fetch-state read hold prior)) (last (ts-scd-retiring issue digits terminal held start))
        (env (ts-qn-env store last)) (raw (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env read prior))))
  (implies (and (ts-scd-fetch-p read hold prior) (unsigned-byte-p 64 raw)
       (ts-scd-window-p issue digits terminal held store start) (ts-qa-clock-p env)
       (ts-aw-addr-p 45 head col 0 env) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-row-state-after last store))
      (if (equal probe (ts-ard-index :score head col 0)) (loghead 40 (s14-div-result-word raw 8388608))
          (ts-ard-word :score probe last)))))
 :hints (("Goal" :use (ts-scd-the-two-fetch-clocks-supply-the-original-numerator
     (:instance ts-scd-the-divider-holds-the-rounded-score-quotient-at-the-store (prior (ts-pr-fetch-state read hold prior)))
     (:instance ts-scd-the-rounded-quotient-replaces-exactly-the-addressed-forty-bit-score
       (pin store) (prior (ts-scd-retiring issue digits terminal held (ts-pr-fetch-state read hold prior)))))
   :in-theory (union-theories '(ts-scd-window-p ts-scd-retiring ts-qn-held-result ts-qn-env) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
