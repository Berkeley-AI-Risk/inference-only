; Check the four rotary divider runs from their original scalar reads through rounded division by 16384 and the final B or C write.
(in-package "SV")
(include-book "fitted-trained-rotary-multiply-writebacks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-rd-sites* '(26 27 34 35))
(defun ts-rd-b-p (pc) (member-equal pc '(26 34)))
(defun ts-rd-numerator (pc) (ts-norm-a (if (ts-rd-b-p pc) "b_operand" "c_operand") nil))
(defun ts-rd-issued (pc field)
 (case field (:divisor 16384) (:shift (ts-qd-mag (ts-rd-numerator pc)))
    (:sign (ts-qd-signed-bit (ts-rd-numerator pc))) (:zero (m5d-vg-test '=== 16384 0)) (otherwise 0)))
(defun ts-rd-issue-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 2) (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
    (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0) (ts-head-clock-sized 64 (ts-rd-numerator pc))
    (ts-head-clock-sized 63 16384))))
(defun ts-rd-checked-field (pc field actual)
 (ts-qd-selected (ts-rd-issue-guard pc) (if actual (ts-qd-reg field t) (ts-rd-issued pc field))))
(defun ts-rd-dest (pc next) (ts-norm-a (if (ts-rd-b-p pc) "b_q" "c_q") next))
(defun ts-rd-store-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 127) (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
          (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil)))))
(defun ts-rd-store (pc actual)
 (ts-qd-selected (ts-rd-store-guard pc) (if actual (ts-rd-dest pc t) (ts-qd-answer nil))))
(ts-factor-compare (ts-rd-checked-field 26 :divisor t) (ts-rd-checked-field 26 :divisor nil) ts-rd-26-divisor)
(ts-factor-compare (ts-rd-checked-field 26 :zero t) (ts-rd-checked-field 26 :zero nil) ts-rd-26-zero)
(ts-factor-compare (ts-rd-checked-field 26 :shift t) (ts-rd-checked-field 26 :shift nil) ts-rd-26-shift)
(ts-factor-compare (ts-rd-checked-field 26 :sign t) (ts-rd-checked-field 26 :sign nil) ts-rd-26-sign)
(ts-factor-compare (ts-rd-checked-field 26 :q t) (ts-rd-checked-field 26 :q nil) ts-rd-26-q)
(ts-factor-compare (ts-rd-checked-field 26 :remainder t) (ts-rd-checked-field 26 :remainder nil) ts-rd-26-remainder)
(ts-factor-compare (ts-rd-store 26 t) (ts-rd-store 26 nil) ts-rd-26-store)
(ts-factor-compare (ts-rd-checked-field 27 :divisor t) (ts-rd-checked-field 27 :divisor nil) ts-rd-27-divisor)
(ts-factor-compare (ts-rd-checked-field 27 :zero t) (ts-rd-checked-field 27 :zero nil) ts-rd-27-zero)
(ts-factor-compare (ts-rd-checked-field 27 :shift t) (ts-rd-checked-field 27 :shift nil) ts-rd-27-shift)
(ts-factor-compare (ts-rd-checked-field 27 :sign t) (ts-rd-checked-field 27 :sign nil) ts-rd-27-sign)
(ts-factor-compare (ts-rd-checked-field 27 :q t) (ts-rd-checked-field 27 :q nil) ts-rd-27-q)
(ts-factor-compare (ts-rd-checked-field 27 :remainder t) (ts-rd-checked-field 27 :remainder nil) ts-rd-27-remainder)
(ts-factor-compare (ts-rd-store 27 t) (ts-rd-store 27 nil) ts-rd-27-store)
(ts-factor-compare (ts-rd-checked-field 34 :divisor t) (ts-rd-checked-field 34 :divisor nil) ts-rd-34-divisor)
(ts-factor-compare (ts-rd-checked-field 34 :zero t) (ts-rd-checked-field 34 :zero nil) ts-rd-34-zero)
(ts-factor-compare (ts-rd-checked-field 34 :shift t) (ts-rd-checked-field 34 :shift nil) ts-rd-34-shift)
(ts-factor-compare (ts-rd-checked-field 34 :sign t) (ts-rd-checked-field 34 :sign nil) ts-rd-34-sign)
(ts-factor-compare (ts-rd-checked-field 34 :q t) (ts-rd-checked-field 34 :q nil) ts-rd-34-q)
(ts-factor-compare (ts-rd-checked-field 34 :remainder t) (ts-rd-checked-field 34 :remainder nil) ts-rd-34-remainder)
(ts-factor-compare (ts-rd-store 34 t) (ts-rd-store 34 nil) ts-rd-34-store)
(ts-factor-compare (ts-rd-checked-field 35 :divisor t) (ts-rd-checked-field 35 :divisor nil) ts-rd-35-divisor)
(ts-factor-compare (ts-rd-checked-field 35 :zero t) (ts-rd-checked-field 35 :zero nil) ts-rd-35-zero)
(ts-factor-compare (ts-rd-checked-field 35 :shift t) (ts-rd-checked-field 35 :shift nil) ts-rd-35-shift)
(ts-factor-compare (ts-rd-checked-field 35 :sign t) (ts-rd-checked-field 35 :sign nil) ts-rd-35-sign)
(ts-factor-compare (ts-rd-checked-field 35 :q t) (ts-rd-checked-field 35 :q nil) ts-rd-35-q)
(ts-factor-compare (ts-rd-checked-field 35 :remainder t) (ts-rd-checked-field 35 :remainder nil) ts-rd-35-remainder)
(ts-factor-compare (ts-rd-store 35 t) (ts-rd-store 35 nil) ts-rd-35-store)

(defun ts-rd-request-p (pc env)
 (and (member-equal pc *ts-rd-sites*) (ts-factor-clock-p pc 2 env)
   (equal (svex-eval (ts-slow-field nil :busy nil) env) 0) (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
(defun ts-rd-operands-p (pc env)
 (let ((x (svex-eval (ts-rd-numerator pc) env)) (d (svex-eval 16384 env)))
   (and (unsigned-byte-p 64 x) (unsigned-byte-p 63 d) (posp d))))
(defun ts-rd-retire-p (pc env)
 (and (member-equal pc *ts-rd-sites*) (ts-factor-clock-p pc 127 env)
      (equal (svex-eval (ts-slow-field nil :valid nil) env) 1) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(local (defthmd ts-rd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-rd-known-equality m5d-vg-all ts-rd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rd-request-guard-value
 (implies (and (ts-rd-request-p pc env) (ts-rd-operands-p pc env)) (equal (svex-eval (ts-rd-issue-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rd-issue-guard ts-rd-request-p ts-rd-operands-p ts-rd-cursor-value
     ts-rd-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-rd-eval-bitand ts-row-eval-of-integer
     member-equal (:e 4vec-bitand) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e integerp) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rd-fields-checked
 (implies (and (member-equal pc *ts-rd-sites*) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-rd-checked-field pc field t) env) (svex-eval (ts-rd-checked-field pc field nil) env)))
 :hints (("Goal" :use (ts-rd-26-divisor ts-rd-26-zero ts-rd-26-shift ts-rd-26-sign ts-rd-26-q ts-rd-26-remainder ts-rd-27-divisor ts-rd-27-zero ts-rd-27-shift ts-rd-27-sign ts-rd-27-q ts-rd-27-remainder ts-rd-34-divisor ts-rd-34-zero ts-rd-34-shift ts-rd-34-sign ts-rd-34-q ts-rd-34-remainder ts-rd-35-divisor ts-rd-35-zero ts-rd-35-shift ts-rd-35-sign ts-rd-35-q ts-rd-35-remainder)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-rd-the-four-rotary-divisions-initialize-the-physical-divider
 (implies (and (ts-rd-request-p pc env) (ts-rd-operands-p pc env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-rd-issued pc field) env)))
 :hints (("Goal" :use (ts-rd-request-guard-value ts-rd-fields-checked
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-issue-guard pc)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-issue-guard pc)) (rhs (ts-rd-issued pc field))))
   :in-theory (union-theories '(ts-rd-request-p ts-rd-checked-field ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rd-retire-guard-value
 (implies (and (ts-rd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env))) (equal (svex-eval (ts-rd-store-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rd-store-guard ts-rd-retire-p ts-rd-cursor-value ts-rd-known-equality
    ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-rd-eval-bitand ts-row-eval-of-integer member-equal (:e 4vec-bitand)
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rd-every-store-check
 (implies (member-equal pc *ts-rd-sites*) (equal (svex-eval (ts-rd-store pc t) env) (svex-eval (ts-rd-store pc nil) env)))
 :hints (("Goal" :use (ts-rd-26-store ts-rd-27-store ts-rd-34-store ts-rd-35-store)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-rd-the-four-rotary-divisions-retire-the-quotient-to-their-designated-scalar
 (implies (and (ts-rd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-rd-dest pc t) env) (svex-eval (ts-qd-answer nil) env)))
 :hints (("Goal" :use (ts-rd-every-store-check ts-rd-retire-guard-value
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-store-guard pc)) (rhs (ts-rd-dest pc t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-store-guard pc)) (rhs (ts-qd-answer nil))))
   :in-theory (union-theories '(ts-rd-store ts-rd-store-guard ts-rd-retire-p ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rd-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-rd-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-rd-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-rd-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-rd-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-rd-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-rd-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-rd-the-request-starts-the-signed-division-on-its-actual-operands
 (let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-rd-numerator pc) env)) (d (svex-eval 16384 env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-rd-request-p pc env) (ts-rd-operands-p pc env)) (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :divisor) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :zero) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :sign) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :shift) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :q) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-rd-the-four-rotary-divisions-initialize-the-physical-divider (field :remainder) (env (ts-row-edge-env rst rx prior)))
   (:instance ts-qn-initial-value-bits (x (svex-eval (ts-rd-numerator pc) (ts-row-edge-env rst rx prior))) (d (svex-eval 16384 (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m d) (s14-div-digits 0 m d)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-rd-issued ts-rd-numerical-magnitude-form
    ts-rd-operands-p ts-rd-known-equality ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer posp bitp (:e posp) (:e zp)
    (:e <) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rd-observing-the-destination-register-reads-the-preceding-write
  (implies (and (member-equal name '(("core" . "c_q") ("core" . "b_q")))
                (equal width 64) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rd-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd ts-rd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
 (implies (and (ts-qn-bits-p pin) (ts-rd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-rd-dest pc nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior)))
 :hints (("Goal" :cases ((ts-rd-b-p pc)) :use ((:instance ts-rd-observing-the-destination-register-reads-the-preceding-write
     (name (if (ts-rd-b-p pc) '("core" . "b_q") '("core" . "c_q"))) (width 64)
     (rst (car pin)) (rx (cadr pin)) (next-rst (car next)) (next-rx (cadr next)))
    (:instance ts-rd-the-four-rotary-divisions-retire-the-quotient-to-their-designated-scalar (env (ts-qn-env pin prior))))
    :in-theory (union-theories '(ts-qn-held-result ts-qn-bits-p ts-qn-env ts-rd-dest ts-norm-a ts-rd-normalize-pin
          (:e member-equal) (:e natp) (:e equal) (:e cons)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rd-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-rd-window-p (pc issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-rd-request-p pc (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-rd-retire-p pc (ts-qn-env store retiring)))))
(defthmd ts-rd-the-four-rotary-divisions-write-the-reference-quotient
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-rd-numerator pc) env)) (d (svex-eval 16384 env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future after))))
    (implies (and (ts-rd-window-p pc issue digits terminal held store prior)
                  (ts-rd-operands-p pc env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (

   (:instance ts-rd-the-request-starts-the-signed-division-on-its-actual-operands (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-rd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval 16384 (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-rd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval 16384 (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-rd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register (pin store) (next future) (prior (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   (:instance ts-rd-result-is-a-physical-word (x (svex-eval (ts-rd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval 16384 (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-rd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval 16384 (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-rd-window-p ts-rd-operands-p ts-row-eval-of-integer (:e posp) ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-rd-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-rd-latch (pc next) (ts-norm-a (if (ts-rd-b-p pc) "b_operand" "c_operand") next))
(defun ts-rd-read-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized 64 (if (equal age 0) (ts-rd-dest pc nil) (ts-rd-latch pc nil))))))
(defun ts-rd-read-port (pc age actual)
 (ts-qd-selected (ts-rd-read-guard pc age) (if actual (ts-rd-latch pc t) (if (equal age 0) (ts-rd-dest pc nil) (ts-rd-latch pc nil)))))
(ts-factor-compare (ts-rd-read-port 26 0 t) (ts-rd-read-port 26 0 nil) ts-rd-read-26-0)
(ts-factor-compare (ts-rd-read-port 26 1 t) (ts-rd-read-port 26 1 nil) ts-rd-read-26-1)
(ts-factor-compare (ts-rd-read-port 27 0 t) (ts-rd-read-port 27 0 nil) ts-rd-read-27-0)
(ts-factor-compare (ts-rd-read-port 27 1 t) (ts-rd-read-port 27 1 nil) ts-rd-read-27-1)
(ts-factor-compare (ts-rd-read-port 34 0 t) (ts-rd-read-port 34 0 nil) ts-rd-read-34-0)
(ts-factor-compare (ts-rd-read-port 34 1 t) (ts-rd-read-port 34 1 nil) ts-rd-read-34-1)
(ts-factor-compare (ts-rd-read-port 35 0 t) (ts-rd-read-port 35 0 nil) ts-rd-read-35-0)
(ts-factor-compare (ts-rd-read-port 35 1 t) (ts-rd-read-port 35 1 nil) ts-rd-read-35-1)
(local (defthmd ts-rd-read-cones
 (implies (and (member-equal pc *ts-rd-sites*) (member-equal age '(0 1)))
    (equal (svex-eval (ts-rd-read-port pc age t) env) (svex-eval (ts-rd-read-port pc age nil) env)))
 :hints (("Goal" :use (ts-rd-read-26-0 ts-rd-read-26-1 ts-rd-read-27-0 ts-rd-read-27-1 ts-rd-read-34-0 ts-rd-read-34-1 ts-rd-read-35-0 ts-rd-read-35-1)
    :in-theory (union-theories '(member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rd-guard-at-read
 (implies (and (member-equal pc *ts-rd-sites*) (member-equal age '(0 1)) (ts-factor-clock-p pc age env)
        (unsigned-byte-p 64 (svex-eval (if (equal age 0) (ts-rd-dest pc nil) (ts-rd-latch pc nil)) env)))
   (equal (svex-eval (ts-rd-read-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rd-read-guard ts-rd-cursor-value ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-rd-eval-bitand ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e 4vec-bitand) (:e natp) (:e car)
    (:e cdr) (:e consp) (:e integerp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rd-old-latch-follows-new
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rd-latch pc nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-rd-latch pc t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-rd-latch ts-norm-a ts-rad-a-physical-state-word-follows-one-clock (:e cons)
     (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rd-fetch-one-clock
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (src (if (equal age 0) (ts-rd-dest pc nil) (ts-rd-latch pc nil))))
  (implies (and (ts-qn-bits-p p) (member-equal pc *ts-rd-sites*) (member-equal age '(0 1)) (ts-factor-clock-p pc age env) (unsigned-byte-p 64 (svex-eval src env)))
    (equal (svex-eval (ts-rd-latch pc nil) next) (svex-eval src env))))
 :hints (("Goal" :use (ts-rd-old-latch-follows-new (:instance ts-rd-guard-at-read (env (ts-qn-env p prior)))
    (:instance ts-rd-read-cones (env (ts-qn-env p prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-read-guard pc age)) (rhs (ts-rd-latch pc t)) (env (ts-qn-env p prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rd-read-guard pc age)) (rhs (if (equal age 0) (ts-rd-dest pc nil) (ts-rd-latch pc nil))) (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-rd-read-port ts-qd-selected (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-rd-fetch-p (pc read hold prior)
 (and (member-equal pc *ts-rd-sites*) (ts-qn-bits-p read) (ts-qn-bits-p hold) (ts-factor-clock-p pc 0 (ts-qn-env read prior))
    (ts-factor-clock-p pc 1 (ts-factor-rising-env read hold prior))))
(defthmd ts-rd-read-and-hold-deliver-the-original-rotary-numerator-at-issue
 (let ((raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env read prior))) (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (ts-rd-fetch-p pc read hold prior) (unsigned-byte-p 64 raw))
     (and (equal (svex-eval (ts-rd-numerator pc) env) raw) (ts-rd-operands-p pc env))))
 :hints (("Goal" :use ((:instance ts-rd-fetch-one-clock (age 0) (p read) (q hold))
     (:instance ts-rd-fetch-one-clock (age 1) (p hold) (q issue) (prior (ts-row-state-after prior read))))
  :in-theory (union-theories '(ts-rd-fetch-p ts-rd-operands-p ts-rd-latch ts-rd-numerator ts-factor-rising-env ts-pr-fetch-state
     ts-row-eval-of-integer (:e integerp) (:e posp) (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rd-window-after
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-rd-the-rotary-divisions-write-the-original-scalar-rounded-by-16384
 (let* ((start (ts-pr-fetch-state read hold prior)) (raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env read prior)))
    (after (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start)) (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future after))))
 (implies (and (ts-rd-fetch-p pc read hold prior) (unsigned-byte-p 64 raw) (ts-rd-window-p pc issue digits terminal held store start))
    (and (equal word (s14-div-result-word raw 16384)) (unsigned-byte-p 64 word)
     (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 raw)) (list :immediate 16384)))))))
 :hints (("Goal" :use (ts-rd-read-and-hold-deliver-the-original-rotary-numerator-at-issue
    (:instance ts-rd-the-four-rotary-divisions-write-the-reference-quotient (prior (ts-pr-fetch-state read hold prior))))
   :in-theory (union-theories '(ts-rd-window-after ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
