; Check the trained projection dividers and the SwiGLU quotient on the actual
; fit03 circuit, from the issued words through its 64 digits to writeback.
(in-package "SV")
(include-book "fitted-feed-forward-clear-and-clipping" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; All seven trained projection dividers use a constant positive divisor.
; The SwiGLU divider uses the positive denominator held in scalar A.
(defconst *ts-fd-sites* '(12 16 20 55 69 73 82 86))
(defun ts-fd-numerator (pc)
 (if (equal pc 82) (ts-norm-a "b_operand" nil)
   (s14-public-limit-term 64 (svex-call 'signx (list 40 (ts-mw-accumulator-input (1- pc)))))))
(defun ts-fd-denominator (pc)
 (cond ((equal pc 82) (ts-norm-a "a_operand" nil)) ((member-equal pc '(12 16)) 256) (t 512)))
(defun ts-fd-issued (pc field)
 (case field (:divisor (ts-fd-denominator pc)) (:shift (ts-qd-mag (ts-fd-numerator pc)))
    (:sign (ts-qd-signed-bit (ts-fd-numerator pc))) (:zero (m5d-vg-test '=== (ts-fd-denominator pc) 0)) (otherwise 0)))
(defun ts-fd-issue-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 2) (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
    (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0) (ts-head-clock-sized 64 (ts-fd-numerator pc))
    (ts-head-clock-sized 63 (ts-fd-denominator pc))
    (if (equal pc 55) (ts-head-clock-sized 48 (ts-rms-ss t nil)) 1))))
(defun ts-fd-checked-field (pc field actual)
 (ts-qd-selected (ts-fd-issue-guard pc) (if actual (ts-qd-reg field t) (ts-fd-issued pc field))))
(defun ts-fd-dest (pc next) (ts-norm-a (if (equal pc 82) "b_q" "a_q") next))
(defun ts-fd-store-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 127) (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
          (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil)))))
(defun ts-fd-store (pc actual)
 (ts-qd-selected (ts-fd-store-guard pc) (if actual (ts-fd-dest pc t) (ts-qd-answer nil))))
(ts-factor-compare (ts-fd-checked-field 82 :divisor t) (ts-fd-checked-field 82 :divisor nil) ts-fd-82-divisor)
(ts-factor-compare (ts-fd-checked-field 82 :zero t) (ts-fd-checked-field 82 :zero nil) ts-fd-82-zero)
(ts-factor-compare (ts-fd-checked-field 82 :shift t) (ts-fd-checked-field 82 :shift nil) ts-fd-82-shift)
(ts-factor-compare (ts-fd-checked-field 82 :sign t) (ts-fd-checked-field 82 :sign nil) ts-fd-82-sign)
(ts-factor-compare (ts-fd-checked-field 82 :q t) (ts-fd-checked-field 82 :q nil) ts-fd-82-q)
(ts-factor-compare (ts-fd-checked-field 82 :remainder t) (ts-fd-checked-field 82 :remainder nil) ts-fd-82-remainder)
(ts-factor-compare (ts-fd-store 82 t) (ts-fd-store 82 nil) ts-fd-82-store)
(ts-factor-compare (ts-fd-checked-field 69 :divisor t) (ts-fd-checked-field 69 :divisor nil) ts-fd-69-divisor)
(ts-factor-compare (ts-fd-checked-field 69 :zero t) (ts-fd-checked-field 69 :zero nil) ts-fd-69-zero)
(ts-factor-compare (ts-fd-checked-field 69 :shift t) (ts-fd-checked-field 69 :shift nil) ts-fd-69-shift)
(ts-factor-compare (ts-fd-checked-field 69 :sign t) (ts-fd-checked-field 69 :sign nil) ts-fd-69-sign)
(ts-factor-compare (ts-fd-checked-field 69 :q t) (ts-fd-checked-field 69 :q nil) ts-fd-69-q)
(ts-factor-compare (ts-fd-checked-field 69 :remainder t) (ts-fd-checked-field 69 :remainder nil) ts-fd-69-remainder)
(ts-factor-compare (ts-fd-store 69 t) (ts-fd-store 69 nil) ts-fd-69-store)
(ts-factor-compare (ts-fd-checked-field 73 :divisor t) (ts-fd-checked-field 73 :divisor nil) ts-fd-73-divisor)
(ts-factor-compare (ts-fd-checked-field 73 :zero t) (ts-fd-checked-field 73 :zero nil) ts-fd-73-zero)
(ts-factor-compare (ts-fd-checked-field 73 :shift t) (ts-fd-checked-field 73 :shift nil) ts-fd-73-shift)
(ts-factor-compare (ts-fd-checked-field 73 :sign t) (ts-fd-checked-field 73 :sign nil) ts-fd-73-sign)
(ts-factor-compare (ts-fd-checked-field 73 :q t) (ts-fd-checked-field 73 :q nil) ts-fd-73-q)
(ts-factor-compare (ts-fd-checked-field 73 :remainder t) (ts-fd-checked-field 73 :remainder nil) ts-fd-73-remainder)
(ts-factor-compare (ts-fd-store 73 t) (ts-fd-store 73 nil) ts-fd-73-store)
(ts-factor-compare (ts-fd-checked-field 12 :divisor t) (ts-fd-checked-field 12 :divisor nil) ts-fd-12-divisor)
(ts-factor-compare (ts-fd-checked-field 12 :zero t) (ts-fd-checked-field 12 :zero nil) ts-fd-12-zero)
(ts-factor-compare (ts-fd-checked-field 12 :shift t) (ts-fd-checked-field 12 :shift nil) ts-fd-12-shift)
(ts-factor-compare (ts-fd-checked-field 12 :sign t) (ts-fd-checked-field 12 :sign nil) ts-fd-12-sign)
(ts-factor-compare (ts-fd-checked-field 12 :q t) (ts-fd-checked-field 12 :q nil) ts-fd-12-q)
(ts-factor-compare (ts-fd-checked-field 12 :remainder t) (ts-fd-checked-field 12 :remainder nil) ts-fd-12-remainder)
(ts-factor-compare (ts-fd-store 12 t) (ts-fd-store 12 nil) ts-fd-12-store)
(ts-factor-compare (ts-fd-checked-field 16 :divisor t) (ts-fd-checked-field 16 :divisor nil) ts-fd-16-divisor)
(ts-factor-compare (ts-fd-checked-field 16 :zero t) (ts-fd-checked-field 16 :zero nil) ts-fd-16-zero)
(ts-factor-compare (ts-fd-checked-field 16 :shift t) (ts-fd-checked-field 16 :shift nil) ts-fd-16-shift)
(ts-factor-compare (ts-fd-checked-field 16 :sign t) (ts-fd-checked-field 16 :sign nil) ts-fd-16-sign)
(ts-factor-compare (ts-fd-checked-field 16 :q t) (ts-fd-checked-field 16 :q nil) ts-fd-16-q)
(ts-factor-compare (ts-fd-checked-field 16 :remainder t) (ts-fd-checked-field 16 :remainder nil) ts-fd-16-remainder)
(ts-factor-compare (ts-fd-store 16 t) (ts-fd-store 16 nil) ts-fd-16-store)
(ts-factor-compare (ts-fd-checked-field 20 :divisor t) (ts-fd-checked-field 20 :divisor nil) ts-fd-20-divisor)
(ts-factor-compare (ts-fd-checked-field 20 :zero t) (ts-fd-checked-field 20 :zero nil) ts-fd-20-zero)
(ts-factor-compare (ts-fd-checked-field 20 :shift t) (ts-fd-checked-field 20 :shift nil) ts-fd-20-shift)
(ts-factor-compare (ts-fd-checked-field 20 :sign t) (ts-fd-checked-field 20 :sign nil) ts-fd-20-sign)
(ts-factor-compare (ts-fd-checked-field 20 :q t) (ts-fd-checked-field 20 :q nil) ts-fd-20-q)
(ts-factor-compare (ts-fd-checked-field 20 :remainder t) (ts-fd-checked-field 20 :remainder nil) ts-fd-20-remainder)
(ts-factor-compare (ts-fd-store 20 t) (ts-fd-store 20 nil) ts-fd-20-store)
(ts-factor-compare (ts-fd-checked-field 55 :divisor t) (ts-fd-checked-field 55 :divisor nil) ts-fd-55-divisor)
(ts-factor-compare (ts-fd-checked-field 55 :zero t) (ts-fd-checked-field 55 :zero nil) ts-fd-55-zero)
(ts-factor-compare (ts-fd-checked-field 55 :shift t) (ts-fd-checked-field 55 :shift nil) ts-fd-55-shift)
(ts-factor-compare (ts-fd-checked-field 55 :sign t) (ts-fd-checked-field 55 :sign nil) ts-fd-55-sign)
(ts-factor-compare (ts-fd-checked-field 55 :q t) (ts-fd-checked-field 55 :q nil) ts-fd-55-q)
(ts-factor-compare (ts-fd-checked-field 55 :remainder t) (ts-fd-checked-field 55 :remainder nil) ts-fd-55-remainder)
(ts-factor-compare (ts-fd-store 55 t) (ts-fd-store 55 nil) ts-fd-55-store)
(ts-factor-compare (ts-fd-checked-field 86 :divisor t) (ts-fd-checked-field 86 :divisor nil) ts-fd-86-divisor)
(ts-factor-compare (ts-fd-checked-field 86 :zero t) (ts-fd-checked-field 86 :zero nil) ts-fd-86-zero)
(ts-factor-compare (ts-fd-checked-field 86 :shift t) (ts-fd-checked-field 86 :shift nil) ts-fd-86-shift)
(ts-factor-compare (ts-fd-checked-field 86 :sign t) (ts-fd-checked-field 86 :sign nil) ts-fd-86-sign)
(ts-factor-compare (ts-fd-checked-field 86 :q t) (ts-fd-checked-field 86 :q nil) ts-fd-86-q)
(ts-factor-compare (ts-fd-checked-field 86 :remainder t) (ts-fd-checked-field 86 :remainder nil) ts-fd-86-remainder)
(ts-factor-compare (ts-fd-store 86 t) (ts-fd-store 86 nil) ts-fd-86-store)

(defun ts-fd-request-p (pc env)
 (and (member-equal pc *ts-fd-sites*) (ts-factor-clock-p pc 2 env)
   (equal (svex-eval (ts-slow-field nil :busy nil) env) 0) (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)
   (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))))
(defun ts-fd-operands-p (pc env)
 (let ((x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env)))
   (and (unsigned-byte-p 64 x) (unsigned-byte-p 63 d) (posp d))))
(defun ts-fd-retire-p (pc env)
 (and (member-equal pc *ts-fd-sites*) (ts-factor-clock-p pc 127 env)
      (equal (svex-eval (ts-slow-field nil :valid nil) env) 1) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(local (defthmd ts-fd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-fd-known-equality m5d-vg-all ts-fd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fd-request-guard-value
 (implies (and (ts-fd-request-p pc env) (ts-fd-operands-p pc env)) (equal (svex-eval (ts-fd-issue-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fd-issue-guard ts-fd-request-p ts-fd-operands-p ts-fd-cursor-value
     ts-fd-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fd-eval-bitand ts-row-eval-of-integer
     member-equal (:e 4vec-bitand) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e integerp) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fd-fields-checked
 (implies (and (member-equal pc *ts-fd-sites*) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-fd-checked-field pc field t) env) (svex-eval (ts-fd-checked-field pc field nil) env)))
 :hints (("Goal" :use (ts-fd-12-divisor ts-fd-12-zero ts-fd-12-shift ts-fd-12-sign ts-fd-12-q ts-fd-12-remainder ts-fd-16-divisor ts-fd-16-zero ts-fd-16-shift ts-fd-16-sign ts-fd-16-q ts-fd-16-remainder ts-fd-20-divisor ts-fd-20-zero ts-fd-20-shift ts-fd-20-sign ts-fd-20-q ts-fd-20-remainder ts-fd-55-divisor ts-fd-55-zero ts-fd-55-shift ts-fd-55-sign ts-fd-55-q ts-fd-55-remainder ts-fd-69-divisor ts-fd-69-zero ts-fd-69-shift ts-fd-69-sign ts-fd-69-q ts-fd-69-remainder ts-fd-73-divisor ts-fd-73-zero ts-fd-73-shift ts-fd-73-sign ts-fd-73-q ts-fd-73-remainder ts-fd-82-divisor ts-fd-82-zero ts-fd-82-shift ts-fd-82-sign ts-fd-82-q ts-fd-82-remainder ts-fd-86-divisor ts-fd-86-zero ts-fd-86-shift ts-fd-86-sign ts-fd-86-q ts-fd-86-remainder)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-fd-the-eight-divide-instructions-initialize-the-physical-divider
 (implies (and (ts-fd-request-p pc env) (ts-fd-operands-p pc env) (member-equal field '(:divisor :zero :shift :sign :q :remainder)))
    (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-fd-issued pc field) env)))
 :hints (("Goal" :use (ts-fd-request-guard-value ts-fd-fields-checked
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-fd-issue-guard pc)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-fd-issue-guard pc)) (rhs (ts-fd-issued pc field))))
   :in-theory (union-theories '(ts-fd-request-p ts-fd-checked-field ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fd-retire-guard-value
 (implies (and (ts-fd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env))) (equal (svex-eval (ts-fd-store-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fd-store-guard ts-fd-retire-p ts-fd-cursor-value ts-fd-known-equality
    ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fd-eval-bitand ts-row-eval-of-integer member-equal (:e 4vec-bitand)
    endp car-cons cdr-cons (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fd-every-store-check
 (implies (member-equal pc *ts-fd-sites*) (equal (svex-eval (ts-fd-store pc t) env) (svex-eval (ts-fd-store pc nil) env)))
 :hints (("Goal" :use (ts-fd-12-store ts-fd-16-store ts-fd-20-store ts-fd-55-store ts-fd-69-store ts-fd-73-store ts-fd-82-store ts-fd-86-store)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-fd-the-eight-divide-instructions-retire-the-quotient-to-their-designated-scalar
 (implies (and (ts-fd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
   (equal (svex-eval (ts-fd-dest pc t) env) (svex-eval (ts-qd-answer nil) env)))
 :hints (("Goal" :use (ts-fd-every-store-check ts-fd-retire-guard-value
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fd-store-guard pc)) (rhs (ts-fd-dest pc t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fd-store-guard pc)) (rhs (ts-qd-answer nil))))
   :in-theory (union-theories '(ts-fd-store ts-fd-store-guard ts-fd-retire-p ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fd-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-fd-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-fd-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-fd-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-fd-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-fd-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-fd-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-fd-the-request-starts-the-signed-division-on-its-actual-operands
 (let* ((env (ts-row-edge-env rst rx prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-fd-request-p pc env) (ts-fd-operands-p pc env)) (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :divisor) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :zero) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :sign) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :shift) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :q) (env (ts-row-edge-env rst rx prior)))
        (:instance ts-fd-the-eight-divide-instructions-initialize-the-physical-divider (field :remainder) (env (ts-row-edge-env rst rx prior)))
   (:instance ts-qn-initial-value-bits (x (svex-eval (ts-fd-numerator pc) (ts-row-edge-env rst rx prior))) (d (svex-eval (ts-fd-denominator pc) (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m d) (s14-div-digits 0 m d)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-fd-issued ts-fd-numerical-magnitude-form
    ts-fd-operands-p ts-fd-known-equality ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer posp bitp (:e posp) (:e zp)
    (:e <) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fd-observing-the-destination-register-reads-the-preceding-write
  (implies (and (member-equal name '(("core" . "a_q") ("core" . "b_q")))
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
(local (defthmd ts-fd-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd ts-fd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register
 (implies (and (ts-qn-bits-p pin) (ts-fd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-fd-dest pc nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior)))
 :hints (("Goal" :cases ((equal pc 82)) :use ((:instance ts-fd-observing-the-destination-register-reads-the-preceding-write
     (name (if (equal pc 82) '("core" . "b_q") '("core" . "a_q"))) (width 64)
     (rst (car pin)) (rx (cadr pin)) (next-rst (car next)) (next-rx (cadr next)))
    (:instance ts-fd-the-eight-divide-instructions-retire-the-quotient-to-their-designated-scalar (env (ts-qn-env pin prior))))
    :in-theory (union-theories '(ts-qn-held-result ts-qn-bits-p ts-qn-env ts-fd-dest ts-norm-a ts-fd-normalize-pin
          (:e member-equal) (:e natp) (:e equal) (:e cons)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fd-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-fd-window-p (pc issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-fd-request-p pc (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-fd-retire-p pc (ts-qn-env store retiring)))))
(defthmd ts-fd-the-seven-projection-divisions-and-swiglu-division-write-the-reference-quotient
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-fd-dest pc nil) (ts-qn-env future after))))
    (implies (and (ts-fd-window-p pc issue digits terminal held store prior)
                  (ts-fd-operands-p pc env))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (

   (:instance ts-fd-the-request-starts-the-signed-division-on-its-actual-operands (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-fd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval (ts-fd-denominator pc) (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-fd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval (ts-fd-denominator pc) (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-fd-the-retiring-edge-copies-the-rounded-quotient-into-the-correct-register (pin store) (next future) (prior (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   (:instance ts-fd-result-is-a-physical-word (x (svex-eval (ts-fd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval (ts-fd-denominator pc) (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-fd-numerator pc) (ts-qn-env issue prior))) (d (svex-eval (ts-fd-denominator pc) (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-fd-window-p ts-fd-operands-p ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-fd-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))





(local (defthmd ts-fd-replay-finishes-at-retirement
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fd-zero-index-environment
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-fd-clipping-representable
 (let ((v (ts-pd-model-clip (logext 64 word))))
  (and (equal (logext 16 (ts-norm-reference-word word)) v)
       (equal (logext 40 (loghead 40 v)) v))) :rule-classes nil))
(defun ts-fd-model-div (x d) (acl2::s14-m1-op :div (logext 64 x) d 0))
(local (defthmd ts-fd-model-division-is-the-reference-instruction
 (equal (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d))) (ts-fd-model-div x d))
 :hints (("Goal" :in-theory (e/d (ts-fd-model-div acl2::s14-m1-op acl2::tp-value) (logext round))))))
(local (defthmd ts-fd-destination-is-the-next-clips-source
 (implies (member-equal pc '(69 73 82)) (and (ts-fc-clip-p (1+ pc)) (equal (ts-fc-scalar (1+ pc) nil nil) (ts-fd-dest pc nil))))
 :hints (("Goal" :in-theory (enable ts-fc-clip-p ts-fc-scalar ts-fd-dest member-equal)))))
(defthmd ts-fd-feed-forward-division-and-clipping-write-the-model-integer
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-fd-numerator pc) env)) (d (svex-eval (ts-fd-denominator pc) env))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (gatep (ts-fc-gate-bank-p (1+ pc)))
        (result (ts-pd-model-clip (ts-fd-model-div x d))))
  (implies (and (member-equal pc '(69 73 82)) (ts-fd-window-p pc issue digits terminal held store prior)
      (ts-fc-window-p 8 (1+ pc) row clips before) (ts-fd-operands-p pc env) (unsigned-byte-p 9 probe))
    (and (equal (ts-gw-word gatep probe after)
           (if (equal probe row) (loghead 40 result) (ts-gw-word gatep probe before)))
         (implies (equal probe row) (equal (logext 40 (ts-gw-word gatep probe after)) result)))))
 :hints (("Goal" :use ((:instance ts-fd-the-seven-projection-divisions-and-swiglu-division-write-the-reference-quotient (future (nth 0 clips)))
       (:instance ts-fc-the-gate-and-up-stores-write-the-correct-clear-or-clipped-scalar-and-preserve-other-rows
          (pc (1+ pc)) (pins clips) (prior (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior)))
       ts-fd-destination-is-the-next-clips-source
       (:instance ts-fd-clipping-representable
         (word (svex-eval (ts-fd-dest pc nil) (ts-qn-env (nth 0 clips) (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))))))
   :in-theory (union-theories '(ts-fd-replay-finishes-at-retirement ts-fd-zero-index-environment ts-fc-reference
      ts-fd-model-division-is-the-reference-instruction (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-fd-the-final-gate-write-matches-the-trained-swiglu-row
 (let* ((env (ts-qn-env issue prior)) (rom (acl2::stories260k-fixed-rom))
        (g (acl2::tp-read (list :gate row) ram rom tape)) (u (acl2::tp-read (list :up row) ram rom tape))
        (e (acl2::s14-swiglu-exp g ram rom tape)) (block (acl2::s14-swiglu-block ell pos))
        (out (acl2::tp-run-block (acl2::tp-count block) block ram rom tape))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (x (svex-eval (ts-fd-numerator 82) env)) (d (svex-eval (ts-fd-denominator 82) env)))
  (implies (and (unsigned-byte-p 8 row) (< row 172) (ts-fd-window-p 82 issue digits terminal held store prior)
       (ts-fc-window-p 8 83 row clips before) (ts-fd-operands-p 82 env)
       (equal (logext 64 x) (acl2::s14-swiglu-num g u e)) (equal d (acl2::s14-swiglu-den e)))
     (equal (logext 40 (ts-gw-word t row after)) (acl2::tp-read (list :gate row) out rom tape))))
 :hints (("Goal" :use ((:instance ts-fd-feed-forward-division-and-clipping-write-the-model-integer (pc 82) (probe row))
        (:instance acl2::s14-real-swiglu-layer-returns-all-172-saturated-activations (acl2::q row) (acl2::ell ell) (acl2::pos pos)
            (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-fd-model-div ts-pd-model-clip acl2::s14-complete-swiglu-value bitops::unsigned-byte-p-incr
         acl2::unsigned-byte-p-forward natp unsigned-byte-p integer-range-p (:e expt) (:e ts-fc-gate-bank-p) (:e <) (:e binary-+)
         (:e member-equal) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
