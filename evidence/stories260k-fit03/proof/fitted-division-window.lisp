; Prove the numerical result of a complete normalization divide on sampled fit03.
(in-package "SV")
(include-book "fitted-division-datapath"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "divider-math" :dir :fit14-slow
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Interpret the fitted SVEX expressions on defined integer operands.
(local (defthmd ts-qn-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-qn-known-comparison
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-qn-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-qn-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (defthmd ts-qn-subtract-words
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
     (equal (svex-eval (svex-call 'b- (list a b)) env) (- (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-minus 4vec-p-when-integerp)))))
(local (defthmd ts-qn-signed-operand
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (svex-call 'signx (list 48 a)) env) (logext 48 (svex-eval a env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(defun ts-qn-words (next env)
 (list (svex-eval (ts-qd-reg :shift next) env) (svex-eval (ts-qd-reg :q next) env)
       (svex-eval (ts-qd-reg :remainder next) env)))
(defun ts-qn-data-p (ds d sign zero)
 (and (unsigned-byte-p 64 (car ds)) (unsigned-byte-p 63 (cadr ds)) (unsigned-byte-p 64 (caddr ds))
      (unsigned-byte-p 64 d) (bitp sign) (bitp zero)))
(defun ts-qn-sized-digit (field ds d sign zero)
 (let* ((shift (car ds)) (q (cadr ds)) (r (caddr ds))
        (wide (logapp 1 (loghead 1 (logtail 63 shift)) r))
        (take (if (< wide d) 0 1)) (r1 (loghead 64 (if (< wide d) wide (- wide d))))
        (q1 (logapp 1 take q)) (twice (logapp 1 0 r1))
        (rounded (loghead 64 (+ q1 (if (< d twice) 1 (if (equal twice d) take 0))))))
   (case field (:shift (loghead 64 (logapp 1 0 shift))) (:q (loghead 63 q1)) (:remainder r1)
     (:answer (if (equal zero 1) 0 (if (equal sign 1) (loghead 64 (- rounded)) rounded)))
     (:sign sign) (:zero zero) (:divisor d))))
(fgl::def-fgl-thm ts-qn-the-sized-restoring-digit-has-the-reused-division-value
 (let* ((ds (list (loghead 64 shift) (loghead 63 q) (loghead 64 r))) (d (loghead 64 d))
        (sign (loghead 1 sign)) (zero (loghead 1 zero))
        (step (s14-div-push d ds)) (v (acl2::rmq-div-rounded d (caddr step) (cadr step))))
  (and (equal (ts-qn-sized-digit :shift ds d sign zero) (car step))
       (equal (ts-qn-sized-digit :q ds d sign zero) (loghead 63 (cadr step)))
       (equal (ts-qn-sized-digit :remainder ds d sign zero) (loghead 64 (caddr step)))
       (equal (ts-qn-sized-digit :answer ds d sign zero)
              (if (equal zero 1) 0 (if (equal sign 1) (loghead 64 (- v)) v)))))
 :rule-classes nil)

; Connect the numerical digit to the checked hardware expression.
(defun ts-qn-field-value (field env)
 (ts-qn-sized-digit field (ts-qn-words nil env) (svex-eval (ts-qd-reg :divisor nil) env)
       (svex-eval (ts-qd-reg :sign nil) env) (svex-eval (ts-qd-reg :zero nil) env)))
(defun ts-qn-known-inputs (env)
 (ts-qn-data-p (ts-qn-words nil env) (svex-eval (ts-qd-reg :divisor nil) env)
       (svex-eval (ts-qd-reg :sign nil) env) (svex-eval (ts-qd-reg :zero nil) env)))
(defthmd ts-qn-the-evaluated-datapath-performs-the-independent-digit
 (implies (and (member-equal field '(:divisor :shift :q :remainder :sign :zero :answer)) (ts-qn-known-inputs env))
     (equal (svex-eval (ts-qd-tick-value field) env) (ts-qn-field-value field env)))
 :hints (("Goal" :cases ((eq field :shift) (eq field :q) (eq field :remainder) (eq field :answer)
                         (eq field :divisor) (eq field :zero) (eq field :sign))
      :in-theory (union-theories
        '(ts-qn-known-inputs ts-qn-data-p ts-qn-words ts-qn-field-value ts-qn-sized-digit
          ts-qd-tick-value ts-qd-wide-shift ts-qd-new-rem ts-qd-new-q ts-qd-take ts-qd-rounded ts-qd-signed-bit
          ts-qn-known-comparison ts-qn-known-equality ts-qn-select-on-a-bit ts-qn-subtract-words
          ts-qn-negate-a-word ts-draw-known-sum-is-the-low-64-bits-of-addition
          ts-draw-known-slice-is-loghead-of-logtail ts-rng-concat-on-integers ts-rng-width-on-an-integer
          ts-row-eval-of-integer acl2::unsigned-byte-p-forward
          (:t loghead) (:t logtail) (:t logapp)
          bitp natp member-equal endp car-cons cdr-cons (:e natp) (:e integerp) (:e equal) (:e car) (:e cdr)
          (:e consp) (:e endp) (:e member-equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Transport observed register values across actual rising edges.
(defthmd ts-qn-physical-register-after-a-clock
 (implies (and (member-equal name '(("core" "divider" . "divisor_q") ("core" "divider" . "dividend_shift_q")
               ("core" "divider" . "quotient_q") ("core" "divider" . "remainder_q")
               ("core" "divider" . "negative_q") ("core" "divider" . "divide_by_zero_q")
               ("core" . "quotient_0") "quotient" ("core" . "a_q")))
               (natp width) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
    :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
         ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
         svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
         (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
         (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-observe-divider-field-after-a-clock
 (implies (and (member-equal field '(:divisor :shift :q :remainder :sign :zero)) (bitp rst) (bitp rx))
  (equal (svex-eval (ts-qd-reg field nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (svex-eval (ts-qd-reg field t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-reg ts-qn-physical-register-after-a-clock member-equal
                    (:e member-equal) (:e assoc-equal) car-cons cdr-cons (:e car) (:e cdr) (:e equal) (:e natp))
                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defun ts-qn-count-down (n)
 (if (zp n) 0 (1+ (ts-qn-count-down (1- n))))))
(local (defthmd ts-qn-one-result-bit
 (implies (integerp pos)
    (equal (svex-eval (svex-call 'partsel (list pos 1 form)) env)
           (4vec-part-select pos 1 (svex-eval form env))))
 :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                     4veclist-fix 4veclist-nth-safe-of-cons ts-row-eval-of-integer
                     4vec-fix-of-4vec 4vec-p-when-integerp return-type-of-svex-eval.val
                     car-cons cdr-cons (:e 4vec-fix) (:e zp) (:e consp) (:e fnsym-fix)
                     (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-qn-assembled-answer-bits-after-a-clock
 (implies (and (bitp rst) (bitp rx))
 (equal (svex-eval (ts-row-pack-bits (ts-qd-res-bits n nil))
                (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (svex-eval (ts-row-pack-bits (ts-qd-res-bits n t)) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :induct (ts-qn-count-down n)
     :in-theory (union-theories '((:induction ts-qn-count-down) ts-qd-res-bits ts-row-pack-bits
             ts-row-eval-constant-width-concat ts-qn-one-result-bit zp natp ts-qn-physical-register-after-a-clock
             ts-row-eval-of-integer (:e integerp) (:e natp) (:e member-equal) endp car-cons cdr-cons
             (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e zp)) (theory 'minimal-theory)))))
(defthmd ts-qn-observe-the-complete-answer-after-a-clock
 (implies (and (bitp rst) (bitp rx))
    (equal (svex-eval (ts-qd-answer nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
           (svex-eval (ts-qd-answer t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-answer ts-qn-assembled-answer-bits-after-a-clock svex-rewrite-top-correct)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Lift one checked register update to the mathematical restoring step.
(defthmd ts-qn-one-qualified-clock-advances-the-three-physical-digit-words
 (let* ((env (ts-row-edge-env rst rx prior)) (after (ts-row-state-after prior (list rst rx)))
        (next-env (ts-row-edge-env next-rst next-rx after)))
   (implies (and (bitp rst) (bitp rx) (ts-qn-known-inputs env)
                 (equal (svex-eval (ts-qd-enable :tick) env) 1))
      (equal (ts-qn-words nil next-env)
        (list (ts-qn-field-value :shift env) (ts-qn-field-value :q env) (ts-qn-field-value :remainder env)))))
 :hints (("Goal" :use ((:instance ts-qd-the-fitted-digit-advances-the-restoring-division (env (ts-row-edge-env rst rx prior)))
  (:instance ts-qn-the-evaluated-datapath-performs-the-independent-digit (field :shift) (env (ts-row-edge-env rst rx prior)))
  (:instance ts-qn-the-evaluated-datapath-performs-the-independent-digit (field :q) (env (ts-row-edge-env rst rx prior)))
  (:instance ts-qn-the-evaluated-datapath-performs-the-independent-digit (field :remainder) (env (ts-row-edge-env rst rx prior))))
    :in-theory (union-theories '(ts-qn-words ts-qn-observe-divider-field-after-a-clock (:e member-equal) (:e equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-one-qualified-clock-preserves-the-division-parameters
 (let* ((env (ts-row-edge-env rst rx prior)) (after (ts-row-state-after prior (list rst rx)))
        (next-env (ts-row-edge-env next-rst next-rx after)))
   (implies (and (bitp rst) (bitp rx) (member-equal field '(:divisor :sign :zero))
                 (equal (svex-eval (ts-qd-enable :tick) env) 1))
      (equal (svex-eval (ts-qd-reg field nil) next-env) (svex-eval (ts-qd-reg field nil) env))))
 :hints (("Goal" :use ((:instance ts-qd-the-fitted-digit-advances-the-restoring-division (env (ts-row-edge-env rst rx prior))))
    :in-theory (union-theories '(ts-qd-tick-value ts-qn-observe-divider-field-after-a-clock member-equal
        car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e member-equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-projected-hardware-words-equal-one-mathematical-division-step
 (let* ((env (ts-row-edge-env rst rx prior))
        (next-env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (d (svex-eval (ts-qd-reg :divisor nil) env))
        (step (s14-div-push d (ts-qn-words nil env))))
   (implies (and (bitp rst) (bitp rx) (ts-qn-known-inputs env) (equal (svex-eval (ts-qd-enable :tick) env) 1))
      (equal (ts-qn-words nil next-env) (list (car step) (loghead 63 (cadr step)) (loghead 64 (caddr step))))))
 :hints (("Goal" :use (ts-qn-one-qualified-clock-advances-the-three-physical-digit-words
     (:instance ts-qn-the-sized-restoring-digit-has-the-reused-division-value
          (shift (svex-eval (ts-qd-reg :shift nil) (ts-row-edge-env rst rx prior)))
          (q (svex-eval (ts-qd-reg :q nil) (ts-row-edge-env rst rx prior)))
          (r (svex-eval (ts-qd-reg :remainder nil) (ts-row-edge-env rst rx prior)))
          (d (svex-eval (ts-qd-reg :divisor nil) (ts-row-edge-env rst rx prior)))
          (sign (svex-eval (ts-qd-reg :sign nil) (ts-row-edge-env rst rx prior)))
          (zero (svex-eval (ts-qd-reg :zero nil) (ts-row-edge-env rst rx prior)))))
    :in-theory (union-theories '(ts-qn-known-inputs ts-qn-data-p ts-qn-field-value ts-qn-words
        acl2::loghead-identity bitp (:e loghead) car-cons cdr-cons (:e car) (:e cdr) (:e equal))
                        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-qn-signed-last (d step sign zero)
 (let ((m (acl2::rmq-div-rounded d (caddr step) (cadr step))))
   (if (equal zero 1) 0 (if (equal sign 1) (loghead 64 (- m)) m))))
(defthmd ts-qn-the-final-physical-clock-rounds-the-mathematical-quotient
 (let* ((env (ts-row-edge-env rst rx prior))
        (next-env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (d (svex-eval (ts-qd-reg :divisor nil) env)) (step (s14-div-push d (ts-qn-words nil env))))
   (implies (and (bitp rst) (bitp rx) (ts-qn-known-inputs env) (equal (svex-eval (ts-qd-enable :final) env) 1))
      (equal (svex-eval (ts-qd-answer nil) next-env)
             (ts-qn-signed-last d step (svex-eval (ts-qd-reg :sign nil) env) (svex-eval (ts-qd-reg :zero nil) env)))))
 :hints (("Goal" :use ((:instance ts-qd-the-last-digit-produces-the-signed-rounded-answer (env (ts-row-edge-env rst rx prior)))
            (:instance ts-qn-the-evaluated-datapath-performs-the-independent-digit (field :answer) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-qn-the-sized-restoring-digit-has-the-reused-division-value
          (shift (svex-eval (ts-qd-reg :shift nil) (ts-row-edge-env rst rx prior)))
          (q (svex-eval (ts-qd-reg :q nil) (ts-row-edge-env rst rx prior)))
          (r (svex-eval (ts-qd-reg :remainder nil) (ts-row-edge-env rst rx prior)))
          (d (svex-eval (ts-qd-reg :divisor nil) (ts-row-edge-env rst rx prior)))
          (sign (svex-eval (ts-qd-reg :sign nil) (ts-row-edge-env rst rx prior)))
          (zero (svex-eval (ts-qd-reg :zero nil) (ts-row-edge-env rst rx prior)))))
    :in-theory (union-theories '(ts-qn-observe-the-complete-answer-after-a-clock ts-qn-known-inputs ts-qn-data-p ts-qn-field-value ts-qn-words
        ts-qn-signed-last acl2::loghead-identity bitp (:e loghead) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e equal))
                        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Initialize the induction from the request operands.
(defun ts-qn-input-magnitude (x) (abs (logext 64 x)))
(defun ts-qn-input-sign (x) (if (< (logext 64 x) 0) 1 0))
(fgl::def-fgl-thm ts-qn-initial-value-bits
 (let* ((x (loghead 64 x)) (d (loghead 47 d)) (s (loghead 1 (logtail 63 x))))
  (and (equal s (ts-qn-input-sign x))
       (equal (if (equal s 1) (loghead 64 (- x)) x) (ts-qn-input-magnitude x))
       (unsigned-byte-p 64 (ts-qn-input-magnitude x)) (equal (loghead 64 (logext 48 d)) d)))
 :rule-classes nil)
(defun ts-qn-matches (i x d env)
 (and (equal (ts-qn-words nil env) (s14-div-digits i (ts-qn-input-magnitude x) d))
      (equal (svex-eval (ts-qd-reg :divisor nil) env) d)
      (equal (svex-eval (ts-qd-reg :sign nil) env) (ts-qn-input-sign x))
      (equal (svex-eval (ts-qd-reg :zero nil) env) 0)))
(local (fgl::def-fgl-thm ts-qn-the-high-numerator-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-qn-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-qn-the-high-numerator-bit-is-binary (x (svex-eval form env)))
       (:instance ts-qn-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-qn-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qn-request-establishes-the-mathematical-initial-state
 (let* ((env (ts-row-edge-env rst rx prior))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env)))
  (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-qd-enable :issue) env) 1)
                (unsigned-byte-p 64 x) (unsigned-byte-p 47 d) (posp d))
           (ts-qn-matches 0 x d next)))
 :hints (("Goal" :use ((:instance ts-qd-the-fitted-request-initializes-the-restoring-divider (env (ts-row-edge-env rst rx prior)))
         (:instance ts-qn-initial-value-bits (x (svex-eval (ts-div-source :a) (ts-row-edge-env rst rx prior)))
                                              (d (svex-eval (ts-div-source :den) (ts-row-edge-env rst rx prior)))))
   :expand ((s14-div-digits 0 (ts-qn-input-magnitude (svex-eval (ts-div-source :a) (ts-row-edge-env rst rx prior)))
                        (svex-eval (ts-div-source :den) (ts-row-edge-env rst rx prior))))
   :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-qd-issued ts-qn-numerical-magnitude-form ts-qd-signed-bit
     ts-qn-known-equality ts-qn-signed-operand ts-rng-width-on-an-integer ts-draw-known-slice-is-loghead-of-logtail ts-qn-negate-a-word
     ts-qn-select-on-a-bit acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer
     bitp posp (:t loghead) (:t logext) (:e zp) (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-qn-every-digit-is-a-triple
 (equal (list (car (s14-div-digits i m d)) (cadr (s14-div-digits i m d)) (caddr (s14-div-digits i m d)))
        (s14-div-digits i m d))
 :hints (("Goal" :expand ((s14-div-digits i m d)) :in-theory (enable s14-div-push) :do-not-induct t))))
(local (defthmd ts-qn-magnitude-bits
 (implies (unsigned-byte-p 64 x) (unsigned-byte-p 64 (ts-qn-input-magnitude x)))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (d 0))) :in-theory (enable acl2::loghead-identity)
             :do-not-induct t))))
(defthmd ts-qn-all-preterminal-digits-fit-the-fitted-registers
 (let ((ds (s14-div-digits i (ts-qn-input-magnitude x) d)))
  (implies (and (natp i) (< i 64) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))
      (and (unsigned-byte-p 64 (car ds)) (unsigned-byte-p 63 (cadr ds)) (unsigned-byte-p 64 (caddr ds)))))
 :hints (("Goal" :use ((:instance s14-div-invariant-at-every-digit (m (ts-qn-input-magnitude x)))
                     ts-qn-magnitude-bits)
  :in-theory (e/d (s14-div-invariant s14-div-shift bitops::unsigned-byte-p-incr)
                  (s14-div-digits ts-qn-input-magnitude unsigned-byte-p loghead ash))
  :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-next-mathematical-digit
 (implies (natp i) (equal (s14-div-digits (1+ i) m d) (s14-div-push d (s14-div-digits i m d))))
 :hints (("Goal" :expand ((s14-div-digits (1+ i) m d)) :in-theory (disable s14-div-push s14-div-digits) :do-not-induct t)))

; Advance the mathematical invariant across the 63 nonterminal digit clocks.
(defun ts-qn-running-p (env)
 (and (equal (svex-eval (ts-control-cancel-form) env) 0)
      (equal (svex-eval (ts-slow-field nil :busy nil) env) 1)
      (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
(local (defthmd ts-qn-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(defthmd ts-qn-running-typed-state-selects-the-physical-digit
 (implies (and (ts-qn-running-p env) (ts-qn-known-inputs env))
   (and (equal (svex-eval (ts-qd-enable :tick) env) 1)
        (implies (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)
                 (equal (svex-eval (ts-qd-enable :final) env) 1))))
 :hints (("Goal" :in-theory (union-theories '(ts-qn-running-p ts-qn-known-inputs ts-qn-data-p ts-qn-words
    ts-qd-enable ts-qd-digit-enable ts-qn-known-equality m5d-vg-all ts-qn-eval-bitand
    ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
    ts-row-eval-of-integer unsigned-byte-p integer-range-p bitp (:e expt) (:e integerp) (:e natp)
    (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-the-progress-invariant-supplies-the-fitted-data-widths
 (implies (and (natp i) (< i 64) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d)
               (ts-qn-matches i x d env))
     (ts-qn-known-inputs env))
 :hints (("Goal" :use (ts-qn-all-preterminal-digits-fit-the-fitted-registers)
    :in-theory (union-theories '(ts-qn-matches ts-qn-known-inputs ts-qn-data-p ts-qn-input-sign
         bitp (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-a-running-nonterminal-clock-preserves-division-progress
 (let* ((env (ts-row-edge-env rst rx prior)) (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (natp i) (< i 63) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d)
                 (bitp rst) (bitp rx) (ts-qn-running-p env) (ts-qn-matches i x d env))
         (ts-qn-matches (1+ i) x d next)))
 :hints (("Goal" :use (
       (:instance ts-qn-the-progress-invariant-supplies-the-fitted-data-widths (env (ts-row-edge-env rst rx prior)))
       (:instance ts-qn-running-typed-state-selects-the-physical-digit (env (ts-row-edge-env rst rx prior)))
       ts-qn-projected-hardware-words-equal-one-mathematical-division-step
       (:instance ts-qn-one-qualified-clock-preserves-the-division-parameters (field :sign))
       (:instance ts-qn-one-qualified-clock-preserves-the-division-parameters (field :divisor))
       (:instance ts-qn-one-qualified-clock-preserves-the-division-parameters (field :zero))
       (:instance ts-qn-all-preterminal-digits-fit-the-fitted-registers (i (1+ i)))
       (:instance ts-qn-next-mathematical-digit (m (ts-qn-input-magnitude x)))
       (:instance ts-qn-every-digit-is-a-triple (i (1+ i)) (m (ts-qn-input-magnitude x))))
     :in-theory (union-theories '(ts-qn-matches acl2::loghead-identity natp (:e member-equal) (:e integerp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-qn-running-pins-p (pins prior)
 (if (endp pins) t (and (bitp (caar pins)) (bitp (cadar pins))
           (ts-qn-running-p (ts-row-edge-env (caar pins) (cadar pins) prior))
           (ts-qn-running-pins-p (cdr pins) (ts-row-state-after prior (car pins))))))
(defun ts-qn-progress-induct (i pins prior)
 (if (endp pins) (list i prior) (ts-qn-progress-induct (1+ i) (cdr pins) (ts-row-state-after prior (car pins)))))
(local (defthmd ts-qn-positive-window-has-one-fewer-remaining-clock
 (implies (and (natp i) (consp pins) (equal (+ i (len pins)) 63))
    (and (< i 63) (natp (1+ i)) (equal (+ (1+ i) (len (cdr pins))) 63)))
 :hints (("Goal" :expand (len pins) :in-theory (enable natp) :do-not-induct t))))
(local (defthm ts-qn-start-of-an-empty-window-is-the-last-digit
 (implies (and (natp i) (not (consp pins)) (equal (+ i (len pins)) 63)) (equal i 63))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))
(local (defthmd ts-qn-one-pin-advances-the-division
 (let* ((env (ts-row-edge-env (car pin) (cadr pin) prior))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior pin))))
   (implies (and (natp i) (< i 63) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d)
                 (bitp (car pin)) (bitp (cadr pin)) (ts-qn-running-p env) (ts-qn-matches i x d env))
         (ts-qn-matches (1+ i) x d next)))
 :hints (("Goal" :use ((:instance ts-qn-a-running-nonterminal-clock-preserves-division-progress (rst (car pin)) (rx (cadr pin))))
      :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct
 (implies (and (natp i) (equal (+ i (len pins)) 63) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d)
           (ts-qn-running-pins-p pins prior)
           (ts-qn-matches i x d (ts-row-edge-env (caar (append pins future)) (cadar (append pins future)) prior)))
    (ts-qn-matches 63 x d (ts-row-edge-env (caar future) (cadar future) (ts-row-replay pins prior))))
 :hints (("Goal" :induct (ts-qn-progress-induct i pins prior)
      :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-qn-running-pins-p ts-row-replay binary-append endp
         car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use (ts-qn-start-of-an-empty-window-is-the-last-digit))
    ("Subgoal *1/2" :use (ts-qn-positive-window-has-one-fewer-remaining-clock (:instance ts-qn-one-pin-advances-the-division
           (pin (car pins)) (next-rst (caar (append (cdr pins) future))) (next-rx (cadar (append (cdr pins) future)))))
      :do-not '(preprocess) :do-not-induct t)))

; Round the final digit and select the fitted issue and retirement controls.
(defthmd ts-qn-digit-sixty-four-installs-the-exact-rounded-result
 (let* ((env (ts-row-edge-env rst rx prior))
        (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d)
        (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)
        (ts-qn-matches 63 x d env))
     (equal (svex-eval (ts-qd-answer nil) next) (s14-div-result-word x d))))
 :hints (("Goal" :use ((:instance ts-qn-the-progress-invariant-supplies-the-fitted-data-widths (i 63) (env (ts-row-edge-env rst rx prior)))
                (:instance ts-qn-running-typed-state-selects-the-physical-digit (env (ts-row-edge-env rst rx prior)))
                ts-qn-the-final-physical-clock-rounds-the-mathematical-quotient
                (:instance ts-qn-next-mathematical-digit (m (ts-qn-input-magnitude x)) (i 63)))
   :in-theory (union-theories '(ts-qn-matches ts-qn-signed-last s14-div-result-word ts-qn-input-magnitude
                ts-qn-input-sign car-cons cdr-cons (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-qn-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-qn-ordinary-clock-p (age env)
 (and (equal (svex-eval (ts-launch-observe :pc) env) 96)
      (equal (svex-eval (ts-launch-observe :age) env) age)
      (equal (svex-eval (ts-launch-observe :busy) env) 1)
      (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0)))
(defun ts-qn-request-p (env)
 (and (ts-qn-ordinary-clock-p 2 env) (equal (svex-eval (ts-slow-field nil :busy nil) env) 0)
      (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)))
(defun ts-qn-hold-p (env)
 (let ((age (svex-eval (ts-launch-observe :age) env)))
   (and (equal (svex-eval (ts-control-cancel-form) env) 0)
        (equal (svex-eval (ts-slow-field nil :busy nil) env) 0)
        (equal (svex-eval (ts-slow-field nil :valid nil) env) 1)
        (unsigned-byte-p 7 age) (< 66 age) (< age 127))))
(defun ts-qn-retire-p (env)
 (and (ts-qn-ordinary-clock-p 127 env) (equal (svex-eval (ts-slow-field nil :valid nil) env) 1)
          (equal (svex-eval (ts-div-flag t nil) env) 0)))
(defthmd ts-qn-service-controls-select-issue-hold-and-writeback
 (let ((d (svex-eval (ts-div-source :den) env)) (x (svex-eval (ts-div-source :a) env))
       (result (svex-eval (ts-qd-answer nil) env)))
  (and (implies (and (ts-qn-request-p env) (unsigned-byte-p 64 x) (unsigned-byte-p 48 d))
                   (equal (svex-eval (ts-qd-enable :issue) env) 1))
       (implies (and (ts-qn-hold-p env) (unsigned-byte-p 64 result)) (equal (svex-eval (ts-qd-enable :held) env) 1))
       (implies (and (ts-qn-retire-p env) (unsigned-byte-p 64 result)) (equal (svex-eval (ts-qd-enable :store) env) 1))))
 :hints (("Goal" :in-theory (union-theories '(ts-qn-request-p ts-qn-hold-p ts-qn-retire-p ts-qn-ordinary-clock-p
     ts-qd-enable ts-qd-core-at ts-qd-issue-enable m5d-vg-all ts-qn-known-equality ts-qn-eval-bitand ts-qn-known-comparison
     ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true
     ts-product-clock-defined-operands-p acl2::unsigned-byte-p-forward ts-row-eval-of-integer (:e integerp) (:e natp)
     (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Preserve the installed answer until its scalar writeback.
(defun ts-qn-env (pin prior) (ts-row-edge-env (car pin) (cadr pin) prior))
(defun ts-qn-bits-p (pin) (and (bitp (car pin)) (bitp (cadr pin))))
(defun ts-qn-held-result (pin prior) (svex-eval (ts-qd-answer nil) (ts-qn-env pin prior)))
(defun ts-qn-held-pins-p (pins prior)
 (if (endp pins) t (and (ts-qn-bits-p (car pins)) (ts-qn-hold-p (ts-qn-env (car pins) prior))
       (ts-qn-held-pins-p (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-qn-the-clock-uses-the-first-two-pin-values
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(local (defthmd ts-qn-holding-the-result-preserves-its-word
 (implies (and (ts-qn-bits-p pin) (ts-qn-hold-p (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
     (equal (ts-qn-held-result next (ts-row-state-after prior pin)) (ts-qn-held-result pin prior)))
 :hints (("Goal" :use ((:instance ts-qn-observe-the-complete-answer-after-a-clock
              (rst (car pin)) (rx (cadr pin)) (next-rst (car next)) (next-rx (cadr next)))
       (:instance ts-qd-the-completed-answer-is-held-until-the-final-normalization-store (env (ts-qn-env pin prior)))
       (:instance ts-qn-service-controls-select-issue-hold-and-writeback (env (ts-qn-env pin prior))))
     :in-theory (union-theories '(ts-qn-held-result ts-qn-bits-p ts-qn-env ts-qn-the-clock-uses-the-first-two-pin-values)
                        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qn-every-clock-in-the-hold-window-preserves-the-answer
 (let ((initial (ts-qn-held-result (car (append pins (list next))) prior)))
  (implies (and (ts-qn-held-pins-p pins prior) (unsigned-byte-p 64 initial))
     (equal (ts-qn-held-result next (ts-row-replay pins prior)) initial)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
       :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-qn-held-pins-p binary-append endp
                    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-qn-holding-the-result-preserves-its-word (pin (car pins)) (next (car (append (cdr pins) (list next))))))
       :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-qn-the-retiring-clock-places-the-held-result-in-the-saturation-scalar
 (implies (and (ts-qn-bits-p pin) (ts-qn-retire-p (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior)))
 :hints (("Goal" :use ((:instance ts-qn-physical-register-after-a-clock (width 64) (name '("core" . "a_q"))
              (rst (car pin)) (rx (cadr pin)) (next-rst (car next)) (next-rx (cadr next)))
       (:instance ts-qd-the-completed-answer-is-held-until-the-final-normalization-store (env (ts-qn-env pin prior)))
       (:instance ts-qn-service-controls-select-issue-hold-and-writeback (env (ts-qn-env pin prior))))
     :in-theory (union-theories '(ts-qn-held-result ts-qn-bits-p ts-qn-env ts-norm-a ts-qn-the-clock-uses-the-first-two-pin-values
          (:e member-equal) (:e natp) (:e cons)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Compose operand capture, all 64 digits, retention and writeback.
(defun ts-qn-window-p (issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-qn-request-p (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-qn-retire-p (ts-qn-env store retiring)))))
(defthmd ts-qn-the-complete-division-window-writes-the-integer-model-result
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future after))))
    (implies (and (ts-qn-window-p issue digits terminal held store prior)
                  (unsigned-byte-p 64 x) (unsigned-byte-p 47 d) (posp d))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (
   (:instance ts-qn-service-controls-select-issue-hold-and-writeback (env (ts-qn-env issue prior)))
   (:instance ts-qn-request-establishes-the-mathematical-initial-state (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-qn-the-retiring-clock-places-the-held-result-in-the-saturation-scalar (pin store) (next future) (prior (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   (:instance ts-qn-result-is-a-physical-word (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior))))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (svex-eval (ts-div-source :a) (ts-qn-env issue prior))) (d (svex-eval (ts-div-source :den) (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-qn-window-p ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-qn-the-clock-uses-the-first-two-pin-values bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Express the result over one contiguous serial and reset pin history.
(defun ts-qn-window-pins (issue digits terminal held store)
 (cons issue (append digits (cons terminal (append held (list store))))))
(local (defthmd ts-qn-replay-of-appended-pins
 (equal (ts-row-replay (append a b) prior) (ts-row-replay b (ts-row-replay a prior)))
 :hints (("Goal" :induct (ts-row-replay a prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay binary-append endp car-cons cdr-cons
                  (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qn-replay-of-the-complete-window
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-qn-replay-of-appended-pins endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-qn-the-contiguous-fitted-pin-history-writes-the-reference-division
 (let* ((env (ts-qn-env issue prior)) (x (svex-eval (ts-div-source :a) env)) (d (svex-eval (ts-div-source :den) env))
        (pins (ts-qn-window-pins issue digits terminal held store)) (state (ts-row-replay pins prior))
        (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future state))))
  (implies (and (ts-qn-window-p issue digits terminal held store prior) (unsigned-byte-p 64 x) (unsigned-byte-p 47 d) (posp d))
       (and (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (ts-qn-the-complete-division-window-writes-the-integer-model-result)
    :in-theory (union-theories '(ts-qn-replay-of-the-complete-window) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
