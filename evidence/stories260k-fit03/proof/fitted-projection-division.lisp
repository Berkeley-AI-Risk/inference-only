; Prove ties-to-even division and clipping at both attention and feed-forward output projections.
(in-package "SV")
(include-book "fitted-projection-clear-and-clip" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check each fitted divider input and the wire that retires the quotient.
(defun ts-pd-numerator () (s14-public-limit-term 64 (svex-call 'signx (list 40 (ts-add-out nil)))))
(defun ts-pd-issued (field)
 (case field (:divisor 512) (:shift (ts-qd-mag (ts-pd-numerator))) (:sign (ts-qd-signed-bit (ts-pd-numerator))) (otherwise 0)))
(defun ts-pd-issue-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 2) (if (equal pc 55) (ts-head-clock-sized 48 (ts-rms-ss t nil)) 1) (m5d-vg-test '=== (ts-slow-field nil :busy nil) 0)
      (m5d-vg-test '=== (ts-slow-field nil :valid nil) 0) (ts-head-clock-sized 40 (ts-add-out nil)))))
(defun ts-pd-checked-field (pc field actual)
 (ts-qd-selected (ts-pd-issue-guard pc) (if actual (ts-qd-reg field t) (ts-pd-issued field))))
(defun ts-pd-store-guard ()
 (m5d-vg-all (list (ts-gm-clock '(55 86) 127) (m5d-vg-test '=== (ts-slow-field nil :valid nil) 1)
          (m5d-vg-test '=== (ts-div-flag t nil) 0) (ts-head-clock-sized 64 (ts-qd-answer nil)))))
(defun ts-pd-store-form (actual) (ts-qd-selected (ts-pd-store-guard) (ts-qd-side :store nil actual)))
(ts-factor-compare (ts-pd-checked-field 55 :divisor t) (ts-pd-checked-field 55 :divisor nil) ts-pd-issue-55-divisor)
(ts-factor-compare (ts-pd-checked-field 55 :zero t) (ts-pd-checked-field 55 :zero nil) ts-pd-issue-55-zero)
(ts-factor-compare (ts-pd-checked-field 55 :sign t) (ts-pd-checked-field 55 :sign nil) ts-pd-issue-55-sign)
(ts-factor-compare (ts-pd-checked-field 55 :shift t) (ts-pd-checked-field 55 :shift nil) ts-pd-issue-55-shift)
(ts-factor-compare (ts-pd-checked-field 55 :q t) (ts-pd-checked-field 55 :q nil) ts-pd-issue-55-q)
(ts-factor-compare (ts-pd-checked-field 55 :remainder t) (ts-pd-checked-field 55 :remainder nil) ts-pd-issue-55-remainder)
(ts-factor-compare (ts-pd-checked-field 86 :divisor t) (ts-pd-checked-field 86 :divisor nil) ts-pd-issue-86-divisor)
(ts-factor-compare (ts-pd-checked-field 86 :zero t) (ts-pd-checked-field 86 :zero nil) ts-pd-issue-86-zero)
(ts-factor-compare (ts-pd-checked-field 86 :sign t) (ts-pd-checked-field 86 :sign nil) ts-pd-issue-86-sign)
(ts-factor-compare (ts-pd-checked-field 86 :shift t) (ts-pd-checked-field 86 :shift nil) ts-pd-issue-86-shift)
(ts-factor-compare (ts-pd-checked-field 86 :q t) (ts-pd-checked-field 86 :q nil) ts-pd-issue-86-q)
(ts-factor-compare (ts-pd-checked-field 86 :remainder t) (ts-pd-checked-field 86 :remainder nil) ts-pd-issue-86-remainder)
(ts-factor-compare (ts-pd-store-form t) (ts-pd-store-form nil) ts-pd-retiring-writes-the-divider-answer)
(defun ts-pd-request-p (pc env)
 (and (member-equal pc '(55 86)) (ts-factor-clock-p pc 2 env)
  (equal (svex-eval (ts-slow-field nil :busy nil) env) 0) (equal (svex-eval (ts-slow-field nil :valid nil) env) 0)
  (implies (equal pc 55) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))))
(defun ts-pd-retire-p (pc env)
 (and (member-equal pc '(55 86)) (ts-factor-clock-p pc 127 env)
      (equal (svex-eval (ts-slow-field nil :valid nil) env) 1) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(local (defthmd ts-pd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-pd-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-pd-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-pd-known-equality ts-pd-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-pd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-pd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-pd-known-equality m5d-vg-all ts-pd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-pd-reached-projection-request-selects-the-divider
 (implies (and (ts-pd-request-p pc env) (unsigned-byte-p 40 (svex-eval (ts-add-out nil) env)))
   (equal (svex-eval (ts-pd-issue-guard pc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-pd-request-p ts-pd-issue-guard ts-pd-cursor-value ts-pd-known-equality ts-pd-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons
   (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pd-reached-projection-store-selects-the-quotient
 (implies (and (ts-pd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env))) (equal (svex-eval (ts-pd-store-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-pd-retire-p ts-pd-store-guard ts-gm-clock ts-factor-clock-p ts-pd-sites-equality ts-pd-eval-bitand
   ts-pd-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons
   (:e integer-listp) (:e member-equal) (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-pd-all-six-field-checks
 (implies (and (member-equal pc '(55 86)) (member-equal field '(:divisor :shift :q :remainder :sign :zero)))
  (equal (svex-eval (ts-pd-checked-field pc field t) env) (svex-eval (ts-pd-checked-field pc field nil) env)))
 :hints (("Goal" :use (ts-pd-issue-55-divisor ts-pd-issue-55-zero ts-pd-issue-55-sign ts-pd-issue-55-shift ts-pd-issue-55-q ts-pd-issue-55-remainder ts-pd-issue-86-divisor ts-pd-issue-86-zero ts-pd-issue-86-sign ts-pd-issue-86-shift ts-pd-issue-86-q ts-pd-issue-86-remainder)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-pd-both-projection-divisions-initialize-each-physical-divider-register
 (implies (and (ts-pd-request-p pc env) (member-equal field '(:divisor :shift :q :remainder :sign :zero))
     (unsigned-byte-p 40 (svex-eval (ts-add-out nil) env)))
  (equal (svex-eval (ts-qd-reg field t) env) (svex-eval (ts-pd-issued field) env)))
 :hints (("Goal" :use (ts-pd-reached-projection-request-selects-the-divider ts-pd-all-six-field-checks
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-pd-issue-guard pc)) (rhs (ts-qd-reg field t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-pd-issue-guard pc)) (rhs (ts-pd-issued field))))
   :in-theory (union-theories '(ts-pd-request-p ts-pd-checked-field ts-qd-selected) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-pd-both-projection-divisions-store-the-completed-answer
 (implies (and (ts-pd-retire-p pc env) (unsigned-byte-p 64 (svex-eval (ts-qd-answer nil) env)))
    (equal (svex-eval (ts-norm-a "a_q" t) env) (svex-eval (ts-qd-answer nil) env)))
 :hints (("Goal" :use (ts-pd-reached-projection-store-selects-the-quotient ts-pd-retiring-writes-the-divider-answer
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pd-store-guard)) (rhs (ts-norm-a "a_q" t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-pd-store-guard)) (rhs (ts-qd-answer nil))))
     :in-theory (union-theories '(ts-pd-store-form ts-qd-side ts-qd-selected (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

; Start the restoring-division induction on the signed 40-bit projection word.
(local (defthmd ts-pd-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env)))
   (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-pd-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-pd-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-pd-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-pd-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-pd-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-pd-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-pd-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-pd-input-word (raw) (loghead 64 (logext 40 raw)))
(local (defthmd ts-pd-input-is-defined
 (unsigned-byte-p 64 (ts-pd-input-word raw))
 :hints (("Goal" :in-theory (enable ts-pd-input-word)))))
(local (defthmd ts-pd-numerator-is-the-signed-projection
 (implies (unsigned-byte-p 40 (svex-eval (ts-add-out nil) env))
     (equal (svex-eval (ts-pd-numerator) env) (ts-pd-input-word (svex-eval (ts-add-out nil) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-pd-numerator ts-pd-input-word ts-pd-numeric-sign ts-rng-width-on-an-integer
     acl2::unsigned-byte-p-forward (:t logext) (:e natp) (:e posp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-pd-both-projection-requests-establish-the-signed-division-initial-state
 (let* ((env (ts-row-edge-env rst rx prior)) (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (raw (svex-eval (ts-add-out nil) env)) (x (ts-pd-input-word raw)))
  (implies (and (bitp rst) (bitp rx) (ts-pd-request-p pc env) (unsigned-byte-p 40 raw)) (ts-qn-matches 0 x 512 next)))
 :hints (("Goal" :use (
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :divisor) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :zero) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :sign) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :shift) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :q) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-pd-both-projection-divisions-initialize-each-physical-divider-register (field :remainder) (env (ts-row-edge-env rst rx prior)))
 (:instance ts-qn-initial-value-bits (x (ts-pd-input-word (svex-eval (ts-add-out nil) (ts-row-edge-env rst rx prior)))) (d 512))
 (:instance ts-pd-input-is-defined (raw (svex-eval (ts-add-out nil) (ts-row-edge-env rst rx prior)))))
 :expand ((:free (m) (s14-div-digits 0 m 512)))
 :in-theory (union-theories '(ts-qn-matches ts-qn-words ts-qn-observe-divider-field-after-a-clock ts-pd-issued ts-pd-numerical-magnitude-form
    ts-pd-numerator-is-the-signed-projection ts-qd-signed-bit ts-rng-width-on-an-integer ts-draw-known-slice-is-loghead-of-logtail
    acl2::unsigned-byte-p-forward acl2::loghead-identity ts-row-eval-of-integer bitp (:e loghead) (:e logext) (:e posp) (:e zp)
    (:e member-equal) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Follow all 64 digit clocks, hold, and retirement to the clipping register.
(local (defthmd ts-pd-normalize-pin
 (equal (ts-row-state-after prior (list (car pin) (cadr pin))) (ts-row-state-after prior pin))
 :hints (("Goal" :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd ts-pd-retirement-copies-the-exact-quotient-to-the-clipping-register
 (implies (and (ts-qn-bits-p pin) (ts-pd-retire-p pc (ts-qn-env pin prior)) (unsigned-byte-p 64 (ts-qn-held-result pin prior)))
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-row-state-after prior pin))) (ts-qn-held-result pin prior)))
 :hints (("Goal" :use ((:instance ts-qn-physical-register-after-a-clock (width 64) (name '("core" . "a_q"))
              (rst (car pin)) (rx (cadr pin)) (next-rst (car next)) (next-rx (cadr next)))
       (:instance ts-pd-both-projection-divisions-store-the-completed-answer (env (ts-qn-env pin prior))))
     :in-theory (union-theories '(ts-qn-held-result ts-qn-bits-p ts-qn-env ts-norm-a ts-pd-normalize-pin
          (:e member-equal) (:e natp) (:e cons)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-pd-result-is-a-physical-word
 (unsigned-byte-p 64 (s14-div-result-word x d))
 :hints (("Goal" :in-theory (e/d (s14-div-result-word acl2::rmq-div-rounded) (s14-div-digits unsigned-byte-p loghead))
      :do-not-induct t))))
(defun ts-pd-window-p (pc issue digits terminal held store prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (last-env (ts-qn-env terminal last)))
   (and (ts-qn-bits-p issue) (ts-pd-request-p pc (ts-qn-env issue prior))
        (equal (len digits) 63) (ts-qn-running-pins-p digits started)
        (ts-qn-bits-p terminal) (ts-qn-running-p last-env) (equal (svex-eval (ts-slow-field nil :iteration nil) last-env) 63)
        (ts-qn-held-pins-p held answered) (ts-qn-bits-p store) (ts-pd-retire-p pc (ts-qn-env store retiring)))))
(defthmd ts-pd-the-complete-projection-division-writes-the-trained-rounded-quotient
 (let* ((env (ts-qn-env issue prior)) (raw (svex-eval (ts-add-out nil) env)) (x (ts-pd-input-word raw)) (d 512)
        (issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered))
        (after (ts-row-state-after retiring store)) (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env future after))))
    (implies (and (ts-pd-window-p pc issue digits terminal held store prior)
                  (unsigned-byte-p 40 raw))
       (and (equal word (s14-div-result-word x d)) (unsigned-byte-p 64 word)
            (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))))
 :hints (("Goal" :use (
   (:instance ts-pd-input-is-defined (raw (svex-eval (ts-add-out nil) (ts-qn-env issue prior))))
   (:instance ts-pd-both-projection-requests-establish-the-signed-division-initial-state (rst (car issue)) (rx (cadr issue)) (next-rst (car (car (append digits (list terminal))))) (next-rx (cadr (car (append digits (list terminal))))))
   (:instance ts-qn-every-prefix-of-the-first-sixty-three-digits-is-correct (i 0) (x (ts-pd-input-word (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))) (d 512)
          (pins digits) (future (list terminal)) (prior (ts-row-state-after prior issue)))
   (:instance ts-qn-digit-sixty-four-installs-the-exact-rounded-result (x (ts-pd-input-word (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))) (d 512)
           (prior (ts-row-replay digits (ts-row-state-after prior issue))) (rst (car terminal)) (rx (cadr terminal)) (next-rst (car (car (append held (list store))))) (next-rx (cadr (car (append held (list store))))))
   (:instance ts-qn-every-clock-in-the-hold-window-preserves-the-answer (prior (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal)) (pins held) (next store))
   (:instance ts-pd-retirement-copies-the-exact-quotient-to-the-clipping-register (pin store) (next future) (prior (ts-row-replay held (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))))
   (:instance ts-pd-result-is-a-physical-word (x (ts-pd-input-word (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))) (d 512))
   (:instance s14-divider-64-digits-equal-the-pilot-reference (x (ts-pd-input-word (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))) (d 512)))
   :in-theory (union-theories '(ts-pd-window-p ts-qn-env ts-qn-bits-p ts-qn-held-result
          ts-pd-normalize-pin bitops::unsigned-byte-p-incr
          acl2::unicity-of-0 fix (:t len) acl2::unsigned-byte-p-forward
          car-cons cdr-cons (:e unsigned-byte-p) (:e posp) (:e natp) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))



; Compare the physical output write with the trained program arithmetic.
(local (defthmd ts-pd-replay-finishes-at-retirement
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-pd-zero-index-environment
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-pd-original-signed-value
 (equal (logext 64 (ts-pd-input-word raw)) (logext 40 raw)) :rule-classes nil))
(defun ts-pd-model-scale (raw)
 (acl2::s14-m1-op :div (logext 40 raw) 512 0))
(defun ts-pd-model-clip (val) (acl2::s14-m1-op :sat val 0 0))
(local (defthmd ts-pd-scale-is-the-executable-operation
 (equal (acl2::tp-value :div (list (list :immediate (logext 64 (ts-pd-input-word raw))) (list :immediate 512))) (ts-pd-model-scale raw))
 :hints (("Goal" :use ts-pd-original-signed-value
       :in-theory (e/d (ts-pd-model-scale acl2::s14-m1-op acl2::tp-value) (ts-pd-input-word logext round)) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-pd-clipping-representable
 (let ((v (ts-pd-model-clip (logext 64 word))))
  (and (equal (logext 16 (ts-norm-reference-word word)) v)
       (equal (logext 40 (loghead 40 v)) v))) :rule-classes nil))
(defthmd ts-pd-complete-division-and-saturation-write-the-trained-projection-result
 (let* ((raw (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))
        (before (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior))
        (after (ts-mp-state-at 8 clips before)) (result (ts-pd-model-clip (ts-pd-model-scale raw))))
  (implies (and (member-equal pc '(55 86)) (ts-pd-window-p pc issue digits terminal held store prior)
      (ts-ps-window-p 8 (1+ pc) row clips before) (unsigned-byte-p 40 raw) (unsigned-byte-p 6 probe))
    (and (equal (ts-addr-projection-word probe after)
           (if (equal probe row) (loghead 40 result) (ts-addr-projection-word probe before)))
         (implies (equal probe row) (equal (logext 40 (ts-addr-projection-word probe after)) result)))))
 :hints (("Goal" :use ((:instance ts-pd-the-complete-projection-division-writes-the-trained-rounded-quotient (future (nth 0 clips)))
       (:instance ts-ps-both-projections-clear-or-clip-the-addressed-word-and-preserve-all-other-rows
          (pc (1+ pc)) (pins clips) (prior (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior)))
       (:instance ts-pd-clipping-representable
         (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env (nth 0 clips) (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior)))))
       (:instance ts-pd-scale-is-the-executable-operation (raw (svex-eval (ts-add-out nil) (ts-qn-env issue prior)))))
   :in-theory (union-theories '(ts-pd-replay-finishes-at-retirement ts-pd-zero-index-environment ts-ps-reference ts-ps-clip-p
                   member-equal car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
