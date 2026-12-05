; Connect Q, K, V, W1 and W3 matrix instructions to their original coefficient, normalized RAM and accumulator.
(in-package "SV")
(include-book "fitted-swiglu-layer-execution" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-fu-norm-readers* '(11 15 19 68 72 99))
(defun ts-fu-guard (age)
 (m5d-vg-all (list (ts-gm-clock *ts-fu-norm-readers* age) (ts-head-clock-sized 6 (ts-launch-observe :column)))))
(defun ts-fu-normal-base () (svex-call 'concat (list 4 0 (s14-public-limit-term 6 (ts-launch-observe :column)))))
(defun ts-fu-port (age address actual)
 (ts-qd-selected (ts-fu-guard age)
   (if address (if actual (ts-head-activation-read-base) (ts-fu-normal-base))
       (if actual (ts-head-activation-read-enable) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-fu-port 0 t t) (ts-fu-port 0 t nil) ts-fu-read-column)
(ts-factor-compare (ts-fu-port 0 nil t) (ts-fu-port 0 nil nil) ts-fu-enable)
(ts-factor-compare (ts-fu-port 1 nil t) (ts-fu-port 1 nil nil) ts-fu-hold)
(defun ts-fu-clock-p (pc age col env)
 (and (member-equal pc *ts-fu-norm-readers*) (ts-factor-clock-p pc age env)
   (unsigned-byte-p 6 col) (equal (svex-eval (ts-launch-observe :column) env) col)))
(local (defthmd ts-fu-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fu-guard-is-true
 (implies (and (ts-fu-clock-p pc age col env) (member-equal age '(0 1)))
    (equal (svex-eval (ts-fu-guard age) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs *ts-fu-norm-readers*)))
   :in-theory (union-theories '(ts-fu-clock-p ts-fu-guard ts-product-clock-defined-size-makes-the-test-true ts-fu-eval-bitand
       m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e natp) (:e integer-listp) (:e integerp)
       (:e 4vec-bitand) (:e equal) (:e endp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fu-limit
 (implies (and (natp width) (unsigned-byte-p width (svex-eval form env)))
    (equal (svex-eval (s14-public-limit-term width form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-fu-base
 (implies (unsigned-byte-p 6 (svex-eval (ts-launch-observe :column) env))
    (equal (svex-eval (ts-fu-normal-base) env) (* 16 (svex-eval (ts-launch-observe :column) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-launch-observe :column) env))))
    :in-theory (union-theories '(ts-fu-normal-base ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-fu-limit (:e natp) (:e integerp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fu-six-trained-projections-read-the-addressed-normalized-input-then-hold-it
 (implies (and (ts-fu-clock-p pc age col env) (member-equal age '(0 1)))
    (and (equal (svex-eval (ts-head-activation-read-enable) env) (if (equal age 0) 1 0))
       (implies (equal age 0) (equal (svex-eval (ts-head-activation-read-base) env) (* 16 col)))))
 :hints (("Goal" :use (ts-fu-enable ts-fu-read-column ts-fu-hold ts-fu-guard-is-true
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fu-guard age)) (rhs (ts-head-activation-read-enable)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fu-guard age)) (rhs (ts-head-activation-read-base)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fu-guard age)) (rhs (ts-fu-normal-base)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fu-guard age)) (rhs 1))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-fu-guard age)) (rhs 0)))
    :cases ((equal age 0)) :in-theory (union-theories '(ts-fu-clock-p ts-fu-port ts-qd-selected ts-row-eval-of-integer ts-fu-base
       member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e integerp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fu-read-data
 (implies (ts-fu-clock-p pc 0 col env)
    (equal (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0)
       (4vec-part-select (* 16 col) 16 (svex-eval (ts-head-activation-current-register "ram_MEM") env))))
  :hints (("Goal"
           :use ((:instance ts-fu-six-trained-projections-read-the-addressed-normalized-input-then-hold-it (age 0))
                 (:instance ts-head-activation-concat-of-low-six-is-16-times-column)
                 (:instance ts-head-activation-read-ignores-padding-at-a-valid-column
                            (col col)
                            (word (svex-eval (ts-head-activation-current-register "ram_MEM") env)))
                 (:instance ts-row-read-lanes-form-selected-slice
                            (n 16) (bit 0) (base (ts-head-activation-read-base))
                            (en (ts-head-activation-read-enable))
                            (raw (ts-head-activation-framed-ram))
                            (q (ts-head-activation-current-register "bp_reg_sync"))))
           :in-theory (union-theories '(ts-fu-clock-p ts-head-activation-low-expected
                      ts-head-activation-framed-ram ts-row-eval-constant-width-concat
                      svex-eval-of-quoted ts-row-eval-of-integer (:e svex-eval) (:e svex-quote->val) (:e svex-kind) (:e natp) natp fix
                      acl2::unicity-of-0 acl2::commutativity-of-+
                      (:e member-equal) (:e equal) (:e bitp) (:e unsigned-byte-p)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fu-hold-data
 (implies (ts-fu-clock-p pc 1 col env)
    (equal (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0) (svex-eval (ts-head-arithmetic-field :norm) env)))
  :hints (("Goal"
           :use ((:instance ts-fu-six-trained-projections-read-the-addressed-normalized-input-then-hold-it (age 1))
                 ts-head-activation-fitted-multiplier-contact-is-the-ram-output
                 (:instance ts-head-activation-disabled-lanes-hold-without-address
                            (n 16) (bit 0) (base (ts-head-activation-read-base))
                            (en (ts-head-activation-read-enable))
                            (raw (ts-head-activation-framed-ram))
                            (q (ts-head-activation-current-register "bp_reg_sync"))))
           :in-theory (union-theories '(ts-head-activation-low-expected ts-head-activation-framed-ram
                      ts-head-activation-output-form s14-public-limit-term ts-row-eval-constant-width-concat
                      ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen
                      (:e member-equal) (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fu-one-clock
 (let ((env (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior)))
 (implies (and (ts-qn-bits-p p) (member-equal age '(0 1)) (ts-fu-clock-p pc age col env))
     (equal (svex-eval (ts-head-arithmetic-field :norm) after)
       (if (equal age 0) (ts-head-activation-column-word col prior) (svex-eval (ts-head-arithmetic-field :norm) env)))))
 :hints (("Goal" :use ((:instance ts-head-activation-output-after-clock-is-the-fitted-low-update
            (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
         (:instance ts-fu-read-data (env (ts-qn-env p prior))) (:instance ts-fu-hold-data (env (ts-qn-env p prior)))
         (:instance ts-head-activation-register-is-observed-from-the-physical-state (name "ram_MEM") (rst (car p)) (rx (cadr p))))
    :cases ((equal age 0)) :in-theory (union-theories '(ts-head-activation-column-word ts-qn-env ts-qn-bits-p
      ts-factor-rising-env ts-row-state-after car-cons cdr-cons member-equal (:e car) (:e cdr) (:e consp) (:e equal)
      (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fu-the-original-normalized-column-reaches-the-multiplier-in-six-trained-projections
 (let* ((hold (ts-row-state-after prior p)) (issue (ts-factor-rising-env q r hold)))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
      (ts-fu-clock-p pc 0 col (ts-qn-env p prior)) (ts-fu-clock-p pc 1 col (ts-qn-env q hold)))
    (equal (svex-eval (ts-mw-activation pc) issue) (ts-head-activation-column-word col prior))))
 :hints (("Goal" :use ((:instance ts-fu-one-clock (age 0)) (:instance ts-fu-one-clock (age 1) (p q) (q r) (prior (ts-row-state-after prior p))))
   :in-theory (union-theories '(ts-fu-clock-p ts-factor-rising-env ts-mw-activation member-equal car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-fu-domain-p (pc ell row col)
 (and (member-equal pc '(11 15 19 68 72)) (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 6 col)
   (unsigned-byte-p (ts-fr-width (ts-fr-weight-bank pc)) row) (implies (member-equal pc '(68 72)) (< row 172))))
(defun ts-fu-coordinate-p (pc ell row col pins prior)
 (let ((read (ts-mp-env-at 0 pins prior)) (hold (ts-mp-env-at 1 pins prior)))
  (and (ts-fu-domain-p pc ell row col) (ts-qn-bits-p (nth 0 pins)) (ts-qn-bits-p (nth 1 pins))
       (ts-factor-clock-p pc 0 read) (ts-factor-clock-p pc 1 hold)
       (equal (svex-eval (ts-launch-observe :layer) read) ell)
       (equal (svex-eval (ts-gain-row) read) row) (equal (svex-eval (ts-gain-row) hold) row)
       (equal (svex-eval (ts-launch-observe :column) read) col) (equal (svex-eval (ts-launch-observe :column) hold) col))))
(local (defthmd ts-fu-indexed-clocks
 (and (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
      (equal (ts-mp-env-at 1 pins prior) (ts-factor-rising-env (nth 0 pins) (nth 1 pins) prior))
      (equal (ts-mp-env-at 2 pins prior) (ts-factor-rising-env (nth 1 pins) (nth 2 pins) (ts-row-state-after prior (nth 0 pins)))))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at ts-mp-state-at ts-factor-rising-env (:e zp) (:e binary-+) (:e equal))
      (theory 'minimal-theory))))))
(local (defthmd ts-fu-tensor-address-is-legal
 (implies (ts-fu-domain-p pc ell row col)
    (acl2::s14-model-index-p (list :rom (ts-wr-role pc) ell row col) acl2::*s14-learned-dimensions*))
 :hints (("Goal" :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 68))
    :in-theory (enable ts-fu-domain-p acl2::s14-model-index-p ts-fr-width ts-fr-weight-bank ts-wr-role member-equal unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-fu-three-physical-reads
 (let ((read (ts-mp-env-at 0 pins prior)) (hold (ts-mp-env-at 1 pins prior)))
  (implies (ts-fu-coordinate-p pc ell row col pins prior)
    (and (member-equal pc *ts-mw-sites*) (member-equal pc '(11 15 19 54 68 72 85))
      (ts-wr-coordinates-p pc read) (equal (ts-wb-tensor-address pc read) (list :rom (ts-wr-role pc) ell row col))
      (acl2::s14-model-index-p (list :rom (ts-wr-role pc) ell row col) acl2::*s14-learned-dimensions*)
      (ts-fu-clock-p pc 0 col read) (ts-fu-clock-p pc 1 col hold)
      (ts-fr-read-p pc (ts-fr-weight-bank pc) row (nth 0 pins) (nth 1 pins) prior))))
 :hints (("Goal" :use (ts-fu-tensor-address-is-legal)
    :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 68))
    :in-theory (union-theories '(ts-fu-coordinate-p ts-fu-domain-p ts-fu-clock-p ts-fr-read-p ts-fr-clock-p ts-wb-tensor-address
       ts-wr-coordinates-p ts-fu-indexed-clocks ts-factor-rising-env member-equal car-cons cdr-cons
       (:e ts-fr-width) (:e ts-fr-weight-bank) (:e ts-fr-readers) (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fu-the-five-layer-projections-fetch-their-trained-weight-normalized-input-and-old-accumulator
 (let ((issue (ts-mp-env-at 2 pins prior)))
  (implies (ts-fu-coordinate-p pc ell row col pins prior)
    (and (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
       (equal (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
         (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape))
       (equal (svex-eval (ts-mw-activation pc) issue) (ts-head-activation-column-word col prior))
       (equal (svex-eval (ts-mw-accumulator-input pc) issue) (ts-fr-word (ts-fr-weight-bank pc) row prior)))))
 :hints (("Goal" :use (ts-fu-three-physical-reads
      (:instance ts-wb-all-eight-weighted-instructions-deliver-the-original-tensor-coefficient-at-issue (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins)))
      (:instance ts-fu-the-original-normalized-column-reaches-the-multiplier-in-six-trained-projections (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins)))
      (:instance ts-fr-all-seven-trained-projection-macs-fetch-the-original-accumulator (read (nth 0 pins)) (hold (nth 1 pins)) (next (nth 2 pins))))
   :in-theory (union-theories '(ts-fu-coordinate-p ts-fu-indexed-clocks ts-factor-rising-env) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-fu-the-five-matrix-instructions-send-the-trained-dot-product-step-to-the-write-bus
 (let ((acc (ts-fr-word (ts-fr-weight-bank pc) row prior)) (x (ts-head-activation-column-word col prior))
       (w (acl2::tp-read (list :rom (ts-wr-role pc) ell row col) ram (acl2::stories260k-fixed-rom) tape)))
 (implies (and (ts-fu-coordinate-p pc ell row col pins prior) (ts-ssm-window-p 8 pc pins prior)
               (unsigned-byte-p 40 acc) (unsigned-byte-p 16 x))
    (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior))
           (loghead 40 (+ acc (* w (logext 16 x)))))))
 :hints (("Goal" :use (ts-fu-the-five-layer-projections-fetch-their-trained-weight-normalized-input-and-old-accumulator
       ts-fu-three-physical-reads ts-mw-all-eight-instructions-route-the-signed-dot-product-step-to-the-store-bus)
    :in-theory (union-theories '(ts-fu-coordinate-p ts-fu-domain-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
