(in-package "SV")
(include-book "fitted-mass-scan-reference-total"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Bind the fitted draw arithmetic and both controller phases.

(defun ts-draw-register-form (name)
  (s14-public-limit-term 64 (svex-var (s14-public-register-key (cons "sampler" name)))))

(defun ts-draw-next-register-form (name)
  (s14-public-limit-term 64 (ts-row-fitted-state-form (cons "sampler" name))))

(defun ts-draw-state-low () (ts-draw-register-form "state_lo"))
(defun ts-draw-state-high () (ts-draw-register-form "state_hi"))
(defun ts-draw-next-state-low () (ts-draw-next-register-form "state_lo"))
(defun ts-draw-next-state-high () (ts-draw-next-register-form "state_hi"))
(defun ts-draw-sum-word () (ts-draw-register-form "sum_words"))
(defun ts-draw-next-sum-word () (ts-draw-next-register-form "sum_words"))
(defun ts-draw-next-draw-word () (ts-draw-next-register-form "draw_bits"))

(defun ts-draw-reference-sum-word ()
  (s14-public-limit-term 64 (svex-call '+ (list (ts-draw-state-low) (ts-draw-state-high)))))

(defun ts-draw-rotate-word (form)
  (svex-call 'concat (list 17 (svex-call 'partsel (list 47 17 form))
                             (svex-call 'partsel (list 0 47 form)))))

(defun ts-draw-reference-draw-word ()
  (s14-public-limit-term 64 (svex-call '+ (list (ts-draw-rotate-word (ts-draw-sum-word))
                                                    (ts-draw-state-low)))))

(defun ts-draw-if-both-defined (a b form)
  (let ((ok (svex-call 'bitand (list (ts-head-clock-sized 64 a) (ts-head-clock-sized 64 b)))))
    (svex-call '?* (list ok form 0))))

(defun ts-draw-guarded-next-sum ()
  (ts-draw-if-both-defined (ts-draw-state-low) (ts-draw-state-high) (ts-draw-next-sum-word)))

(defun ts-draw-guarded-reference-sum ()
  (ts-draw-if-both-defined (ts-draw-state-low) (ts-draw-state-high) (ts-draw-reference-sum-word)))

(defun ts-draw-guarded-next-draw ()
  (ts-draw-if-both-defined (ts-draw-state-low) (ts-draw-sum-word) (ts-draw-next-draw-word)))

(defun ts-draw-guarded-reference-draw ()
  (ts-draw-if-both-defined (ts-draw-state-low) (ts-draw-sum-word) (ts-draw-reference-draw-word)))

(ts-control-check 5 t (ts-control-next-phase-form) 6 ts-draw-sum-phase-advances-to-rotation)
(ts-control-check 6 t (ts-control-next-phase-form) 7 ts-draw-rotation-advances-to-product)
(ts-control-check 5 t (ts-row-fitted-state-form "core_busy") 0 ts-draw-sum-keeps-the-core-idle)
(ts-control-check 5 t (ts-draw-next-state-low) (ts-draw-state-low) ts-draw-sum-holds-the-low-state-word)
(ts-control-check 5 t (ts-draw-next-state-high) (ts-draw-state-high) ts-draw-sum-holds-the-high-state-word)
(ts-control-check 5 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-draw-sum-holds-the-total)
(ts-control-check 6 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-draw-rotation-holds-the-total)

(ts-control-check 5 t (ts-draw-guarded-next-sum) (ts-draw-guarded-reference-sum)
                  ts-draw-sum-register-captures-the-state-sum)
(ts-control-check 6 t (ts-draw-guarded-next-draw) (ts-draw-guarded-reference-draw)
                  ts-draw-rotation-register-captures-the-random-word)

; Interpret the fitted operations as reference 64-bit addition and rotation.

(defthmd ts-draw-known-words-select-the-guarded-form
  (implies (and (unsigned-byte-p 64 (svex-eval a env)) (unsigned-byte-p 64 (svex-eval b env)))
           (equal (svex-eval (ts-draw-if-both-defined a b form) env)
                  (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 64) (form a))
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 64) (form b))
                 (:instance ts-head-clock-eval-constant-test (form (s14-public-unsigned-check 64 a)) (n -1))
                 (:instance ts-head-clock-eval-constant-test (form (s14-public-unsigned-check 64 b)) (n -1))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (svex-call 'bitand (list (ts-head-clock-sized 64 a)
                                                            (ts-head-clock-sized 64 b))))))
           :in-theory (union-theories '(ts-draw-if-both-defined ts-head-clock-sized ts-head-clock-eval-boolean-and
                                        (:e member-equal) (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-known-sum-is-the-low-64-bits-of-addition
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (s14-public-limit-term 64 (svex-call '+ (list a b))) env)
                  (loghead 64 (+ (svex-eval a env) (svex-eval b env)))))
  :hints (("Goal"
           :use (ts-mass-scan-fitted-binary-addition-on-known-operands
                 (:instance ts-row-eval-constant-width-concat (width 64)
                            (low (svex-call '+ (list a b))) (high 0)))
           :in-theory (union-theories '(s14-public-limit-term ts-row-eval-of-integer
                                        2vec-p 2vec->val 2vec 4vec-concat 4vec-p 4vec->upper 4vec->lower 4vec
                                        ifix acl2::lifix bitops::logapp-of-j-0 (:type-prescription acl2::loghead-type)
                                        (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-known-slice-is-loghead-of-logtail
  (implies (and (natp from) (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'partsel (list from width form)) env)
                  (loghead width (logtail from (svex-eval form env)))))
  :hints (("Goal"
           :use ((:instance bitops::logtail-of-ash
                            (acl2::sh1 0) (acl2::sh2 from) (acl2::x (svex-eval form env))))
           :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval
                                        svex-apply 4veclist-fix 4veclist-nth-safe-of-cons ts-row-eval-of-integer
                                        4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 4vec-fix
                                        2vec-p 2vec->val 2vec 4vec 4vec-p 4vec->upper 4vec->lower
                                        ifix natp acl2::lifix car-cons cdr-cons bitops::ash-of-n-0 acl2::nfix-when-natp
                                        fix-of-number unicity-of-0 (:e ifix)
                                        (:e fnsym-fix) (:e consp) (:e zp) (:e integerp) (:e natp)
                                        (:e binary-+) (:e <) (:e equal)
                                        (:type-prescription acl2::loghead-type) (:type-prescription acl2::logtail-type))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-draw-integer-rotation-is-the-reference-rotation
  (implies (unsigned-byte-p 64 x)
           (equal (logapp 17 (loghead 17 (logtail 47 x)) (loghead 47 x))
                  (acl2::ts-rotl x 17)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable acl2::ts-rotl acl2::ts-u64))))

(defthmd ts-draw-fitted-rotation-is-the-reference-rotation
  (implies (unsigned-byte-p 64 (svex-eval form env))
           (equal (svex-eval (ts-draw-rotate-word form) env)
                  (acl2::ts-rotl (svex-eval form env) 17)))
  :hints (("Goal"
           :use ((:instance ts-draw-known-slice-is-loghead-of-logtail (from 47) (width 17))
                 (:instance ts-draw-known-slice-is-loghead-of-logtail (from 0) (width 47))
                 (:instance ts-row-eval-constant-width-concat (width 17)
                            (low (svex-call 'partsel (list 47 17 form)))
                            (high (svex-call 'partsel (list 0 47 form))))
                 (:instance ts-draw-integer-rotation-is-the-reference-rotation (x (svex-eval form env))))
           :in-theory (union-theories '(ts-draw-rotate-word 4vec-concat 4vec->lower 4vec->upper 4vec
                                        bitops::logtail-of-0-i 2vec 2vec-p 2vec->val ifix acl2::lifix
                                        unsigned-byte-p integer-range-p (:e expt)
                                        (:type-prescription acl2::loghead-type) (:type-prescription acl2::logapp-type)
                                        (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Connect the fitted control and arithmetic contacts to their next registers.

(ts-control-check 6 t (ts-row-fitted-state-form "core_busy") 0 ts-draw-rotation-keeps-the-core-idle)

(defthmd ts-draw-registers-are-not-static-inputs
  (implies (member-equal name '("state_lo" "state_hi" "sum_words" "draw_bits"))
           (not (svex-env-boundp (s14-public-register-key (cons "sampler" name))
                                 (caddr (ts-machine-tables)))))
  :hints (("Goal" :cases ((equal name "state_lo") (equal name "state_hi")
                          (equal name "sum_words") (equal name "draw_bits"))
           :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                        member-equal car-cons cdr-cons
                                        (:e car) (:e cdr) (:e svex-env-boundp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-register-form-observed-at-the-next-edge
  (implies (and (bitp rst) (bitp rx) (member-equal name '("state_lo" "state_hi" "sum_words" "draw_bits")))
           (equal (svex-eval (ts-draw-register-form name)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-draw-next-register-form name) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :cases ((equal name "state_lo") (equal name "state_hi")
                          (equal name "sum_words") (equal name "draw_bits"))
           :use (ts-draw-registers-are-not-static-inputs
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name (cons "sampler" name))))
           :in-theory (union-theories '(ts-draw-register-form ts-draw-next-register-form s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp)
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons
                                        (:e cons) (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-sum-next-word-is-the-reference-state-sum
  (let ((lo (svex-eval (ts-draw-state-low) env))
        (hi (svex-eval (ts-draw-state-high) env)))
    (implies (and (ts-control-live-phase-p 5 t env) (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
             (equal (svex-eval (ts-draw-next-sum-word) env) (loghead 64 (+ lo hi)))))
  :hints (("Goal"
           :use (ts-draw-sum-register-captures-the-state-sum
                 (:instance ts-draw-known-words-select-the-guarded-form (a (ts-draw-state-low)) (b (ts-draw-state-high))
                            (form (ts-draw-next-sum-word)))
                 (:instance ts-draw-known-words-select-the-guarded-form (a (ts-draw-state-low)) (b (ts-draw-state-high))
                            (form (ts-draw-reference-sum-word)))
                 (:instance ts-draw-known-sum-is-the-low-64-bits-of-addition (a (ts-draw-state-low)) (b (ts-draw-state-high))))
           :in-theory (union-theories '(ts-draw-guarded-next-sum ts-draw-guarded-reference-sum ts-draw-reference-sum-word
                                        unsigned-byte-p integer-range-p (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-rotation-next-word-is-the-reference-rotation-plus-low-state
  (let ((lo (svex-eval (ts-draw-state-low) env))
        (sum (svex-eval (ts-draw-sum-word) env)))
    (implies (and (ts-control-live-phase-p 6 t env) (unsigned-byte-p 64 lo) (unsigned-byte-p 64 sum))
             (equal (svex-eval (ts-draw-next-draw-word) env)
                    (loghead 64 (+ (acl2::ts-rotl sum 17) lo)))))
  :hints (("Goal"
           :use (ts-draw-rotation-register-captures-the-random-word
                 (:instance ts-draw-known-words-select-the-guarded-form (a (ts-draw-state-low)) (b (ts-draw-sum-word))
                            (form (ts-draw-next-draw-word)))
                 (:instance ts-draw-known-words-select-the-guarded-form (a (ts-draw-state-low)) (b (ts-draw-sum-word))
                            (form (ts-draw-reference-draw-word)))
                 (:instance ts-draw-known-sum-is-the-low-64-bits-of-addition
                            (a (ts-draw-rotate-word (ts-draw-sum-word))) (b (ts-draw-state-low)))
                 (:instance ts-draw-fitted-rotation-is-the-reference-rotation (form (ts-draw-sum-word))))
           :in-theory (union-theories '(ts-draw-guarded-next-draw ts-draw-guarded-reference-draw ts-draw-reference-draw-word
                                        unsigned-byte-p integer-range-p (:e integerp) (:e equal)
                                        (:type-prescription acl2::ts-rotl))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Follow the two fitted draw clocks from their actual state words.

(fgl::def-fgl-thm ts-draw-reference-u64-is-loghead
  (equal (acl2::ts-u64 x) (loghead 64 x))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable acl2::ts-u64))))

(fgl::def-fgl-thm ts-draw-reference-rotation-ignores-bits-above-64
  (equal (acl2::ts-rotl x 17) (acl2::ts-rotl (loghead 64 x) 17))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable acl2::ts-rotl acl2::ts-u64))))

(defthmd ts-draw-reference-word-uses-the-registered-sum-and-low-state
  (implies (and (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
           (equal (acl2::ts-draw (list lo hi))
                  (loghead 64 (+ (acl2::ts-rotl (loghead 64 (+ lo hi)) 17) lo))))
  :hints (("Goal"
           :use ((:instance ts-draw-reference-u64-is-loghead (x lo))
                 (:instance ts-draw-reference-u64-is-loghead (x hi))
                 (:instance ts-draw-reference-u64-is-loghead (x (+ lo hi)))
                 (:instance ts-draw-reference-u64-is-loghead
                            (x (+ (acl2::ts-rotl (loghead 64 (+ lo hi)) 17) lo)))
                 (:instance ts-draw-reference-rotation-ignores-bits-above-64 (x (+ lo hi)))
                 (:instance acl2::loghead-identity (acl2::size 64) (acl2::i lo))
                 (:instance acl2::loghead-identity (acl2::size 64) (acl2::i hi)))
           :in-theory (union-theories '(acl2::ts-draw car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (lo (svex-eval (ts-draw-state-low) env))
         (hi (svex-eval (ts-draw-state-high) env)))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 5 t env)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
             (and (equal (svex-eval (ts-control-phase-form) after) 6)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-draw-sum-word) after) (loghead 64 (+ lo hi)))
                  (equal (svex-eval (ts-draw-state-low) after) lo)
                  (equal (svex-eval (ts-mass-scan-total-form) after)
                         (svex-eval (ts-mass-scan-total-form) env)))))
  :hints (("Goal"
           :use (ts-control-next-phase-is-observed-at-the-next-clock ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-mass-scan-total-observed-after-the-edge
                 (:instance ts-draw-sum-phase-advances-to-rotation (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-sum-keeps-the-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-sum-holds-the-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-sum-next-word-is-the-reference-state-sum (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-sum-holds-the-low-state-word (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-register-form-observed-at-the-next-edge (name "sum_words"))
                 (:instance ts-draw-register-form-observed-at-the-next-edge (name "state_lo")))
           :in-theory (union-theories '(ts-draw-sum-word ts-draw-next-sum-word ts-draw-state-low ts-draw-next-state-low
                                        ts-row-eval-of-integer (:e member-equal) (:e consp) (:e 4vec-concat)
                                        (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-live-rotation-captures-the-draw-word-and-retains-the-total
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (lo (svex-eval (ts-draw-state-low) env))
         (sum (svex-eval (ts-draw-sum-word) env)))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 6 t env)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 sum))
             (and (equal (svex-eval (ts-control-phase-form) after) 7)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-draw-register-form "draw_bits") after)
                         (loghead 64 (+ (acl2::ts-rotl sum 17) lo)))
                  (equal (svex-eval (ts-mass-scan-total-form) after)
                         (svex-eval (ts-mass-scan-total-form) env)))))
  :hints (("Goal"
           :use (ts-control-next-phase-is-observed-at-the-next-clock ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-mass-scan-total-observed-after-the-edge
                 (:instance ts-draw-rotation-advances-to-product (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-rotation-keeps-the-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-rotation-holds-the-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-rotation-next-word-is-the-reference-rotation-plus-low-state (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-draw-register-form-observed-at-the-next-edge (name "draw_bits")))
           :in-theory (union-theories '(ts-draw-next-draw-word ts-row-eval-of-integer
                                        (:e member-equal) (:e consp) (:e 4vec-concat) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-two-fitted-edges-deliver-the-executable-reference-draw
  (let* ((first (ts-row-edge-env rst rx prior))
         (sum-state (ts-row-state-after prior (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (draw-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (after (ts-row-edge-env next-rst next-rx draw-state))
         (lo (svex-eval (ts-draw-state-low) first))
         (hi (svex-eval (ts-draw-state-high) first)))
    (implies (and (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (ts-control-live-phase-p 5 t first)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
             (and (equal (svex-eval (ts-control-phase-form) after) 7)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-draw-register-form "draw_bits") after)
                         (acl2::ts-draw (list lo hi)))
                  (equal (svex-eval (ts-mass-scan-total-form) after)
                         (svex-eval (ts-mass-scan-total-form) first)))))
  :hints (("Goal"
           :use ((:instance ts-draw-live-sum-captures-two-state-words-and-retains-the-low-word
                            (next-rst rotate-rst) (next-rx rotate-rx))
                 (:instance ts-draw-live-rotation-captures-the-draw-word-and-retains-the-total
                            (rst rotate-rst) (rx rotate-rx) (prior (ts-row-state-after prior (list rst rx))))
                 (:instance ts-draw-reference-word-uses-the-registered-sum-and-low-state
                            (lo (svex-eval (ts-draw-state-low) (ts-row-edge-env rst rx prior)))
                            (hi (svex-eval (ts-draw-state-high) (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-control-live-phase-p bitops::unsigned-byte-p-of-loghead
                                        (:e nfix) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Compose the draw and retained total with the same head and mass histories.

(defthmd ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (equal (svex-eval (ts-control-core-busy-form)
                               (ts-row-edge-env next-rst next-rx draw-start)) 0)))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n 2048))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (n 2047) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 2047) (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth 2047 mass-pins))
                            (prior (ts-head-arithmetic-slot-state 2047 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                 (:instance ts-control-next-core-busy-comes-from-the-clocked-register
                            (rst (car (nth 2047 mass-pins))) (rx (cadr (nth 2047 mass-pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                 (:instance ts-control-next-core-busy-comes-from-the-clocked-register
                            (rst (car (nth 2047 mass-pins))) (rx (cadr (nth 2047 mass-pins)))
                            (next-rst (car (nth 2048 mass-pins))) (next-rx (cadr (nth 2048 mass-pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-arithmetic-slot-env
                                        (:e natp) (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-draw-product-entry-has-the-reference-draw-and-total
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (product (ts-row-edge-env next-rst next-rx product-state))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi))
             (and (equal (svex-eval (ts-control-phase-form) product) 7)
                  (equal (svex-eval (ts-control-core-busy-form) product) 0)
                  (equal (svex-eval (ts-draw-register-form "draw_bits") product)
                         (acl2::ts-draw (list lo hi)))
                  (equal (svex-eval (ts-mass-scan-total-form) product)
                         (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-draw-mass-handoff-keeps-the-core-idle-for-any-next-sample
                            (next-rst rst) (next-rx rx))
                 (:instance ts-draw-two-fitted-edges-deliver-the-executable-reference-draw
                            (prior (ts-head-arithmetic-slot-state 2048 mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-control-live-phase-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
