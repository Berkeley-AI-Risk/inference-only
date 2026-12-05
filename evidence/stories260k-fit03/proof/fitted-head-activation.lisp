(in-package "SV")
(include-book "fitted-head-weight-latch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-head-activation-path (name)
  (list* "core" "n_mem_n_mem_0_0_s" name))

(defun ts-head-activation-argument (index form)
  (nth index (svex-call->args form)))

(defun ts-head-activation-read-clock ()
  (ts-row-fitted-state-form (ts-head-activation-path "bp_reg_sync")))

(defun ts-head-activation-first-read-lane ()
  (ts-head-activation-argument 1
    (ts-head-activation-argument 1
      (ts-head-activation-argument 1 (ts-head-activation-read-clock)))))

(defun ts-head-activation-read-enable ()
  (ts-head-activation-argument 0 (ts-head-activation-first-read-lane)))

(defun ts-head-activation-read-base ()
  (ts-head-activation-argument 0
    (ts-head-activation-argument 1 (ts-head-activation-first-read-lane))))

(defun ts-head-activation-current-register (name)
  (svex-var (s14-public-register-key (ts-head-activation-path name))))

(assert-event
 (equal (svex-rewrite-top (ts-head-arithmetic-field :norm))
        (svex-rewrite-top (s14-public-limit-term 16 (ts-head-activation-current-register "bp_reg_sync")))))

(defun ts-head-activation-reference-enable ()
  (svex-call '?* (list (ts-head-weight-age-zero) 1 0)))

(defun ts-head-activation-age-zero-base ()
  (svex-call '?* (list (ts-head-weight-age-zero) (ts-head-activation-read-base) 0)))

(defun ts-head-activation-reference-base ()
  (svex-call '?* (list (ts-head-weight-age-zero)
                       (svex-call 'concat (list 4 0 (ts-head-clock-field :column)))
                       0)))

(ts-head-clock-check (ts-head-activation-read-enable)
                     (ts-head-activation-reference-enable)
                     ts-head-activation-live-read-is-enabled-at-age-zero)

(ts-head-clock-check (ts-head-activation-age-zero-base)
                     (ts-head-activation-reference-base)
                     ts-head-activation-live-read-address-is-the-current-column)

(defun ts-head-activation-low-expected ()
  (let* ((ram (ts-head-activation-current-register "ram_MEM"))
         (framed (svex-call 'concat (list 16384 ram (4vec-x))))
         (q (ts-head-activation-current-register "bp_reg_sync")))
    (ts-row-read-lanes 16 0 (ts-head-activation-read-base)
                      (ts-head-activation-read-enable) framed q)))

(defun ts-head-activation-low-update ()
  (s14-public-limit-term 16 (ts-head-activation-read-clock)))

(defthmd ts-head-activation-low-word-ignores-upper-concats
  (equal (4vec-concat 16 (4vec-concat 32 (4vec-concat 16 low high) 0) 0)
         (4vec-concat 16 low 0))
  :hints (("Goal" :in-theory (e/d (4vec-concat 2vec-p 2vec->val
                                   bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defun ts-head-activation-full-expected ()
  (svex-call 'concat
    (list 32 (svex-call 'concat
                    (list 16 (ts-head-activation-low-expected)
                             (svex-call 'rsh (list 16 (ts-head-activation-current-register "bp_reg_sync")))))
          0)))

(defthmd ts-head-activation-full-update-is-the-physical-read
  (equal (svex-eval (ts-head-activation-read-clock) env)
         (svex-eval (ts-head-activation-full-expected) env))
  :hints (("Goal"
           :use ((:instance svex-rewrite-top-correct (x (ts-head-activation-read-clock)))
                 (:instance svex-rewrite-top-correct (x (ts-head-activation-full-expected))))
           :in-theory (union-theories '((:e ts-head-activation-read-clock)
                                        (:e ts-head-activation-full-expected)
                                        (:e svex-rewrite-top))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-low-update-is-the-physical-read
  (equal (svex-eval (ts-head-activation-low-update) env)
         (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0))
  :hints (("Goal" :use (ts-head-activation-full-update-is-the-physical-read)
           :in-theory (union-theories '(ts-head-activation-low-update s14-public-limit-term
                           ts-head-activation-full-expected ts-row-eval-constant-width-concat
                           ts-row-eval-of-integer ts-head-activation-low-word-ignores-upper-concats
                           (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-eval-register
  (equal (svex-eval (ts-head-activation-current-register name) env)
         (svex-env-lookup (s14-public-register-key (ts-head-activation-path name)) env))
  :hints (("Goal" :in-theory (enable ts-head-activation-current-register svex-eval))))

(defthmd ts-head-activation-register-is-a-state-path
  (implies (member-equal name '("ram_MEM" "bp_reg_sync"))
           (ts-head-weight-path-compatible-p (ts-head-activation-path name)))
  :hints (("Goal" :cases ((equal name "ram_MEM"))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-head-activation-path)
                                        (:e ts-head-weight-path-compatible-p) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-head-activation-register-is-observed-from-the-physical-state
  (implies (member-equal name '("ram_MEM" "bp_reg_sync"))
           (equal (svex-eval (ts-head-activation-current-register name)
                             (ts-row-edge-env rst rx prior))
                  (svex-env-lookup (s14-public-register-key (ts-head-activation-path name)) prior)))
  :hints (("Goal" :use (ts-head-activation-register-is-a-state-path)
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
              ts-head-activation-eval-register ts-head-weight-path-compatible-p
              svex-env-lookup-of-append svar-fix-when-svar-p (:e equal))
              (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-activation-output-form ()
  (s14-public-limit-term 16 (ts-head-activation-current-register "bp_reg_sync")))

(defthmd ts-head-activation-fitted-multiplier-contact-is-the-ram-output
  (equal (svex-eval (ts-head-arithmetic-field :norm) env)
         (svex-eval (ts-head-activation-output-form) env))
  :hints (("Goal"
           :use ((:instance svex-rewrite-top-correct (x (ts-head-arithmetic-field :norm)))
                 (:instance svex-rewrite-top-correct (x (ts-head-activation-output-form))))
           :in-theory (union-theories '((:e svex-rewrite-top)
                                        (:e ts-head-arithmetic-field)
                                        (:e ts-head-activation-output-form))
                                      (theory 'minimal-theory)))))

(defthmd ts-head-activation-output-after-clock-is-the-fitted-low-update
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx))
             (equal (svex-eval (ts-head-arithmetic-field :norm) after)
                    (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0))))
  :hints (("Goal"
           :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                            (name (ts-head-activation-path "bp_reg_sync")))
                 (:instance ts-head-activation-register-is-observed-from-the-physical-state
                            (rst next-rst) (rx next-rx) (name "bp_reg_sync")
                            (prior (ts-row-state-after prior (list rst rx))))
                 (:instance ts-head-activation-fitted-multiplier-contact-is-the-ram-output
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
                 (:instance ts-head-activation-low-update-is-the-physical-read
                            (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-activation-low-update ts-head-activation-read-clock
              ts-head-activation-output-form ts-row-state-after s14-public-limit-term
              ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e equal)
              (:e member-equal) (:e cons) (:e mv-nth) car-cons cdr-cons)
             (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-disabled-lanes-hold-without-address
  (implies (and (natp n) (natp bit) (equal (svex-eval en env) 0))
           (equal (svex-eval (ts-row-read-lanes n bit base en raw q) env)
                  (4vec-part-select bit n (svex-eval q env))))
  :hints (("Goal" :induct (ts-row-read-lanes n bit base en raw q)
           :in-theory (e/d (ts-row-read-lanes ts-row-eval-enabled-lane
                            ts-row-eval-hold-shift ts-row-eval-concat-one-lane
                            ts-row-split-four-valued-slice ts-row-concat-held-shift
                            ts-row-concat-zero-offset-hold ts-row-empty-slice)
                           (ts-row-bit-address svex-eval svex-eval-of-svex-call
                            svex-eval-when-fncall 4vec-part-select 4vec-concat (tau-system))))))

(defthmd ts-head-activation-read-ignores-padding-at-a-valid-column
  (implies (unsigned-byte-p 6 col)
           (equal (4vec-concat 16 (4vec-part-select (* 16 col) 16 (4vec-concat 16384 word (4vec-x))) 0)
                  (4vec-part-select (* 16 col) 16 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-activation-concat-of-low-six-is-16-times-column
  (implies (unsigned-byte-p 6 col)
           (and (equal (4vec-concat 4 0 col) (* 16 col))
                (natp (* 16 col))
                (unsigned-byte-p 32 (+ (* 16 col) 16))))
  :hints (("Goal" :in-theory (enable 4vec-concat logapp 4vec 2vec-p 2vec->val 2vec unsigned-byte-p integer-range-p))))

(defthmd ts-head-activation-live-read-selects-the-column
  (let ((age (svex-eval (ts-head-clock-field :age) env))
        (col (svex-eval (ts-head-clock-field :column) env)))
    (implies (ts-head-clock-live-mac-p env)
             (and (equal (svex-eval (ts-head-activation-read-enable) env) (if (equal age 0) 1 0))
                  (implies (equal age 0)
                           (and (equal (svex-eval (ts-head-activation-read-base) env) (* 16 col))
                                (natp (* 16 col))
                                (unsigned-byte-p 32 (+ (* 16 col) 16)))))))
  :hints (("Goal" :use (ts-head-activation-live-read-is-enabled-at-age-zero
                        ts-head-activation-live-read-address-is-the-current-column
                        (:instance ts-head-activation-concat-of-low-six-is-16-times-column
                                   (col (svex-eval (ts-head-clock-field :column) env))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-weight-age-zero
                      ts-head-activation-age-zero-base ts-head-activation-reference-enable
                      ts-head-activation-reference-base ts-head-clock-eval-constant-test
                      ts-head-clock-eval-boolean-mux ts-row-eval-constant-width-concat
                      ts-row-eval-of-integer (:e equal) (:e natp) (:e integerp)
                      member-equal (:e member-equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-activation-framed-ram ()
  (svex-call 'concat (list 16384 (ts-head-activation-current-register "ram_MEM") (4vec-x))))

(defthmd ts-head-activation-enabled-read-slices-the-physical-ram
  (let ((col (svex-eval (ts-head-clock-field :column) env)))
    (implies (and (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 0))
             (equal (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0)
                    (4vec-part-select (* 16 col) 16
                       (svex-eval (ts-head-activation-current-register "ram_MEM") env)))))
  :hints (("Goal"
           :use (ts-head-activation-live-read-selects-the-column
                 (:instance ts-head-activation-read-ignores-padding-at-a-valid-column
                            (col (svex-eval (ts-head-clock-field :column) env))
                            (word (svex-eval (ts-head-activation-current-register "ram_MEM") env)))
                 (:instance ts-row-read-lanes-form-selected-slice
                            (n 16) (bit 0) (base (ts-head-activation-read-base))
                            (en (ts-head-activation-read-enable))
                            (raw (ts-head-activation-framed-ram))
                            (q (ts-head-activation-current-register "bp_reg_sync"))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-activation-low-expected
                      ts-head-activation-framed-ram ts-row-eval-constant-width-concat
                      svex-eval-of-quoted ts-row-eval-of-integer (:e svex-eval) (:e svex-quote->val) (:e svex-kind) (:e natp) natp fix
                      acl2::unicity-of-0 acl2::commutativity-of-+
                      (:e equal) (:e bitp) (:e unsigned-byte-p)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-concat-zero-cuts-low-sixteen
  (equal (4vec-concat 16 (4vec-part-select 0 16 word) 0)
         (4vec-concat 16 word 0))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-activation-disabled-read-preserves-the-operand
  (implies (and (ts-head-clock-live-mac-p env)
                (not (equal (svex-eval (ts-head-clock-field :age) env) 0)))
           (equal (4vec-concat 16 (svex-eval (ts-head-activation-low-expected) env) 0)
                  (svex-eval (ts-head-arithmetic-field :norm) env)))
  :hints (("Goal"
           :use (ts-head-activation-live-read-selects-the-column
                 ts-head-activation-fitted-multiplier-contact-is-the-ram-output
                 (:instance ts-head-activation-disabled-lanes-hold-without-address
                            (n 16) (bit 0) (base (ts-head-activation-read-base))
                            (en (ts-head-activation-read-enable))
                            (raw (ts-head-activation-framed-ram))
                            (q (ts-head-activation-current-register "bp_reg_sync"))))
           :in-theory (union-theories '(ts-head-activation-low-expected ts-head-activation-framed-ram
                      ts-head-activation-output-form s14-public-limit-term ts-row-eval-constant-width-concat
                      ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen
                      (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-activation-column-word (column prior)
  (4vec-part-select (* 16 column) 16
    (svex-env-lookup (s14-public-register-key (ts-head-activation-path "ram_MEM")) prior)))

(defthmd ts-head-activation-live-edge-reads-or-holds-the-physical-word
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (age (svex-eval (ts-head-clock-field :age) env))
         (col (svex-eval (ts-head-clock-field :column) env)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env))
             (equal (svex-eval (ts-head-arithmetic-field :norm) after)
                    (if (equal age 0) (ts-head-activation-column-word col prior)
                      (svex-eval (ts-head-arithmetic-field :norm) env)))))
  :hints (("Goal"
           :use (ts-head-activation-output-after-clock-is-the-fitted-low-update
                 (:instance ts-head-activation-enabled-read-slices-the-physical-ram
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-activation-disabled-read-preserves-the-operand
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-activation-register-is-observed-from-the-physical-state
                            (name "ram_MEM")))
           :in-theory (union-theories '(ts-head-activation-column-word (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-addressed-word-reaches-the-age-two-multiplier
  (let* ((post-read (ts-row-state-after prior (list rst0 rx0)))
         (post-hold (ts-row-state-after post-read (list rst1 rx1)))
         (read (ts-row-edge-env rst0 rx0 prior))
         (hold (ts-row-edge-env rst1 rx1 post-read))
         (issue (ts-row-edge-env rst2 rx2 post-hold))
         (column (svex-eval (ts-head-clock-field :column) read)))
    (implies (and (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                  (ts-head-clock-live-mac-p read)
                  (ts-head-clock-live-mac-p hold)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0))
             (and (equal (svex-eval (ts-head-clock-field :age) issue) 2)
                  (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                         (ts-head-activation-column-word column prior)))))
  :hints (("Goal"
           :use ((:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (field :age) (rst rst0) (rx rx0) (next-rst rst1) (next-rx rx1))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (field :age) (rst rst1) (rx rx1) (next-rst rst2) (next-rx rx2)
                            (prior (ts-row-state-after prior (list rst0 rx0))))
                 (:instance ts-head-activation-live-edge-reads-or-holds-the-physical-word
                            (rst rst0) (rx rx0) (next-rst rst1) (next-rx rx1))
                 (:instance ts-head-activation-live-edge-reads-or-holds-the-physical-word
                            (rst rst1) (rx rx1) (next-rst rst2) (next-rx rx2)
                            (prior (ts-row-state-after prior (list rst0 rx0)))))
           :in-theory (union-theories '(ts-head-clock-model-next member-equal
                    (:e member-equal) (:e equal) (:e loghead) (:e binary-+))
                   (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
