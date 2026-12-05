(in-package "SV")
(include-book "fitted-head-activation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; Recover the physical write equation from the same state table as the read.

(defun ts-head-activation-write-clock ()
  (ts-row-fitted-state-form (ts-head-activation-path "ram_MEM")))

(defun ts-head-activation-write-select ()
  (ts-head-activation-argument 1 (ts-head-activation-write-clock)))

(defun ts-head-activation-write-enable ()
  (ts-head-activation-argument 0 (ts-head-activation-write-select)))

(defun ts-head-activation-write-shift (n update)
  (if (zp n) update
    (ts-head-activation-write-shift (1- n) (ts-head-activation-argument 2 update))))

; The 16-bit primitive installs lanes 8 through 15 before lanes 0 through 7.
(defun ts-head-activation-write-base ()
  (let* ((next (ts-head-activation-argument 1 (ts-head-activation-write-select)))
         (lane0 (ts-head-activation-write-shift 8 next)))
    (ts-head-activation-argument 0 lane0)))

(defun ts-head-activation-install-lanes (n base inputs old)
  (if (zp n) old
    (let* ((bit (logxor (- 16 n) 8))
           (index (ts-row-bit-address base bit)))
      (svex-call 'partinst (list index 1 (ts-head-activation-install-lanes (1- n) base inputs old)
                               (nth bit inputs))))))

(defun ts-head-activation-write-expected ()
  (let* ((old (ts-head-activation-current-register "ram_MEM"))
         (update (ts-head-activation-install-lanes 16 (ts-head-activation-write-base)
                    (ts-head-score-word-bits "head_score" 0 16) old)))
    (svex-rewrite-top (svex-call 'concat (list 16384
        (svex-call '?* (list (ts-head-activation-write-enable) update old)) 0)))))

(defun ts-head-activation-write-pair ()
  (list (ts-head-activation-write-clock) (ts-head-activation-write-expected)))
(defun ts-head-activation-write-leaves ()
  (ts-row-form-leaves 50 (car (ts-head-activation-write-pair)) (cadr (ts-head-activation-write-pair))))

(defun ts-head-activation-prove-write-equation (state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((leaves (ts-head-activation-write-leaves))
       (- (cw "Checking activation RAM write equation with ~x0 fitted leaf pairs.~%" (len leaves)))
       (proofs (ts-row-form-leaf-certificates leaves)))
    (value
     `(defthmd ts-head-activation-write-equation
        (equal (svex-eval (car (ts-head-activation-write-pair)) env)
               (svex-eval (cadr (ts-head-activation-write-pair)) env))
        :hints (("Goal"
                 :use ((:instance ts-row-form-certificates-entail-edge-equivalence
                                  (fuel 50) (a (car (ts-head-activation-write-pair)))
                                  (b (cadr (ts-head-activation-write-pair))) (proofs ',proofs)))
                 :in-theory (union-theories '((:e ts-head-activation-write-pair) (:e car) (:e cdr)
                                              (:e ts-row-form-leaves) (:e ts-row-form-leaf-certificates-ok))
                                             (theory 'minimal-theory))
                 :do-not-induct t))))))

(make-event (ts-head-activation-prove-write-equation state))

(defun ts-head-activation-no-write ()
  0)

(ts-head-clock-check (ts-head-activation-write-enable)
                     (ts-head-activation-no-write)
                     ts-head-activation-live-head-does-not-write-the-frame)

; Interpret the checked equation as 16 scalar writes to one addressed word.

(defthmd ts-head-activation-install-lanes-denote-native-writes
  (equal (svex-eval (ts-head-activation-install-lanes n base lanes old) env)
         (s14-scratch-applied-write-values
          n 16 (svex-eval base env) lanes (svex-eval old env) env))
  :hints (("Goal" :induct (ts-head-activation-install-lanes n base lanes old)
           :in-theory (e/d (ts-head-activation-install-lanes
                            s14-scratch-applied-write-values s14-scratch-lane-offset
                            ts-row-install-index-agrees-with-native-index
                            svex-eval svexlist-eval svex-apply)
                           (4vec-part-install)))))

(defthmd ts-head-activation-install-alters-one-address
  (implies (and (unsigned-byte-p 6 column)
                (unsigned-byte-p 6 probe)
                (unsigned-byte-p 4 off)
                (equal (svex-eval base env) (* 16 column)))
           (equal (s14-scratch-vector-bit 16384 (+ (* 16 probe) off)
                    (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env))
                  (if (equal probe column)
                      (4vec-concat 1 (svex-eval (nth off lanes) env) 0)
                    (s14-scratch-vector-bit 16384 (+ (* 16 probe) off)
                      (svex-eval old env)))))
  :hints (("Goal"
           :use ((:instance s14-any-native-block-write-changes-only-its-own-address-at-every-lane
                            (w 16) (slot column) (raw (svex-eval old env)))
                 (:instance ts-head-activation-install-lanes-denote-native-writes (n 16)))
           :in-theory (e/d (s14-native-scratch-cell-limit s14-scratch-block-widthp
                            s14-scratch-logical-rowp s14-scratch-word-address
                            s14-scratch-row-base unsigned-byte-p)
                           (s14-scratch-vector-bit svex-eval s14-scratch-applied-write-values))
           :do-not-induct t)))

(defun ts-head-activation-write-data ()
  (ts-head-score-word-bits "head_score" 0 16))

(defthmd ts-head-activation-write-syntax-denotes-the-port
  (let* ((en (ts-head-activation-write-enable))
         (base (ts-head-activation-write-base))
         (old (ts-head-activation-current-register "ram_MEM")))
    (implies (bitp (svex-eval en env))
             (equal (svex-eval (ts-head-activation-write-clock) env)
                    (4vec-concat 16384
                      (if (equal (svex-eval en env) 1)
                          (svex-eval (ts-head-activation-install-lanes
                                      16 base (ts-head-activation-write-data) old) env)
                        (svex-eval old env)) 0))))
  :hints (("Goal"
           :use ts-head-activation-write-equation
           :in-theory (union-theories
                       '(ts-head-activation-write-pair ts-head-activation-write-expected
                         ts-head-activation-write-data svex-rewrite-top-correct
                         ts-row-eval-constant-width-concat ts-row-eval-enabled-expression
                         ts-row-eval-of-integer (:e natp) car-cons cdr-cons)
                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-write-clock-is-the-physical-update
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-env-lookup
                   (s14-public-register-key (ts-head-activation-path "ram_MEM"))
                   (ts-row-state-after prior (list rst rx)))
                  (svex-eval (ts-head-activation-write-clock) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                                   (name (ts-head-activation-path "ram_MEM"))))
           :in-theory (union-theories '(ts-head-activation-write-clock ts-row-state-after car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-activation-probe-lane-is-in-range
  (implies (and (unsigned-byte-p 6 column) (unsigned-byte-p 4 off))
           (unsigned-byte-p 14 (+ (* 16 column) off)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defund ts-head-activation-memory-lane (column off prior)
  (s14-scratch-vector-bit 16384 (+ (* 16 column) off)
    (svex-env-lookup (s14-public-register-key (ts-head-activation-path "ram_MEM")) prior)))

(defthmd ts-head-activation-write-edge-changes-only-the-addressed-column
  (let* ((env (ts-row-edge-env rst rx prior))
         (enabled (svex-eval (ts-head-activation-write-enable) env)))
    (implies (and (bitp rst) (bitp rx) (bitp enabled)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off)
                  (implies (equal enabled 1)
                           (and (unsigned-byte-p 6 column)
                                (equal (svex-eval (ts-head-activation-write-base) env)
                                       (* 16 column)))))
             (equal (ts-head-activation-memory-lane probe off
                      (ts-row-state-after prior (list rst rx)))
                    (if (and (equal enabled 1) (equal probe column))
                        (4vec-concat 1 (svex-eval (nth off (ts-head-activation-write-data)) env) 0)
                      (ts-head-activation-memory-lane probe off prior)))))
  :hints (("Goal"
           :use ((:instance ts-head-activation-probe-lane-is-in-range (column probe))
                 (:instance ts-row-plane-bit-ignores-upper-framing
                            (index (+ (* 16 probe) off))
                            (word (svex-eval (ts-head-activation-current-register "ram_MEM")
                                             (ts-row-edge-env rst rx prior))))
                 (:instance ts-row-plane-bit-ignores-upper-framing
                            (index (+ (* 16 probe) off))
                            (word (svex-eval (ts-head-activation-install-lanes
                                              16 (ts-head-activation-write-base)
                                              (ts-head-activation-write-data)
                                              (ts-head-activation-current-register "ram_MEM"))
                                             (ts-row-edge-env rst rx prior))))
                 ts-head-activation-write-clock-is-the-physical-update
                 (:instance ts-head-activation-write-syntax-denotes-the-port
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-activation-register-is-observed-from-the-physical-state
                            (name "ram_MEM"))
                 (:instance ts-head-activation-install-alters-one-address
                            (env (ts-row-edge-env rst rx prior))
                            (base (ts-head-activation-write-base))
                            (old (ts-head-activation-current-register "ram_MEM"))
                            (lanes (ts-head-activation-write-data))))
           :in-theory (union-theories '(ts-head-activation-memory-lane
                                        (:e bitp) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Replay the physical clock history and follow each lane to the multiplier.

(defun ts-head-activation-ready-write-edges-p (history prior)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-head-activation-write-enable) env))
           (base (svex-eval (ts-head-activation-write-base) env)))
      (and (bitp (car pins)) (bitp (cadr pins)) (bitp enable)
           (or (equal enable 0)
               (and (unsigned-byte-p 6 (logtail 4 base))
                    (equal base (* 16 (logtail 4 base)))))
           (ts-head-activation-ready-write-edges-p (cdr history) (ts-row-state-after prior pins))))))

(defun ts-head-activation-last-written-lane (probe off history prior held)
  (if (endp history) held
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-head-activation-write-enable) env))
           (base (svex-eval (ts-head-activation-write-base) env))
           (value (if (and (equal enable 1) (equal (logtail 4 base) probe))
                      (4vec-concat 1 (svex-eval (nth off (ts-head-activation-write-data)) env) 0)
                    held)))
      (ts-head-activation-last-written-lane probe off (cdr history) (ts-row-state-after prior pins) value))))

(defthmd ts-head-activation-memory-lane-is-its-last-physical-write
  (implies (and (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off)
                (ts-head-activation-ready-write-edges-p history prior))
           (equal (ts-head-activation-memory-lane probe off (ts-row-replay history prior))
                  (ts-head-activation-last-written-lane probe off history prior
                                              (ts-head-activation-memory-lane probe off prior))))
  :hints (("Goal" :induct (ts-row-replay history prior)
           :in-theory (union-theories '(ts-row-replay ts-head-activation-ready-write-edges-p
                                        ts-head-activation-last-written-lane)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-activation-write-edge-changes-only-the-addressed-column
                            (rst (caar history)) (rx (cadar history))
                            (column (logtail 4 (svex-eval (ts-head-activation-write-base)
                                                      (ts-row-edge-env (caar history) (cadar history) prior))))))
           :in-theory (union-theories '(ts-row-replay ts-head-activation-ready-write-edges-p
                                        ts-head-activation-last-written-lane
                                        ts-head-activation-memory-lane
                                        ts-row-state-after (:e bitp) (:e equal) (:e cdr) (:e car) (:e consp)
                                        (:e mv-nth) (:e zp) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd ts-head-activation-lane-of-column-word-is-the-physical-memory-bit
  (implies (and (unsigned-byte-p 6 column) (unsigned-byte-p 4 off))
           (equal (4vec-part-select off 1 (ts-head-activation-column-word column prior))
                  (ts-head-activation-memory-lane column off prior)))
  :hints (("Goal" :in-theory (e/d (ts-head-activation-column-word ts-head-activation-memory-lane
                                   s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext
                                   4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                                   bitops::logbitp-of-logapp-split unsigned-byte-p)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-activation-issued-lane-is-its-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (post-read (ts-row-state-after before (list rst0 rx0)))
         (post-hold (ts-row-state-after post-read (list rst1 rx1)))
         (read (ts-row-edge-env rst0 rx0 before))
         (hold (ts-row-edge-env rst1 rx1 post-read))
         (issue (ts-row-edge-env rst2 rx2 post-hold))
         (column (svex-eval (ts-head-clock-field :column) read)))
    (implies (and (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                  (ts-head-clock-live-mac-p read) (ts-head-clock-live-mac-p hold)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0)
                  (unsigned-byte-p 4 off)
                  (ts-head-activation-ready-write-edges-p prefix prior))
             (equal (4vec-part-select off 1 (svex-eval (ts-head-arithmetic-field :norm) issue))
                    (ts-head-activation-last-written-lane column off prefix prior
                         (ts-head-activation-memory-lane column off prior)))))
  :hints (("Goal"
           :use ((:instance ts-head-activation-addressed-word-reaches-the-age-two-multiplier
                            (prior (ts-row-replay prefix prior)))
                 (:instance ts-head-activation-lane-of-column-word-is-the-physical-memory-bit
                            (prior (ts-row-replay prefix prior))
                            (column (svex-eval (ts-head-clock-field :column)
                                                (ts-row-edge-env rst0 rx0 (ts-row-replay prefix prior)))))
                 (:instance ts-head-activation-memory-lane-is-its-last-physical-write
                            (history prefix)
                            (probe (svex-eval (ts-head-clock-field :column)
                                               (ts-row-edge-env rst0 rx0 (ts-row-replay prefix prior))))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the write control and address in the final normalization and clear passes.

(defund ts-head-activation-phase-p (pc env)
  (and (equal (svex-eval (ts-head-clock-control-word) env) (+ 256 pc))
       (unsigned-byte-p 3 (svex-eval (ts-head-clock-field :age) env))
       (unsigned-byte-p (if (equal pc 97) 6 9) (svex-eval (ts-head-clock-field :row) env))
       (equal (svex-eval (ts-head-clock-field :column) env) 0)))

(defun ts-head-activation-phase-guard (pc)
  (svex-call 'bitand
    (list (svex-call '=== (list (ts-head-clock-control-word) (+ 256 pc)))
          (svex-call 'bitand
            (list (ts-head-clock-sized 3 (ts-head-clock-field :age))
                  (svex-call 'bitand
                    (list (ts-head-clock-sized (if (equal pc 97) 6 9) (ts-head-clock-field :row))
                          (svex-call '=== (list (ts-head-clock-field :column) 0)))))))))

(defun ts-head-activation-phase-term (pc form)
  (svex-call '?* (list (ts-head-activation-phase-guard pc) form 0)))

(defthmd ts-head-activation-phase-guard-is-true
  (implies (ts-head-activation-phase-p pc env)
           (equal (svex-eval (ts-head-activation-phase-guard pc) env) -1))
  :hints (("Goal"
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 3) (form (ts-head-clock-field :age)))
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width (if (equal pc 97) 6 9)) (form (ts-head-clock-field :row))))
           :in-theory (e/d (ts-head-activation-phase-p ts-head-activation-phase-guard
                            ts-head-clock-sized svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-bitand)
                           (ts-head-clock-field ts-head-clock-control-word
                            s14-public-unsigned-check (tau-system)))
           :do-not-induct t)))

(defthmd ts-head-activation-phase-selects-term
  (implies (ts-head-activation-phase-p pc env)
           (equal (svex-eval (ts-head-activation-phase-term pc form) env)
                  (svex-eval form env)))
  :hints (("Goal" :use (ts-head-activation-phase-guard-is-true
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-head-activation-phase-guard pc))))
           :in-theory (union-theories '(ts-head-activation-phase-term) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-activation-check-phase-equation (pc actual expected actual-term expected-term name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-head-activation-phase-term pc actual))
       (rhs (ts-head-activation-phase-term pc expected))
       (- (cw "Checking fitted activation phase equation ~x0.~%" name))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (implies (ts-head-activation-phase-p ,pc env)
                 (equal (svex-eval ,actual-term env) (svex-eval ,expected-term env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-head-activation-phase-term ,pc ,actual-term))
                                  (rhs (ts-head-activation-phase-term ,pc ,expected-term))
                                  (masks nil) (proof ',proof))
                        (:instance ts-head-activation-phase-selects-term (pc ,pc) (form ,actual-term))
                        (:instance ts-head-activation-phase-selects-term (pc ,pc) (form ,expected-term)))
                 :in-theory (union-theories '(,@(and (consp actual-term) (list (list :e (car actual-term))))
                                              ,@(and (consp expected-term) (list (list :e (car expected-term))))
                                              (:e ts-head-activation-phase-term) (:e s14-public-bit-difference)
                                              (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                              ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not '(preprocess) :do-not-induct t))))))

(defmacro ts-head-activation-check-phase (pc actual expected name)
  `(make-event (ts-head-activation-check-phase-equation ,pc ,actual ,expected
                                                       ',actual ',expected ',name state)))

(defun ts-head-activation-normalizer-write-strobe ()
  (svex-call '?* (list (ts-head-clock-column-end) 1 0)))

(defun ts-head-activation-on-store (form)
  (svex-call '?* (list (ts-head-clock-column-end) form 0)))

(defun ts-head-activation-store-address ()
  (ts-head-activation-on-store (ts-head-activation-write-base)))

(defun ts-head-activation-reference-store-address ()
  (ts-head-activation-on-store
   (svex-call 'concat (list 4 0 (ts-head-clock-field :row)))))

(ts-head-activation-check-phase 97 (ts-head-activation-write-enable)
                                  (ts-head-activation-normalizer-write-strobe)
                                  ts-head-activation-normalizer-enables-only-the-store)

(ts-head-activation-check-phase 97 (ts-head-activation-store-address)
                                  (ts-head-activation-reference-store-address)
                                  ts-head-activation-normalizer-addresses-the-output-column)

(ts-head-activation-check-phase 98 (ts-head-activation-write-enable)
                                  (ts-head-activation-no-write)
                                  ts-head-activation-clear-pass-does-not-write-the-frame)
