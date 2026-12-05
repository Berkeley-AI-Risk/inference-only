; Follow each trained layer normalization row from physical input RAM and coefficient ROM through rounded division and clipping to the addressed activation RAM cell.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-quotient" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-midclip-sites* '(9 66 97))
(defun ts-midclip-guard (age)
 (let ((kind (ts-norm-kind age)))
  (m5d-vg-all (list (ts-gm-clock *ts-midclip-sites* age)
     (ts-head-clock-sized (ts-norm-width kind) (ts-norm-source kind))))))
(defun ts-midclip-port (age actual)
 (ts-qd-selected (ts-midclip-guard age) (ts-norm-output age actual)))
(ts-factor-compare (ts-midclip-port 0 t) (ts-midclip-port 0 nil) ts-midclip-data-0)
(ts-factor-compare (ts-midclip-port 1 t) (ts-midclip-port 1 nil) ts-midclip-data-1)
(ts-factor-compare (ts-midclip-port 2 t) (ts-midclip-port 2 nil) ts-midclip-data-2)
(ts-factor-compare (ts-midclip-port 3 t) (ts-midclip-port 3 nil) ts-midclip-data-3)
(ts-factor-compare (ts-midclip-port 4 t) (ts-midclip-port 4 nil) ts-midclip-data-4)
(ts-factor-compare (ts-midclip-port 5 t) (ts-midclip-port 5 nil) ts-midclip-data-5)
(ts-factor-compare (ts-midclip-port 6 t) (ts-midclip-port 6 nil) ts-midclip-data-6)
(ts-factor-compare (ts-midclip-port 7 t) (ts-midclip-port 7 nil) ts-midclip-data-7)


(defun ts-midclip-write-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-midclip-sites*) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
   (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0)
   (ts-head-clock-sized 3 (ts-launch-observe :age)) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-midclip-write-port (address actual)
 (let ((end (m5d-vg-test '=== (ts-launch-observe :age) 7)))
  (ts-qd-selected (ts-midclip-write-guard)
   (if address (ts-qd-selected end (if actual (ts-head-activation-write-base) (ts-x-address)))
     (if actual (ts-head-activation-write-enable) end)))))
(ts-factor-compare (ts-midclip-write-port t t) (ts-midclip-write-port t nil) ts-midclip-the-address-is-the-scaled-row)
(ts-factor-compare (ts-midclip-write-port nil t) (ts-midclip-write-port nil nil) ts-midclip-the-write-is-on-the-final-clock)
(defun ts-midclip-no-write (actual)
 (ts-qd-selected (m5d-vg-all (list (ts-gm-sites '(6 7 8 63 64 65 94 95 96)) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
   (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0)))
     (if actual (ts-head-activation-write-enable) 0)))
(ts-factor-compare (ts-midclip-no-write t) (ts-midclip-no-write nil) ts-midclip-the-preparation-clocks-disable-the-activation-write)


(local (defthmd ts-midclip-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-midclip-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))



(defun ts-midclip-live-p (pc age env) (and (member-equal pc *ts-midclip-sites*) (ts-factor-clock-p pc age env)))
(local (defthmd ts-midclip-live-values-set-the-enable
 (implies (and (ts-norm-age-p age) (ts-midclip-live-p pc age env)
          (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
          (equal (svex-eval (ts-midclip-guard age) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs *ts-midclip-sites*)))
    :in-theory (union-theories '(ts-midclip-live-p ts-midclip-guard ts-norm-age-p ts-norm-current ts-norm-kind ts-norm-width
       ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-midclip-eval-bitand ts-row-eval-of-integer
       (:e integer-listp) (:e integerp) (:e natp) (:e 4vec-bitand) endp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-every-age-implements-its-data-transfer
 (implies (and (ts-norm-age-p age) (ts-midclip-live-p pc age env)
               (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
    (equal (svex-eval (ts-norm-output age t) env) (svex-eval (ts-norm-output age nil) env)))
 :hints (("Goal" :use (ts-midclip-live-values-set-the-enable ts-midclip-data-0 ts-midclip-data-1 ts-midclip-data-2 ts-midclip-data-3 ts-midclip-data-4 ts-midclip-data-5 ts-midclip-data-6 ts-midclip-data-7
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-guard age)) (rhs (ts-norm-output age t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-guard age)) (rhs (ts-norm-output age nil))))
     :in-theory (union-theories '(ts-midclip-port ts-qd-selected ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midclip-known-source-has-the-required-width
 (implies (and (ts-norm-age-p age) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age env) (ts-norm-expected age word)))
          (unsigned-byte-p (ts-norm-width (ts-norm-kind age)) (ts-norm-current age env)))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-kind ts-norm-width
              member-equal ts-norm-reference-is-sixteen-bits car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd ts-midclip-fitted-clock-transports-the-reached-word
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-midclip-live-p pc age before) (unsigned-byte-p 64 word)
                 (equal (ts-norm-current age before) (ts-norm-expected age word)))
            (if (equal age 7)
                (equal (svex-eval (ts-head-score-word-form "head_score" 16) before) (ts-norm-reference-word word))
              (equal (ts-norm-current (1+ age) after) (ts-norm-expected (1+ age) word)))))
 :hints (("Goal" :use ((:instance ts-midclip-known-source-has-the-required-width (env (ts-row-edge-env rst rx prior)))
                       (:instance ts-midclip-every-age-implements-its-data-transfer (env (ts-row-edge-env rst rx prior))))
          :in-theory (union-theories '(ts-norm-age-p ts-norm-expected ts-norm-current ts-norm-kind
                   ts-norm-output ts-norm-source ts-norm-sides ts-norm-a ts-norm-lane
                   ts-norm-clamped-word-is-the-reference-result ts-norm-observing-the-data-register-reads-the-preceding-write
                   member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-midclip-clocks-p (pc age pins prior)
 (declare (xargs :measure (len pins)))
 (if (endp pins) (equal age 8)
   (let* ((p (car pins)) (rst (car p)) (rx (cadr p)))
     (and (ts-norm-age-p age) (bitp rst) (bitp rx) (ts-midclip-live-p pc age (ts-row-edge-env rst rx prior))
          (ts-midclip-clocks-p pc (1+ age) (cdr pins) (ts-row-state-after prior p))))))
(local (defthmd ts-midclip-the-last-clock-is-seven
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior))
          (iff (equal age 7) (endp (cdr pins))))
 :hints (("Goal" :expand ((ts-midclip-clocks-p pc age pins prior)
                         (:free (n p) (ts-midclip-clocks-p pc n (cdr pins) p)))
      :in-theory (union-theories '(ts-norm-age-p member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-midclip-nonempty-window-supplies-the-next-clock
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior))
   (let ((before (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (and (ts-norm-age-p age) (bitp (caar pins)) (bitp (cadar pins)) (ts-midclip-live-p pc age before)
         (ts-midclip-clocks-p pc (1+ age) (cdr pins) (ts-row-state-after prior (car pins))))))
 :hints (("Goal" :expand ((ts-midclip-clocks-p pc age pins prior)) :in-theory (union-theories '(endp) (theory 'minimal-theory))))))
(local (defthmd ts-midclip-current-window-advances-or-emits-the-word
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior) (unsigned-byte-p 64 word)
          (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
   (if (endp (cdr pins))
       (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-row-edge-env (caar pins) (cadar pins) prior))
              (ts-norm-reference-word word))
     (equal (ts-norm-current (1+ age) (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins))))
            (ts-norm-expected (1+ age) word))))
 :hints (("Goal" :use (ts-midclip-nonempty-window-supplies-the-next-clock ts-midclip-the-last-clock-is-seven
           (:instance ts-midclip-fitted-clock-transports-the-reached-word (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins))))
          :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-remaining-clocks-emit-the-saturated-word
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior) (unsigned-byte-p 64 word)
          (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
    (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-norm-final-env pins prior))
           (ts-norm-reference-word word)))
 :hints (("Goal" :induct (ts-norm-walk age pins prior)
   :in-theory (union-theories '((:induction ts-norm-walk) ts-norm-final-env endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-midclip-current-window-advances-or-emits-the-word ts-midclip-nonempty-window-supplies-the-next-clock)
     :in-theory (union-theories '(ts-norm-final-env endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :use (ts-midclip-current-window-advances-or-emits-the-word)
     :in-theory (union-theories '(ts-norm-final-env endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midclip-final-store-bus-from-the-issued-quotient
 (let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior))))
  (implies (and (ts-midclip-clocks-p pc 0 pins prior) (unsigned-byte-p 64 word))
     (equal (svex-eval (ts-head-score-word-form "head_score" 16) (ts-norm-final-env pins prior))
            (ts-norm-reference-word word))))
 :hints (("Goal" :use ((:instance ts-midclip-remaining-clocks-emit-the-saturated-word (age 0)
                   (word (svex-eval (ts-norm-a "a_q" nil) (ts-row-edge-env (caar pins) (cadar pins) prior)))))
         :cases ((consp pins)) :expand ((ts-midclip-clocks-p pc 0 pins prior))
         :in-theory (union-theories '(ts-norm-kind ts-norm-current ts-norm-source ts-norm-expected endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                                 (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-midclip-word-bit-is-the-primitive-memory-lane
  (implies (and (unsigned-byte-p 6 col) (unsigned-byte-p 4 off))
     (equal (4vec-part-select off 1 (4vec-part-select (* 16 col) 16 word))
            (s14-scratch-vector-bit 16384 (+ (* 16 col) off) word)))
  :hints (("Goal" :in-theory
    (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
          2vec-p 2vec->val 4vec-fix bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split
          bitops::logbitp-of-logtail unsigned-byte-p integer-range-p)
         (ash expt floor mod logbitp loghead logtail logapp)))
    (acl2::logbitp-reasoning :prune-examples nil))))

(defun ts-midclip-physical-port-p (row env)
 (let ((enable (svex-eval (ts-head-activation-write-enable) env)))
  (and (bitp enable) (implies (equal enable 1) (and (unsigned-byte-p 6 row)
        (equal (svex-eval (ts-head-activation-write-base) env) (* 16 row)))))))
(local (defthmd ts-midclip-physical-word-bit
 (let ((env (ts-row-edge-env rst rx prior)) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx) (ts-midclip-physical-port-p row env) (unsigned-byte-p 6 probe) (unsigned-byte-p 4 off))
   (equal (4vec-part-select off 1 (ts-head-activation-column-word probe after))
      (4vec-part-select off 1 (if (and (equal (svex-eval (ts-head-activation-write-enable) env) 1) (equal probe row))
                          (svex-eval (ts-head-score-word-form "head_score" 16) env) (ts-head-activation-column-word probe prior))))))
 :hints (("Goal" :use ((:instance ts-head-activation-write-edge-changes-only-the-addressed-column (column row))
                 (:instance ts-norm-fit-write-lane-is-the-indexed-store-bit (env (ts-row-edge-env rst rx prior))))
    :in-theory (union-theories '(ts-midclip-physical-port-p ts-head-activation-column-word ts-head-activation-memory-lane
       ts-midclip-word-bit-is-the-primitive-memory-lane) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midclip-activation-column-is-a-sixteen-bit-slice
 (implies (unsigned-byte-p 6 row)
 (equal (4vec-concat 16 (ts-head-activation-column-word row prior) 0) (ts-head-activation-column-word row prior)))
 :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p ts-head-activation-column-word 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                             2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                        (ash expt floor mod logbitp loghead logtail logapp)))
         (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-midclip-defined-store-value-fits-the-write-port
 (implies (unsigned-byte-p 16 data) (equal (4vec-concat 16 data 0) data))
 :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p bitops::logapp-of-j-0)))))
(defthmd ts-midclip-an-enabled-activation-port-writes-its-complete-word-and-preserves-other-rows
 (let* ((env (ts-row-edge-env rst rx prior)) (old (ts-head-activation-column-word probe prior))
        (data (svex-eval (ts-head-score-word-form "head_score" 16) env))
        (store (and (equal (svex-eval (ts-head-activation-write-enable) env) 1)
                    (equal probe row)))
        (new (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx) (ts-midclip-physical-port-p row env) (unsigned-byte-p 6 probe)
                 (implies store (unsigned-byte-p 16 data)))
            (equal new (if store data old))))
 :hints (("Goal" :use ( (:instance ts-midclip-physical-word-bit (off 0))
                (:instance ts-midclip-physical-word-bit (off 1))
                (:instance ts-midclip-physical-word-bit (off 2))
                (:instance ts-midclip-physical-word-bit (off 3))
                (:instance ts-midclip-physical-word-bit (off 4))
                (:instance ts-midclip-physical-word-bit (off 5))
                (:instance ts-midclip-physical-word-bit (off 6))
                (:instance ts-midclip-physical-word-bit (off 7))
                (:instance ts-midclip-physical-word-bit (off 8))
                (:instance ts-midclip-physical-word-bit (off 9))
                (:instance ts-midclip-physical-word-bit (off 10))
                (:instance ts-midclip-physical-word-bit (off 11))
                (:instance ts-midclip-physical-word-bit (off 12))
                (:instance ts-midclip-physical-word-bit (off 13))
                (:instance ts-midclip-physical-word-bit (off 14))
                (:instance ts-midclip-physical-word-bit (off 15))
       (:instance ts-norm-sixteen-slices-determine-the-normalization-word
            (a (ts-head-activation-column-word probe (ts-row-state-after prior (list rst rx))))
            (b (if (and (equal (svex-eval (ts-head-activation-write-enable) (ts-row-edge-env rst rx prior)) 1)
                        (equal probe row))
                   (svex-eval (ts-head-score-word-form "head_score" 16) (ts-row-edge-env rst rx prior))
                   (ts-head-activation-column-word probe prior)))))
     :in-theory (union-theories '(ts-midclip-defined-store-value-fits-the-write-port ts-norm-low-slices ts-midclip-activation-column-is-a-sixteen-bit-slice
                  ts-probability-integer-address-concat-is-loghead ts-rng-concat-on-integers
                  bitops::logapp-of-j-0 acl2::loghead-identity acl2::unsigned-byte-p-forward (:e integerp) (:e natp)
                  (:e unsigned-byte-p) (:e consp) (:e equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))



(local (defthmd ts-midclip-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-midclip-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-midclip-known-equality ts-midclip-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-midclip-six-bit-limit-is-identity
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-midclip-the-sized-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-midclip-six-bit-limit-is-identity ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midclip-known-row-and-clock-enable-the-write-guard
 (implies (and (ts-midclip-live-p pc age env) (unsigned-byte-p 3 age) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)))
     (equal (svex-eval (ts-midclip-write-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-midclip-live-p ts-factor-clock-p ts-midclip-write-guard ts-midclip-sites-equality
      ts-midclip-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-midclip-eval-bitand ts-row-eval-of-integer
      (:e natp) (:e integer-listp) (:e integerp) (:e 4vec-bitand) (:e equal) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-the-clipping-instruction-writes-only-the-addressed-row-on-clock-seven
 (let ((row (svex-eval (ts-gain-row) env)))
  (implies (and (ts-midclip-live-p pc age env) (unsigned-byte-p 3 age) (unsigned-byte-p 6 row))
    (and (equal (svex-eval (ts-head-activation-write-enable) env) (if (equal age 7) 1 0))
         (ts-midclip-physical-port-p row env))))
 :hints (("Goal" :use (ts-midclip-known-row-and-clock-enable-the-write-guard
     ts-midclip-the-address-is-the-scaled-row ts-midclip-the-write-is-on-the-final-clock
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-write-guard)) (rhs (ts-head-activation-write-enable)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-write-guard)) (rhs (m5d-vg-test '=== (ts-launch-observe :age) 7)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-write-guard)) (rhs (ts-qd-selected (m5d-vg-test '=== (ts-launch-observe :age) 7) (ts-head-activation-write-base))))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-write-guard)) (rhs (ts-qd-selected (m5d-vg-test '=== (ts-launch-observe :age) 7) (ts-x-address))))
     (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-test '=== (ts-launch-observe :age) 7)) (rhs (ts-head-activation-write-base)))
     (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-test '=== (ts-launch-observe :age) 7)) (rhs (ts-x-address))))
   :cases ((equal age 7)) :in-theory (union-theories '(ts-midclip-write-port ts-qd-selected ts-midclip-physical-port-p ts-midclip-live-p
     ts-factor-clock-p ts-midclip-known-equality ts-midclip-the-sized-row-offset ts-row-eval-of-integer (:e integerp) (:e bitp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-midclip-address-history-p (row pins prior)
 (if (endp pins) t
  (and (equal (svex-eval (ts-gain-row) (ts-qn-env (car pins) prior)) row)
       (ts-midclip-address-history-p row (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-midclip-legal-age-is-three-bits
 (implies (ts-norm-age-p age) (unsigned-byte-p 3 age)) :hints (("Goal" :in-theory (enable ts-norm-age-p member-equal)))))
(local (defthmd ts-midclip-each-clock-updates-the-probed-word-only-on-the-last-edge
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior) (ts-midclip-address-history-p row pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
     (equal (ts-head-activation-column-word probe (ts-row-state-after prior (car pins)))
            (if (and (endp (cdr pins)) (equal probe row)) (ts-norm-reference-word word)
              (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :use (ts-midclip-current-window-advances-or-emits-the-word ts-midclip-the-last-clock-is-seven
          ts-midclip-nonempty-window-supplies-the-next-clock ts-midclip-legal-age-is-three-bits
          (:instance ts-midclip-the-clipping-instruction-writes-only-the-addressed-row-on-clock-seven (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
          (:instance ts-midclip-an-enabled-activation-port-writes-its-complete-word-and-preserves-other-rows (rst (caar pins)) (rx (cadar pins))))
      :expand ((ts-midclip-address-history-p row pins prior))
      :in-theory (union-theories '(ts-qn-env ts-norm-reference-is-sixteen-bits ts-head-clock-state-after-uses-the-two-pin-bits
                    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-a-reached-layer-clipping-instruction-updates-only-its-addressed-normalization-word
 (implies (and (consp pins) (ts-midclip-clocks-p pc age pins prior) (ts-midclip-address-history-p row pins prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word)
               (equal (ts-norm-current age (ts-row-edge-env (caar pins) (cadar pins) prior)) (ts-norm-expected age word)))
     (equal (ts-head-activation-column-word probe (ts-row-replay pins prior))
            (if (equal probe row) (ts-norm-reference-word word) (ts-head-activation-column-word probe prior))))
 :hints (("Goal" :induct (ts-norm-walk age pins prior)
         :in-theory (union-theories '((:induction ts-norm-walk) ts-row-replay ts-midclip-address-history-p endp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :use (ts-midclip-each-clock-updates-the-probed-word-only-on-the-last-edge
                  ts-midclip-current-window-advances-or-emits-the-word ts-midclip-nonempty-window-supplies-the-next-clock)
          :expand ((ts-midclip-address-history-p row pins prior) (ts-row-replay pins prior))
          :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
         ("Subgoal *1/1" :use (ts-midclip-each-clock-updates-the-probed-word-only-on-the-last-edge)
          :in-theory (union-theories '(ts-row-replay endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-midclip-preparation-clock-p (env)
 (and (member-equal (svex-eval (ts-launch-observe :pc) env) '(6 7 8 63 64 65 94 95 96))
      (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0)))
(defun ts-midclip-preparation-guard ()
 (m5d-vg-all (list (ts-gm-sites '(6 7 8 63 64 65 94 95 96)) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
    (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0))))
(local (defthmd ts-midclip-preparation-selects-the-shaped-term
 (implies (ts-midclip-preparation-clock-p env) (equal (svex-eval (ts-midclip-preparation-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-midclip-preparation-clock-p ts-midclip-preparation-guard ts-midclip-sites-equality
      ts-midclip-known-equality m5d-vg-all ts-midclip-eval-bitand ts-row-eval-of-integer (:e integer-listp)
      (:e integerp) (:e 4vec-bitand) (:e equal) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midclip-preparation-disables-the-real-port
 (implies (ts-midclip-preparation-clock-p env) (equal (svex-eval (ts-head-activation-write-enable) env) 0))
 :hints (("Goal" :use (ts-midclip-preparation-selects-the-shaped-term ts-midclip-the-preparation-clocks-disable-the-activation-write
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-preparation-guard)) (rhs (ts-head-activation-write-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midclip-preparation-guard)) (rhs 0)))
   :in-theory (union-theories '(ts-midclip-no-write ts-midclip-preparation-guard ts-qd-selected ts-row-eval-of-integer (:e integerp) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-midclip-preparation-history-p (pins prior)
 (if (endp pins) t (and (ts-qn-bits-p (car pins)) (ts-midclip-preparation-clock-p (ts-qn-env (car pins) prior))
     (ts-midclip-preparation-history-p (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-midclip-a-preparation-clock-preserves-all-normalized-words
 (implies (and (ts-qn-bits-p p) (ts-midclip-preparation-clock-p (ts-qn-env p prior)) (unsigned-byte-p 6 probe))
  (equal (ts-head-activation-column-word probe (ts-row-state-after prior p)) (ts-head-activation-column-word probe prior)))
 :hints (("Goal" :use ((:instance ts-midclip-preparation-disables-the-real-port (env (ts-qn-env p prior)))
       (:instance ts-midclip-an-enabled-activation-port-writes-its-complete-word-and-preserves-other-rows (row 0) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-midclip-physical-port-p ts-qn-bits-p ts-qn-env ts-head-clock-state-after-uses-the-two-pin-bits (:e bitp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-the-normalization-multiplication-and-division-history-preserves-other-activation-words
 (implies (and (ts-midclip-preparation-history-p pins prior) (unsigned-byte-p 6 probe))
  (equal (ts-head-activation-column-word probe (ts-row-replay pins prior)) (ts-head-activation-column-word probe prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior) :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay
       ts-midclip-preparation-history-p ts-midclip-a-preparation-clock-preserves-all-normalized-words endp) (theory 'minimal-theory)))))


(defun ts-midclip-preparation-pins (pins digits terminal held store)
 (append (ts-fb-ticks 18 0 pins) (ts-qn-window-pins (nth 18 pins) digits terminal held store)))
(local (defthmd ts-midclip-the-preparation-inputs-reach-the-quotient-state
 (equal (ts-row-replay (ts-midclip-preparation-pins pins digits terminal held store) prior)
        (ts-middiv-quotient-state pins digits terminal held store prior))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (n 18) (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midclip-preparation-pins ts-middiv-quotient-state ts-head-logit-replay-of-appended-history
          (:e zp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-midclip-reference-word (base ell row ram tape den)
 (let ((quotient (acl2::tp-value :div (list (list :immediate (ts-middiv-scaled base ell row ram tape)) (list :immediate den)))))
  (loghead 16 (acl2::tp-value :sat (list (list :a quotient))))))
(local (defthmd ts-midclip-first-clock-consumes-the-quotient
 (let ((word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env (car pins) prior))))
  (implies (and (ts-midclip-clocks-p pc 0 pins prior) (ts-midclip-address-history-p row pins prior)
             (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe) (unsigned-byte-p 64 word))
    (equal (ts-head-activation-column-word probe (ts-row-replay pins prior))
       (if (equal probe row) (ts-norm-reference-word word) (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-midclip-a-reached-layer-clipping-instruction-updates-only-its-addressed-normalization-word (age 0)
       (word (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env (car pins) prior)))))
   :cases ((consp pins)) :expand ((ts-midclip-clocks-p pc 0 pins prior))
   :in-theory (union-theories '(ts-qn-env ts-norm-kind ts-norm-current ts-norm-source ts-norm-expected endp
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midclip-one-layer-normalization-row-writes-the-executable-trained-result-to-activation-ram
 (let* ((den (ts-mp-at 0 (ts-mp-den t nil))) (di (ts-mp-state-at 18 pins prior))
        (prep (ts-midclip-preparation-pins pins digits terminal held store)) (before (ts-row-replay prep prior))
        (after (ts-row-replay (append prep clip) prior)))
  (implies (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midseq-row-prefix-p base pins prior) (posp den) (unsigned-byte-p 47 den)
       (ts-middiv-window-p (+ 2 base) (nth 18 pins) digits terminal held store di)
       (ts-midclip-clocks-p (+ 3 base) 0 clip before) (ts-midclip-address-history-p row clip before)
       (unsigned-byte-p 6 probe) (or (equal probe row) (ts-midclip-preparation-history-p prep prior)))
    (equal (ts-head-activation-column-word probe after)
       (if (equal probe row) (ts-midclip-reference-word base ell row ram tape den) (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-middiv-the-layer-normalizer-divides-the-original-activation-times-its-trained-gain (future (car clip)))
       (:instance ts-midclip-first-clock-consumes-the-quotient (pc (+ 3 base)) (pins clip)
          (prior (ts-middiv-quotient-state pins digits terminal held store prior)))
       (:instance ts-midclip-the-normalization-multiplication-and-division-history-preserves-other-activation-words
          (pins (ts-midclip-preparation-pins pins digits terminal held store))))
    :cases ((equal probe row))
    :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p ts-midclip-reference-word ts-norm-reference-word
       ts-midclip-the-preparation-inputs-reach-the-quotient-state ts-head-logit-replay-of-appended-history)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
