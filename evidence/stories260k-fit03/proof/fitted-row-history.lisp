(in-package "SV")
(include-book "fitted-row-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-addressed-frame" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Establish the four-valued meaning of the per-bit operation emitted by the fitter.
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm ts-row-four-vector-components-of-integers
  (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
  :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower))))

(defthmd ts-row-split-four-valued-slice
  (implies (and (natp start) (posp width))
           (equal (4vec-concat 1 (4vec-part-select start 1 word)
                               (4vec-part-select (+ 1 start) (1- width) word))
                  (4vec-part-select start width word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthm ts-row-eval-of-integer
  (implies (integerp bit) (equal (svex-eval bit env) bit))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix))))

(defthmd ts-row-numeric-address-of-lane
  (implies (and (natp bit) (natp (svex-eval base env))
                (unsigned-byte-p 32 (+ bit (svex-eval base env))))
           (equal (svex-eval (ts-row-bit-address base bit) env)
                  (+ bit (svex-eval base env))))
  :hints (("Goal" :in-theory (enable ts-row-bit-address svex-eval svexlist-eval svex-apply
                                    4vec-concat 4vec-plus 4vec-p 2vec-p 2vec->val))))

(defthmd ts-row-eval-enabled-lane
  (implies (bitp (svex-eval en env))
           (equal (svex-eval (svex-call '?* (list en
                                                  (svex-call 'partsel (list addr 1 raw))
                                                  hold)) env)
                  (if (equal (svex-eval en env) 1)
                      (4vec-part-select (svex-eval addr env) 1 (svex-eval raw env))
                    (svex-eval hold env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*))))

(defthmd ts-row-eval-hold-shift
  (implies (natp index)
           (equal (svex-eval (svex-call 'rsh (list index word)) env)
                  (4vec-rsh index (svex-eval word env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply))))

(defthmd ts-row-eval-concat-one-lane
  (equal (svex-eval (svex-call 'concat (list 1 low high)) env)
         (4vec-concat 1 (svex-eval low env) (svex-eval high env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply))))

(defthmd ts-row-low-bit-of-shift
  (implies (natp index)
           (equal (4vec-zero-ext 1 (4vec-rsh index word))
                  (4vec-part-select index 1 word)))
  :hints (("Goal" :in-theory (enable 4vec-part-select 2vec-p 2vec->val))))

(defthmd ts-row-low-bit-without-shift
  (equal (4vec-part-select 0 1 word) (4vec-zero-ext 1 word))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-rsh 4vec-shift-core))))

(defthmd ts-row-concat-ignores-rest-of-first-lane
  (equal (4vec-concat 1 (4vec-zero-ext 1 word) high)
         (4vec-concat 1 word high))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec-zero-ext 2vec-p 2vec->val
                                    bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-row-concat-held-shift
  (implies (natp index)
           (equal (4vec-concat 1 (4vec-rsh index word) high)
                  (4vec-concat 1 (4vec-part-select index 1 word) high)))
  :hints (("Goal" :use ((:instance ts-row-concat-ignores-rest-of-first-lane
                                   (word (4vec-rsh index word))))
           :in-theory (enable ts-row-low-bit-of-shift))))

(defthmd ts-row-concat-zero-offset-hold
  (implies (posp width)
           (equal (4vec-concat 1 word (4vec-part-select 1 (1- width) word))
                  (4vec-part-select 0 width word)))
  :hints (("Goal" :use ((:instance ts-row-concat-ignores-rest-of-first-lane
                                   (high (4vec-part-select 1 (1- width) word)))
                         (:instance ts-row-split-four-valued-slice (start 0)))
           :in-theory (enable ts-row-low-bit-without-shift))))

(defthmd ts-row-empty-slice
  (implies (natp at) (equal (4vec-part-select at 0 word) 0))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 2vec-p 2vec->val))))

(defthmd ts-row-read-lanes-form-selected-slice
  (implies (and (natp n) (natp bit) (natp (svex-eval base env))
                (unsigned-byte-p 32 (+ (svex-eval base env) bit n))
                (bitp (svex-eval en env)))
           (equal (svex-eval (ts-row-read-lanes n bit base en raw q) env)
                  (if (equal (svex-eval en env) 1)
                      (4vec-part-select (+ (svex-eval base env) bit) n (svex-eval raw env))
                    (4vec-part-select bit n (svex-eval q env)))))
  :hints (("Goal" :induct (ts-row-read-lanes n bit base en raw q)
           :in-theory (e/d (ts-row-read-lanes ts-row-eval-enabled-lane
                            ts-row-eval-hold-shift ts-row-eval-concat-one-lane
                            ts-row-split-four-valued-slice ts-row-numeric-address-of-lane
                            ts-row-concat-held-shift ts-row-concat-zero-offset-hold
                            ts-row-empty-slice unsigned-byte-p integer-range-p)
                           (ts-row-bit-address svex-eval svex-eval-of-svex-call
                            svex-eval-when-fncall 4vec-part-select 4vec-concat)))))

; Reuse the certified 32-bit Gowin write-lane permutation.
(defthmd ts-row-install-index-agrees-with-native-index
  (equal (svex-eval (ts-row-bit-address base offset) env)
         (s14-scratch-address-plus-offset (svex-eval base env) offset))
  :hints (("Goal" :in-theory (enable ts-row-bit-address s14-scratch-address-plus-offset
                                    svex-eval svexlist-eval svex-apply))))

(defthmd ts-row-install-lanes-denote-native-writes
  (equal (svex-eval (ts-row-install-lanes n base lanes old) env)
         (s14-scratch-applied-write-values n 32 (svex-eval base env) lanes (svex-eval old env) env))
  :hints (("Goal" :induct (ts-row-install-lanes n base lanes old)
           :in-theory (e/d (ts-row-install-lanes s14-scratch-applied-write-values s14-scratch-lane-offset
                            ts-row-install-index-agrees-with-native-index svex-eval svexlist-eval svex-apply)
                           (4vec-part-install)))))

(defthmd ts-row-install-alters-one-address
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off)
                (equal (svex-eval base env) (* 32 row)))
           (equal (s14-scratch-vector-bit 16384 (+ (* 32 probe) off)
                    (svex-eval (ts-row-install-lanes 32 base lanes old) env))
                  (if (equal probe row)
                      (4vec-concat 1 (svex-eval (nth off lanes) env) 0)
                    (s14-scratch-vector-bit 16384 (+ (* 32 probe) off) (svex-eval old env)))))
  :hints (("Goal" :use ((:instance s14-any-native-block-write-changes-only-its-own-address-at-every-lane
                                    (w 32) (slot row) (raw (svex-eval old env)))
                         (:instance ts-row-install-lanes-denote-native-writes (n 32)))
           :in-theory (e/d (s14-native-scratch-cell-limit s14-scratch-block-widthp s14-scratch-logical-rowp
                            s14-scratch-word-address s14-scratch-row-base unsigned-byte-p)
                           (s14-scratch-vector-bit svex-eval s14-scratch-applied-write-values))
           :do-not-induct t)))

; Relate each enabled port to the actual state change on its two-phase clock.
(defun ts-row-port-enable-form (plane writep)
  (ts-row-pre-contact-term (concatenate 'string "row_memory_" (str::natstr plane)
                                        (if writep "_CEA" "_CEB"))))

(defun ts-row-port-base-form (plane writep)
  (svex-call 'concat (list 5 0 (ts-row-pack-bits
                               (ts-row-contact-bits 9 plane (if writep "ADA" "ADB") 0)))))

(defun ts-row-delayed-word (plane name)
  (svex-var (s14-public-register-key (ts-row-state-path plane name))))

(defthm ts-row-eval-variable-word
  (equal (svex-eval (ts-row-delayed-word plane name) env)
         (svex-env-lookup (s14-public-register-key (ts-row-state-path plane name)) env))
  :hints (("Goal" :in-theory (enable ts-row-delayed-word svex-eval))))

(defthmd ts-row-eval-constant-width-concat
  (implies (natp width)
           (equal (svex-eval (svex-call 'concat (list width low high)) env)
                  (4vec-concat width (svex-eval low env) (svex-eval high env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply))))

(defthmd ts-row-eval-enabled-expression
  (implies (bitp (svex-eval en env))
           (equal (svex-eval (svex-call '?* (list en then else)) env)
                  (if (equal (svex-eval en env) 1) (svex-eval then env) (svex-eval else env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*))))

(defthmd ts-row-write-syntax-denotes-the-port
  (let* ((en (ts-row-port-enable-form plane t))
         (base (ts-row-port-base-form plane t))
         (data (ts-row-contact-bits 32 plane "DI" 0))
         (old (ts-row-delayed-word plane "ram_MEM")))
    (implies (bitp (svex-eval en env))
             (equal (svex-eval (ts-row-expected-write plane) env)
                    (4vec-concat 16384
                                  (if (equal (svex-eval en env) 1)
                                      (svex-eval (ts-row-install-lanes 32 base data old) env)
                                    (svex-eval old env)) 0))))
  :hints (("Goal" :in-theory (e/d (ts-row-expected-write ts-row-port-enable-form ts-row-port-base-form
                                   ts-row-delayed-word s14-public-register-key svex-rewrite-top-correct
                                   ts-row-eval-constant-width-concat ts-row-eval-enabled-expression
                                   ts-row-eval-of-integer)
                                  (ts-row-pre-contact-term ts-row-contact-bits ts-row-pack-bits ts-row-install-lanes
                                   ts-row-state-path svex-eval svex-eval-when-fncall svex-eval-of-svex-call)))))

(defthmd ts-row-read-syntax-denotes-the-port
  (let* ((en (ts-row-port-enable-form plane nil))
         (base (ts-row-port-base-form plane nil))
         (old (ts-row-delayed-word plane "ram_MEM"))
         (q (ts-row-delayed-word plane "bp_reg_sync")))
    (implies (and (bitp (svex-eval en env)) (natp (svex-eval base env))
                  (unsigned-byte-p 32 (+ 32 (svex-eval base env))))
             (equal (svex-eval (ts-row-expected-read plane) env)
                    (4vec-concat 32
                     (if (equal (svex-eval en env) 1)
                         (4vec-part-select (svex-eval base env) 32
                                           (4vec-concat 16384 (svex-eval old env) (4vec-x)))
                       (4vec-part-select 0 32 (svex-eval q env))) 0))))
  :hints (("Goal" :in-theory (e/d (ts-row-expected-read ts-row-port-enable-form ts-row-port-base-form
                                   ts-row-delayed-word s14-public-register-key svex-rewrite-top-correct
                                   ts-row-eval-constant-width-concat ts-row-read-lanes-form-selected-slice
                                   ts-row-eval-of-integer)
                                  (ts-row-pre-contact-term ts-row-contact-bits ts-row-pack-bits ts-row-read-lanes
                                   ts-row-state-path svex-eval svex-eval-when-fncall svex-eval-of-svex-call)))))

(defthmd ts-row-mutable-registers-have-no-static-bindings
  (implies (and (member-equal plane '(0 1)) (member-equal name '("ram_MEM" "bp_reg_sync")))
           (let ((key (s14-public-register-key (ts-row-state-path plane name))))
             (and (not (svex-env-boundp key (caddr (ts-machine-tables))))
                  (not (svex-env-boundp key '(("service_rst_n" . 0) ("uart_rx_d" . 0)))))))
  :hints (("Goal" :cases ((equal plane 0) (equal name "ram_MEM"))
           :in-theory (union-theories '((:e ts-machine-tables) (:e ts-row-state-path)
                 (:e s14-public-register-key) (:e svex-env-boundp) member-equal (:e member-equal)
                 (:e car) (:e cdr) (:e equal))
                 (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-lookup-of-binding
  (equal (svex-env-lookup key (cons (cons name word) env))
         (if (and (svar-p name) (equal (svar-fix key) name))
             (4vec-fix word)
           (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix))))

(defthmd ts-row-old-plane-word
  (implies (and (member-equal plane '(0 1)) (member-equal name '("ram_MEM" "bp_reg_sync")))
           (equal (svex-eval (ts-row-delayed-word plane name) (ts-row-edge-env rst rx prior))
                  (svex-env-lookup (s14-public-register-key (ts-row-state-path plane name)) prior)))
  :hints (("Goal" :use ts-row-mutable-registers-have-no-static-bindings
           :cases ((equal plane 0) (equal name "ram_MEM"))
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        ts-row-eval-variable-word svex-env-lookup-of-append
                                        (:e s14-public-register-key) (:e ts-row-state-path)
                                        (:e svar-p) (:e svar-fix) (:e equal) member-equal (:e member-equal))
                                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-word-ignores-upper-end-of-physical-plane
  (implies (unsigned-byte-p 9 row)
           (equal (4vec-concat 32 (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word (4vec-x))) 0)
                  (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-row-base-is-an-eligible-read-address
  (implies (unsigned-byte-p 9 row)
           (and (natp (* 32 row)) (unsigned-byte-p 32 (+ 32 (* 32 row)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-row-read-clock-captures-the-addressed-pre-edge-word
  (let* ((env (ts-row-edge-env rst rx prior))
         (key (s14-public-register-key (ts-row-state-path plane "ram_MEM")))
         (read-key (s14-public-register-key (ts-row-state-path plane "bp_reg_sync"))))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                  (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))
             (equal (svex-env-lookup read-key (mv-nth 0 (ts-machine-rise prior (list rst rx))))
                    (4vec-part-select (* 32 row) 32 (svex-env-lookup key prior)))))
  :hints (("Goal" :use (ts-row-base-is-an-eligible-read-address
                         (:instance ts-row-port-form-denotes-actual-observed-clock (writep nil))
                         (:instance ts-row-read-syntax-denotes-the-port (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-row-old-plane-word (name "ram_MEM"))
                         (:instance ts-row-word-ignores-upper-end-of-physical-plane
                                    (word (svex-eval (ts-row-delayed-word plane "ram_MEM")
                                                     (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '((:e bitp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-plane-bit-ignores-upper-framing
  (implies (unsigned-byte-p 14 index)
           (equal (s14-scratch-vector-bit 16384 index (4vec-concat 16384 word 0))
                  (s14-scratch-vector-bit 16384 index word)))
  :hints (("Goal" :in-theory (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext
                                   4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                                   bitops::logbitp-of-logapp-split unsigned-byte-p)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-row-probe-lane-is-in-range
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 5 off))
           (unsigned-byte-p 14 (+ (* 32 row) off)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-row-write-clock-changes-only-the-addressed-row
  (let* ((env (ts-row-edge-env rst rx prior))
         (key (s14-public-register-key (ts-row-state-path plane "ram_MEM")))
         (enabled (svex-eval (ts-row-port-enable-form plane t) env))
         (index (+ (* 32 probe) off)))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)) (bitp enabled)
                  (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off)
                  (implies (equal enabled 1)
                           (and (unsigned-byte-p 9 row)
                                (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row)))))
             (equal (s14-scratch-vector-bit 16384 index
                      (svex-env-lookup key (mv-nth 0 (ts-machine-rise prior (list rst rx)))))
                    (if (and (equal enabled 1) (equal probe row))
                        (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) env) 0)
                      (s14-scratch-vector-bit 16384 index (svex-env-lookup key prior))))))
  :hints (("Goal" :use ((:instance ts-row-probe-lane-is-in-range (row probe))
                         (:instance ts-row-plane-bit-ignores-upper-framing
                                    (index (+ (* 32 probe) off))
                                    (word (svex-eval (ts-row-delayed-word plane "ram_MEM")
                                                     (ts-row-edge-env rst rx prior))))
                         (:instance ts-row-plane-bit-ignores-upper-framing
                                    (index (+ (* 32 probe) off))
                                    (word (svex-eval (ts-row-install-lanes
                                                      32 (ts-row-port-base-form plane t)
                                                      (ts-row-contact-bits 32 plane "DI" 0)
                                                      (ts-row-delayed-word plane "ram_MEM"))
                                                     (ts-row-edge-env rst rx prior))))
                         (:instance ts-row-port-form-denotes-actual-observed-clock (writep t))
                         (:instance ts-row-write-syntax-denotes-the-port (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-row-old-plane-word (name "ram_MEM"))
                         (:instance ts-row-install-alters-one-address
                                    (env (ts-row-edge-env rst rx prior))
                                    (base (ts-row-port-base-form plane t))
                                    (old (ts-row-delayed-word plane "ram_MEM"))
                                    (lanes (ts-row-contact-bits 32 plane "DI" 0))))
           :in-theory (union-theories '((:e bitp) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Fold the actual clocked write ports before sampling the addressed read.
(defun ts-row-state-after (prior pins)
  (mv-let (next pre post) (ts-machine-rise prior (list (car pins) (cadr pins)))
    (declare (ignore pre post))
    next))

(defun ts-row-replay (history prior)
  (if (endp history) prior
    (ts-row-replay (cdr history) (ts-row-state-after prior (car history)))))

(defun ts-row-ready-writes (plane history prior)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-row-port-enable-form plane t) env))
           (base (svex-eval (ts-row-port-base-form plane t) env)))
      (and (bitp (car pins)) (bitp (cadr pins)) (bitp enable)
           (or (equal enable 0)
               (and (unsigned-byte-p 9 (logtail 5 base))
                    (equal base (* 32 (logtail 5 base)))))
           (ts-row-ready-writes plane (cdr history) (ts-row-state-after prior pins))))))

(defun ts-row-last-lane-write (plane probe off history prior held)
  (if (endp history) held
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-row-port-enable-form plane t) env))
           (base (svex-eval (ts-row-port-base-form plane t) env))
           (write-hits (and (eql enable 1) (equal (logtail 5 base) probe)))
           (value (if write-hits
                      (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) env) 0)
                    held)))
      (ts-row-last-lane-write plane probe off (cdr history)
                              (ts-row-state-after prior pins) value))))

(defund ts-row-state-lane (plane row off prior)
  (s14-scratch-vector-bit 16384 (+ (* 32 row) off)
     (svex-env-lookup (s14-public-register-key (ts-row-state-path plane "ram_MEM")) prior)))

(defthmd ts-row-lane-after-a-finite-prefix-is-its-last-physical-write
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 probe)
                (unsigned-byte-p 5 off) (ts-row-ready-writes plane history prior))
           (equal (ts-row-state-lane plane probe off (ts-row-replay history prior))
                  (ts-row-last-lane-write plane probe off history prior
                                          (ts-row-state-lane plane probe off prior))))
  :hints (("Goal" :induct (ts-row-replay history prior)
           :in-theory (union-theories '(ts-row-replay ts-row-ready-writes ts-row-last-lane-write)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use
           ((:instance ts-row-write-clock-changes-only-the-addressed-row
                       (rst (caar history)) (rx (cadar history))
                       (row (logtail 5 (svex-eval (ts-row-port-base-form plane t)
                                                  (ts-row-edge-env (caar history) (cadar history) prior))))))
           :in-theory (union-theories '(ts-row-replay ts-row-ready-writes ts-row-last-lane-write
                                       ts-row-state-lane ts-row-state-after (:e bitp) (:e equal) (:e cdr) (:e car)
                                       (:e consp) (:e mv-nth) (:e zp) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd ts-row-lane-of-read-word-is-the-physical-memory-bit
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 5 off))
           (equal (4vec-part-select off 1 (4vec-part-select (* 32 row) 32 word))
                  (s14-scratch-vector-bit 16384 (+ (* 32 row) off) word)))
  :hints (("Goal" :in-theory (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext
                                   4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                                   bitops::logbitp-of-logapp-split unsigned-byte-p)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-row-read-of-finite-prefix-captures-the-latest-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (env (ts-row-edge-env rst rx before))
         (read-key (s14-public-register-key (ts-row-state-path plane "bp_reg_sync"))))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 5 off)
                  (ts-row-ready-writes plane prefix prior)
                  (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))
             (equal (4vec-part-select off 1
                      (svex-env-lookup read-key (mv-nth 0 (ts-machine-rise before (list rst rx)))))
                    (ts-row-last-lane-write plane row off prefix prior
                                            (ts-row-state-lane plane row off prior)))))
  :hints (("Goal" :use ((:instance ts-row-read-clock-captures-the-addressed-pre-edge-word
                                   (prior (ts-row-replay prefix prior)))
                         (:instance ts-row-lane-after-a-finite-prefix-is-its-last-physical-write
                                    (history prefix) (probe row))
                         (:instance ts-row-lane-of-read-word-is-the-physical-memory-bit
                                    (word (svex-env-lookup
                                           (s14-public-register-key (ts-row-state-path plane "ram_MEM"))
                                           (ts-row-replay prefix prior)))))
           :in-theory (union-theories '(ts-row-state-lane) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Bind each of the 64 named memory output pins to its fitted read register.
(defun ts-row-do-pin (plane off)
  (ts-row-pre-contact-term (ts-row-contact-name plane "DO" off)))

(defun ts-row-do-expected (plane off)
  (let ((q (ts-row-delayed-word plane "bp_reg_sync")))
    (svex-call 'concat (list 1 (if (zp off) q (svex-call 'rsh (list off q))) 0))))

(defun ts-row-do-pins-are-latched-bits (plane n)
  (if (zp n) t
    (and (equal (ts-row-do-pin plane (1- n)) (ts-row-do-expected plane (1- n)))
         (ts-row-do-pins-are-latched-bits plane (1- n)))))

(defthmd ts-row-do-pin-count-implies-one-match
  (implies (and (ts-row-do-pins-are-latched-bits plane n) (natp n) (natp off) (< off n))
           (equal (ts-row-do-pin plane off) (ts-row-do-expected plane off)))
  :hints (("Goal" :induct (ts-row-do-pins-are-latched-bits plane n)
           :in-theory (enable ts-row-do-pins-are-latched-bits))))

(defthmd ts-row-do-lanes-are-the-registered-output-bits
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 5 off))
           (equal (ts-row-do-pin plane off) (ts-row-do-expected plane off)))
  :hints (("Goal" :cases ((equal plane 0))
           :use ((:instance ts-row-do-pin-count-implies-one-match (n 32)))
           :in-theory (union-theories '(member-equal (:e member-equal)
                                        (:e ts-row-do-pins-are-latched-bits)
                                        unsigned-byte-p integer-range-p (:e expt)
                                        (:compound-recognizer acl2::natp-compound-recognizer))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-concat-zero-above-the-bit-is-zero-extension
  (equal (4vec-concat 1 word 0) (4vec-zero-ext 1 word))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 2vec-p 2vec->val))))

(defthmd ts-row-do-expected-denotes-one-bit
  (implies (natp off)
           (equal (svex-eval (ts-row-do-expected plane off) env)
                  (4vec-part-select off 1 (svex-eval (ts-row-delayed-word plane "bp_reg_sync") env))))
  :hints (("Goal" :in-theory (e/d (ts-row-do-expected ts-row-eval-constant-width-concat
                                   ts-row-eval-hold-shift ts-row-concat-zero-above-the-bit-is-zero-extension
                                   ts-row-low-bit-of-shift ts-row-low-bit-without-shift)
                                  (ts-row-eval-variable-word ts-row-delayed-word svex-eval
                                   svex-eval-of-svex-call svex-eval-when-fncall
                                   4vec-zero-ext 4vec-concat 4vec-part-select))
           :do-not-induct t)))

(defthmd ts-row-do-pin-denotes-the-registered-read-bit
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 5 off))
           (equal (svex-eval (ts-row-do-pin plane off) (ts-row-edge-env rst rx prior))
                  (4vec-part-select off 1
                    (svex-env-lookup (s14-public-register-key (ts-row-state-path plane "bp_reg_sync")) prior))))
  :hints (("Goal" :use ((:instance ts-row-old-plane-word (name "bp_reg_sync"))
                         ts-row-do-lanes-are-the-registered-output-bits
                         (:instance ts-row-do-expected-denotes-one-bit (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '((:e member-equal) unsigned-byte-p integer-range-p
                                        (:compound-recognizer acl2::natp-compound-recognizer))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-row-do-pin-after-read-gives-the-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (env (ts-row-edge-env rst rx before))
         (after (ts-row-state-after before (list rst rx))))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 5 off)
                  (ts-row-ready-writes plane prefix prior)
                  (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))
             (equal (svex-eval (ts-row-do-pin plane off) (ts-row-edge-env next-rst next-rx after))
                    (ts-row-last-lane-write plane row off prefix prior
                                            (ts-row-state-lane plane row off prior)))))
  :hints (("Goal" :use (ts-row-read-of-finite-prefix-captures-the-latest-physical-write
                        (:instance ts-row-do-pin-denotes-the-registered-read-bit
                                   (rst next-rst) (rx next-rx)
                                   (prior (ts-row-state-after (ts-row-replay prefix prior) (list rst rx)))))
           :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
