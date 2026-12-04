; Replay all write inputs in native macro lane order against arbitrary initial
; four-valued RAM. The last actually enabled synchronous read supplies the
; complete visible response. Sampling the old addressed memory before each
; rising edge preserves the simultaneous-read/write behavior of fit14.
(in-package "SV")

(include-book "native-scratch-response-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "native-scratch-write-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (defthmd s14-scratch-runtime-var (equal (svex-eval (svex-var var) env) (svex-env-lookup var env)) :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-scratch-runtime-mux
 (equal (svex-eval (svex-call '?* (list cond a b)) env) (4vec-?* (svex-eval cond env) (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-scratch-runtime-index-eval
 (implies (natp i) (equal (svex-eval (s14-native-scratch-write-index base i) env)
                   (s14-scratch-address-plus-offset (svex-eval base env) i)))
 :hints (("Goal" :in-theory (e/d (s14-native-scratch-write-index s14-native-scratch-sdp-addr-term
 s14-scratch-address-plus-offset s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val) (4vec-concat 4vec-plus))))))

(local (defthmd s14-scratch-runtime-old-raw
 (equal (svex-eval (s14-native-scratch-raw-old bank cell w plane) (s14-public-native-base 1 rx prior))
        (s14-scratch-memory-register bank cell w plane prior))
 :hints (("Goal" :in-theory (union-theories '(s14-native-scratch-raw-old s14-scratch-memory-register
 s14-scratch-runtime-var m5d-kv-raw-previous-state-is-the-actual-delayed-register) (theory 'minimal-theory))))))

(local (defthmd s14-scratch-runtime-cell-limit-natp (natp (s14-native-scratch-cell-limit w))
 :hints (("Goal" :in-theory (enable s14-native-scratch-cell-limit)))))

(local (defthmd s14-scratch-physical-bit-limit-eval
 (implies (natp w) (equal (svex-eval (s14-public-limit-term w x) env) (4vec-concat w (svex-eval x env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-scratch-vector-bit (cap addr plane) (4vec-concat 1 (4vec-part-select addr 1 (4vec-concat cap plane (4vec-x))) 0))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-vector-look-through-plane-truncation
 (implies (and (natp cap) (natp addr) (< addr cap))
  (equal (s14-scratch-vector-bit cap addr plane)
         (4vec (logbit addr (4vec->upper plane)) (logbit addr (4vec->lower plane)))))
 :hints (("Goal" :in-theory (enable s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                    4vec-concat 2vec-p 2vec->val logbit bitops::logbitp-of-loghead-split)
                :do-not-induct t))))

(local (defthm s14-scratch-vector-low-bit (equal (loghead 1 x) (acl2::bool->bit (logbitp 0 x)))
 :hints (("Goal" :use ((:instance bitops::loghead-1-of-logtail (n 0))) :in-theory (enable logbit)))))

(local (defthmd s14-scratch-vector-one-physical-bit-after-writing-or-framing
 (implies (and (natp cap) (and (natp addr) (< addr cap)) (and (natp write) (< write cap)))
  (equal (s14-scratch-vector-bit cap addr (if enabled (4vec-part-install write 1 old di) old))
   (if (and enabled (equal addr write)) (4vec-concat 1 di 0) (s14-scratch-vector-bit cap addr old))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-vector-look-through-plane-truncation 4vec-concat 4vec-part-install
                                    4vec-rsh 4vec-shift-core 4vec-zero-ext 2vec-p 2vec->val logbit
        bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                                  (s14-scratch-vector-bit (acl2::tau-system)))
                :do-not-induct t))))

(local (defthmd s14-scratch-vector-bound-ram-bit
 (implies (and (natp cap) (natp addr) (< addr cap))
  (equal (s14-scratch-vector-bit cap addr (4vec-concat cap old 0)) (s14-scratch-vector-bit cap addr old)))
 :hints (("Goal" :in-theory (e/d (s14-scratch-vector-look-through-plane-truncation 4vec-concat logbit
                   bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split) (s14-scratch-vector-bit))))))

(defun s14-scratch-lane-offset (w n) (logxor (- w n) (- w 8)))

(defun s14-scratch-applied-write-values (n w base lanes old env)
 (if (zp n) old
   (let ((off (s14-scratch-lane-offset w n)))
    (4vec-part-install (s14-scratch-address-plus-offset base off) 1
       (s14-scratch-applied-write-values (1- n) w base lanes old env) (svex-eval (nth off lanes) env)))))

(defun s14-scratch-lanes-in-bounds (n w base cap)
 (if (zp n) t
  (let* ((off (s14-scratch-lane-offset w n)) (index (s14-scratch-address-plus-offset base off)))
   (and (natp index) (< index cap) (natp off) (s14-scratch-lanes-in-bounds (1- n) w base cap)))))

(defun s14-scratch-lane-value-at (n w base probe lanes held env)
 (if (zp n) held (let* ((off (s14-scratch-lane-offset w n)) (index (s14-scratch-address-plus-offset base off)))
    (if (equal probe index) (4vec-concat 1 (svex-eval (nth off lanes) env) 0)
        (s14-scratch-lane-value-at (1- n) w base probe lanes held env)))))

(defthmd s14-reading-a-physical-scratch-update-changes-only-the-written-lanes
 (implies (and (natp cap) (natp probe) (< probe cap) (s14-scratch-lanes-in-bounds n w base cap))
   (equal (s14-scratch-vector-bit cap probe (s14-scratch-applied-write-values n w base lanes old env))
          (s14-scratch-lane-value-at n w base probe lanes (s14-scratch-vector-bit cap probe old) env)))
 :hints (("Goal" :induct (s14-scratch-applied-write-values n w base lanes old env)
   :in-theory (e/d (s14-scratch-lane-value-at s14-scratch-applied-write-values s14-scratch-lanes-in-bounds)
       (s14-scratch-vector-bit s14-scratch-lane-offset s14-scratch-address-plus-offset 4vec-part-install 4vec-concat svex-eval)))
  ("Subgoal *1/2" :use ((:instance s14-scratch-vector-one-physical-bit-after-writing-or-framing
   (addr probe) (enabled t) (write (s14-scratch-address-plus-offset base (s14-scratch-lane-offset w n)))
   (di (svex-eval (nth (s14-scratch-lane-offset w n) lanes) env))
   (old (s14-scratch-applied-write-values (1- n) w base lanes old env)))))))

(defun s14-scratch-write-physical-address (bank w physical rx)
 (svex-eval (s14-native-scratch-labelled-base bank w) (s14-public-native-base 1 rx physical)))

(defun s14-scratch-write-physical-enable (bank physical rx) (m5d-kv-probe-bit (nth 3 (s14-native-scratch-row bank)) physical rx))

(defun s14-scratch-ordered-lane-values (n w lanes env)
 (if (zp n) nil (cons (svex-eval (nth (s14-scratch-lane-offset w n) lanes) env)
                       (s14-scratch-ordered-lane-values (1- n) w lanes env))))

(defun s14-scratch-cell-write-inputs (bank cell w plane physical rx)
 (let* ((env (s14-public-native-base 1 rx physical)) (lanes (s14-scratch-cell-lanes bank w cell nil)))
  (list (s14-scratch-write-physical-enable bank physical rx) (s14-scratch-write-physical-address bank w physical rx)
    (if (eql w 4) (list (svex-eval (nth plane lanes) env))
       (s14-scratch-ordered-lane-values w w lanes env)))))

(defun s14-scratch-replay-lane-values (n w base values old)
 (if (zp n) old
  (4vec-part-install (s14-scratch-address-plus-offset base (s14-scratch-lane-offset w n)) 1
    (s14-scratch-replay-lane-values (1- n) w base (cdr values) old) (car values))))

(defun s14-scratch-state-after-port (w command old)
 (let* ((ce (car command)) (base (cadr command)) (data (caddr command))
        (change (if (eql w 4) (4vec-part-install base 1 old (car data))
                               (s14-scratch-replay-lane-values w w base data old))))
   (4vec-concat (s14-native-scratch-cell-limit w) (4vec-?* ce change old) 0)))

(local (defthmd s14-scratch-replay-of-extracted-lanes
 (equal (s14-scratch-replay-lane-values n w base (s14-scratch-ordered-lane-values n w lanes env) old)
        (s14-scratch-applied-write-values n w base lanes old env))
 :hints (("Goal" :induct (s14-scratch-applied-write-values n w base lanes old env)
 :in-theory (e/d (s14-scratch-ordered-lane-values s14-scratch-replay-lane-values s14-scratch-applied-write-values)
  (s14-scratch-lane-offset s14-scratch-address-plus-offset svex-eval 4vec-part-install))))))

(local (defthmd s14-scratch-runtime-partinst-eval
 (equal (svex-eval (svex-call 'partinst (list index 1 old data)) env)
    (4vec-part-install (svex-eval index env) 1 (svex-eval old env) (svex-eval data env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(defun s14-scratch-valid-lane-offsets (n w)
 (if (zp n) t (and (natp (s14-scratch-lane-offset w n)) (s14-scratch-valid-lane-offsets (1- n) w))))

(local (defthmd s14-scratch-applied-byte-lane-meaning
 (implies (s14-scratch-valid-lane-offsets n w)
 (equal (svex-eval (s14-scratch-apply-byte-lanes n w base lanes old) env)
        (s14-scratch-applied-write-values n w (svex-eval base env) lanes (svex-eval old env) env)))
 :hints (("Goal" :induct (s14-scratch-applied-write-values n w raw lanes val env)
 :in-theory (e/d (s14-scratch-valid-lane-offsets s14-scratch-apply-byte-lanes s14-scratch-applied-write-values
         s14-scratch-runtime-partinst-eval s14-scratch-runtime-index-eval s14-scratch-lane-offset)
  (s14-scratch-address-plus-offset svex-eval s14-native-scratch-write-index 4vec-part-install))))))

(local (defthmd s14-scratch-width-has-good-permutation
 (implies (assoc-eq bank acl2::*s14-scratch-layout*)
   (let ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
    (or (eql w 4) (s14-scratch-valid-lane-offsets w w))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e equal) (:e s14-scratch-valid-lane-offsets)) (theory 'minimal-theory))))))

(defthmd s14-every-fitted-scratch-memory-vector-executes-its-sampled-native-port
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (cmd (s14-scratch-cell-write-inputs bank cell w plane prior rx)))
  (implies (and (bitp rx) (s14-scratch-layout-cell-ok bank cell plane))
   (equal (s14-scratch-memory-register bank cell w plane (s14-public-native-high prior 1 rx))
          (s14-scratch-state-after-port w cmd (s14-scratch-memory-register bank cell w plane prior)))))
 :hints (("Goal" :use (s14-every-live-scratch-storage-vector-is-updated-by-the-entire-labelled-physical-port
  s14-scratch-width-has-good-permutation)
 :in-theory (union-theories '(s14-scratch-memory-register s14-scratch-cell-write-inputs
    s14-scratch-write-physical-enable s14-scratch-write-physical-address s14-scratch-state-after-port
    s14-scratch-write-from-named-pins s14-scratch-applied-cell s14-scratch-replay-of-extracted-lanes
    s14-native-scratch-we m5d-kv-probe-bit s14-scratch-layout-cell-ok s14-scratch-runtime-old-raw
    s14-scratch-physical-bit-limit-eval s14-scratch-runtime-cell-limit-natp s14-scratch-runtime-mux
    s14-scratch-runtime-partinst-eval s14-scratch-applied-byte-lane-meaning
    car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-clock-captures (bank cell w plane physical rx)
 (let ((ra (s14-scratch-sampled-read-address bank w physical rx)) (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (list (s14-scratch-cell-write-inputs bank cell w plane physical rx) (s14-scratch-sampled-read-enable bank physical rx)
        (s14-scratch-visible-word bank w n t ra physical))))

(defun s14-scratch-effects-and-last-state (bank cell w plane physical pins)
 (if (endp pins) (cons nil physical)
  (let* ((pin (car pins)) (edge (s14-scratch-clock-captures bank cell w plane physical (cadr pin)))
         (after (s14-public-native-high physical (car pin) (cadr pin)))
         (tail (s14-scratch-effects-and-last-state bank cell w plane after (cdr pins))))
   (cons (cons edge (car tail)) (cdr tail)))))

(defun s14-scratch-operating-samples (pins)
 (if (endp pins) t (and (equal (caar pins) 1) (bitp (cadar pins)) (s14-scratch-operating-samples (cdr pins)))))

(defun s14-scratch-sampled-binary-reads (effects)
 (if (endp effects) t (and (bitp (cadar effects)) (s14-scratch-sampled-binary-reads (cdr effects)))))

(defun s14-scratch-replay-cell (w raw effects)
 (if (endp effects) raw
   (s14-scratch-replay-cell w (s14-scratch-state-after-port w (caar effects) raw) (cdr effects))))

(defun s14-scratch-replay-q (previous effects)
 (if (endp effects) previous
   (let ((edge (car effects))) (s14-scratch-replay-q (if (eql (cadr edge) 1) (caddr edge) previous) (cdr effects)))))

(defthmd s14-each-ordinary-memory-vector-is-determined-by-its-ordered-physical-write-history
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (run (s14-scratch-effects-and-last-state bank cell w plane prior pins)))
  (implies (and (s14-scratch-layout-cell-ok bank cell plane) (s14-scratch-operating-samples pins))
   (equal (s14-scratch-memory-register bank cell w plane (cdr run))
          (s14-scratch-replay-cell w (s14-scratch-memory-register bank cell w plane prior) (car run)))))
 :hints (("Goal" :induct (s14-scratch-effects-and-last-state bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior pins)
 :in-theory (union-theories '(s14-scratch-effects-and-last-state s14-scratch-operating-samples s14-scratch-replay-cell
   s14-scratch-clock-captures s14-every-fitted-scratch-memory-vector-executes-its-sampled-native-port
    car-cons cdr-cons endp) (theory 'minimal-theory)))))

(defthmd s14-each-ordinary-fetched-word-is-its-last-enabled-read-from-pre-edge-storage
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr r)) (n (cadddr r))
       (run (s14-scratch-effects-and-last-state bank cell w plane prior pins)))
  (implies (and r (s14-scratch-operating-samples pins) (s14-scratch-sampled-binary-reads (car run)))
   (equal (s14-scratch-visible-word bank w n nil 0 (cdr run))
          (s14-scratch-replay-q (s14-scratch-visible-word bank w n nil 0 prior) (car run)))))
 :hints (("Goal" :induct (s14-scratch-effects-and-last-state bank cell (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane prior pins)
 :in-theory (union-theories '(s14-scratch-effects-and-last-state s14-scratch-operating-samples s14-scratch-sampled-binary-reads
   s14-scratch-replay-q s14-scratch-clock-captures s14-every-fitted-scratch-registered-word-captures-the-addressed-prior-word-or-frames
   car-cons cdr-cons endp) (theory 'minimal-theory)))))
