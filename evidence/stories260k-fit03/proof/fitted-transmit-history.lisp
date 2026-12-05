(in-package "SV")
(include-book "fitted-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-compact-serializer" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

; Match the serializer and UART registers against their original clocked equations.

(defun ts-tx-fields () (append *s14-public-serializer-state* *s14-public-tx-state*))
(defun ts-tx-field (slot nextp)
  (let* ((field (nth slot (ts-tx-fields)))
         (name (cadr field))
         (raw (s14-public-limit-term (caddr field)
                    (if nextp (ts-row-fitted-state-form name) (svex-var (s14-public-register-key name))))))
    (case (cadddr field)
      (:status (s14-public-status-byte raw nil))
      (:stop (svex-call 'bitor (list 512 raw)))
      (otherwise raw))))
(defun ts-tx-fields-at (slots nextp)
  (if (endp slots) nil (cons (ts-tx-field (car slots) nextp) (ts-tx-fields-at (cdr slots) nextp))))
(defun ts-tx-ready-form () (s14-public-limit-term 1 (svex-call 'bitnot (list (ts-tx-field 9 nil)))))
(defun ts-tx-token-form ()
  (svex-call '?* (list (ts-row-pre-contact-term "commit") (ts-cdf-tape-payload)
                  (svex-call '?* (list (ts-row-pre-contact-term "seed_write") 2 0)))))
(defun ts-tx-reply-terms ()
  (append (ts-tx-fields-at '(0 1 2 3 4 5) nil)
          (list (ts-packet-model-connected-equation 0)
                (s14-public-status-byte (ts-packet-model-connected-equation 9) nil)
                (ts-tx-token-form) (ts-tx-ready-form) (ts-row-pre-contact-term "reset_n"))))
(defun ts-tx-serializer-subst () (pairlis$ *s14-reply-signals* (ts-tx-reply-terms)))
(defun ts-tx-unit-subst ()
  (let* ((ports (svexlist-subst *s14-tx-child-eqs* (ts-tx-serializer-subst)))
         (rst (ts-row-pre-contact-term "reset_n")))
    (append (list (cons "clk" 1) (s14-old-pin "clk" 0) (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
                  (s14-old-pin "byte_valid_i" (car ports)) (s14-old-pin "byte_i" (cadr ports)))
            (s14-delay-vars (pairlis$ (strip-cars *s14-tx-fields*) (ts-tx-fields-at '(6 7 8 9) nil))))))
(defun ts-tx-model-equation (slot)
  (if (< slot 6)
      (svex-subst (nth slot *s14-compact-serializer-eqs*) (ts-tx-serializer-subst))
    (svex-subst (nth (- slot 6) *s14-tx-regs*) (ts-tx-unit-subst))))
(defun ts-tx-clock-guard (term)
  (ts-packet-model-clock-guard
   (ts-product-clock-guarded '(1 3 8 8 1 8 8 4 10 1 1)
     (append (ts-tx-fields-at '(0 1 2 3 4 5 6 7 8 9) nil) (list (ts-uart-reset-memory))) term)))
(defun ts-tx-check (slot name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-tx-clock-guard (ts-tx-field slot t)))
       (rhs (ts-tx-clock-guard (ts-tx-model-equation slot)))
       (diff (s14-public-bit-difference lhs rhs))
       (pf (s14-public-proof-for-difference diff nil)))
    (value `(defthmd ,name
       (equal (svex-eval (ts-tx-clock-guard (ts-tx-field ,slot t)) env)
              (svex-eval (ts-tx-clock-guard (ts-tx-model-equation ,slot)) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                          (lhs (ts-tx-clock-guard (ts-tx-field ,slot t)))
                          (rhs (ts-tx-clock-guard (ts-tx-model-equation ,slot)))
                          (masks nil) (proof ',pf)))
               :in-theory (union-theories '((:e ts-tx-clock-guard) (:e ts-tx-field) (:e ts-tx-model-equation)
                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                      ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
               :do-not '(preprocess) :do-not-induct t))))))

(make-event (ts-tx-check 0 'ts-tx-fitted-sending-matches-the-serial-model state))
(make-event (ts-tx-check 1 'ts-tx-fitted-reply-index-matches-the-serial-model state))
(make-event (ts-tx-check 2 'ts-tx-fitted-reply-kind-matches-the-serial-model state))
(make-event (ts-tx-check 3 'ts-tx-fitted-reply-low-matches-the-serial-model state))
(make-event (ts-tx-check 4 'ts-tx-fitted-reply-high-matches-the-serial-model state))
(make-event (ts-tx-check 5 'ts-tx-fitted-reply-crc-matches-the-serial-model state))
(make-event (ts-tx-check 6 'ts-tx-fitted-baud-counter-matches-the-serial-model state))
(make-event (ts-tx-check 7 'ts-tx-fitted-bit-index-matches-the-serial-model state))
(make-event (ts-tx-check 8 'ts-tx-fitted-shift-register-matches-the-serial-model state))
(make-event (ts-tx-check 9 'ts-tx-fitted-busy-matches-the-serial-model state))

; Evaluate the ten clock equations in their source environments.

(defun ts-tx-view (nextp env)
  (list (svexlist-eval (ts-tx-fields-at '(0 1 2 3 4 5) nextp) env)
        (svexlist-eval (ts-tx-fields-at '(6 7 8 9) nextp) env)))
(defund ts-tx-control-values (env)
  (ts-product-clock-defined-operands-p '(1 3 8 8 1 8 8 4 10 1 1)
     (append (ts-tx-fields-at '(0 1 2 3 4 5 6 7 8 9) nil) (list (ts-uart-reset-memory))) env))
(defund ts-tx-clock-defined-p (env)
  (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env) (ts-tx-control-values env)))
(defthmd ts-tx-clock-assumptions-enable-the-gate-check
  (implies (ts-tx-clock-defined-p env) (equal (svex-eval (ts-tx-clock-guard word) env) (svex-eval word env)))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-clock-defined-p ts-tx-control-values ts-tx-clock-guard
                        ts-packet-model-typed-fields-enable-the-circuit-check ts-product-clock-defined-operands-select-the-term)
                        (theory 'minimal-theory)))))
(defthmd ts-tx-nth-evaluation
  (implies (< (nfix n) (len terms))
    (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
  :hints (("Goal" :induct (nth n terms) :in-theory (e/d (svexlist-eval nth len nfix) (svex-eval)))))
(defthmd ts-tx-paired-inputs-evaluate-in-order
  (implies (and (svarlist-p keys) (equal (len keys) (len terms)))
           (equal (svex-alist-eval (pairlis$ keys terms) env) (pairlis$ keys (svexlist-eval terms env))))
  :hints (("Goal" :induct (pairlis$ keys terms) :in-theory (e/d (svarlist-p pairlis$ svex-alist-eval svexlist-eval len) (svex-eval)))))
(defun ts-tx-events (env)
  (list (svex-eval (ts-packet-model-connected-equation 0) env)
        (svex-eval (s14-public-status-byte (ts-packet-model-connected-equation 9) nil) env)
        (svex-eval (ts-tx-token-form) env)))
(defun ts-tx-reset (env) (svex-eval (ts-row-pre-contact-term "reset_n") env))
(defun ts-tx-ready (env) (svex-eval (ts-tx-ready-form) env))
(defund ts-tx-reply-env (env)
  (pairlis$ *s14-reply-signals* (append (car (ts-tx-view nil env)) (ts-tx-events env)
                                        (list (ts-tx-ready env) (ts-tx-reset env)))))
(defthmd ts-tx-service-substitution-gives-the-clock-inputs
  (equal (svex-alist-eval (ts-tx-serializer-subst) env) (ts-tx-reply-env env))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-serializer-subst ts-tx-reply-env ts-tx-reply-terms ts-tx-events
                   ts-tx-view ts-tx-ready ts-tx-reset ts-tx-fields-at svexlist-eval svex-alist-eval pairlis$ binary-append
                   car-cons cdr-cons (:e svar-p) (:e svar-fix) (:e consp) (:e binary-append) (:e car) (:e cdr)
                   (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-child-ports-are-the-source-enable-and-byte
  (equal (svexlist-eval (svexlist-subst *s14-tx-child-eqs* (ts-tx-serializer-subst)) env)
         (svexlist-eval *s14-tx-child-eqs* (ts-tx-reply-env env)))
  :hints (("Goal" :in-theory (union-theories '(svexlist-eval-of-svexlist-subst ts-tx-service-substitution-gives-the-clock-inputs)
                                             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defund ts-tx-unit-env (env)
  (let* ((ports (svexlist-eval *s14-tx-child-eqs* (ts-tx-reply-env env))) (rst (ts-tx-reset env)))
    (append (list (cons "clk" 1) (s14-old-pin "clk" 0) (cons "rst_n" rst) (s14-old-pin "rst_n" rst)
                  (s14-old-pin "byte_valid_i" (car ports)) (s14-old-pin "byte_i" (cadr ports)))
            (s14-field-env *s14-tx-fields* (cadr (ts-tx-view nil env))))))
(defthmd ts-tx-unit-substitution-gives-the-clock-inputs
  (equal (svex-alist-eval (ts-tx-unit-subst) env) (ts-tx-unit-env env))
  :hints (("Goal" :use (ts-tx-child-ports-are-the-source-enable-and-byte)
           :in-theory (union-theories '(ts-tx-unit-subst ts-tx-unit-env ts-tx-reset ts-tx-view ts-tx-fields-at
                 svex-eval-of-svex-subst ts-tx-service-substitution-gives-the-clock-inputs s14-delay-vars s14-field-env svex-alist-eval svexlist-eval s14-old-pin svexlist-subst
                 pairlis$ binary-append ts-row-eval-of-integer
                 car-cons cdr-cons (:e strip-cars) (:e svar) (:e svar-p) (:e svar-fix) (:e integerp) (:e consp) (:e binary-append)
                 (:e car) (:e cdr) (:e endp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-tx-model-view (env)
  (list (svexlist-eval *s14-compact-serializer-eqs* (ts-tx-reply-env env))
        (svexlist-eval *s14-tx-regs* (ts-tx-unit-env env))))
(defthmd ts-tx-each-model-equation-selects-one-source-word
  (implies (member-equal slot '(0 1 2 3 4 5 6 7 8 9))
           (equal (svex-eval (ts-tx-model-equation slot) env)
                  (if (< slot 6) (nth slot (car (ts-tx-model-view env)))
                    (nth (- slot 6) (cadr (ts-tx-model-view env))))))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-model-equation ts-tx-model-view ts-tx-nth-evaluation
                ts-tx-service-substitution-gives-the-clock-inputs ts-tx-unit-substitution-gives-the-clock-inputs
                svex-eval-of-svex-subst member-equal car-cons cdr-cons (:e len) (:e nfix) (:e <) (:e binary-+)
                (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Connect the ten fitted writes to the actual transmit pin.

(defthmd ts-tx-all-ten-registers-follow-the-source-clock
  (implies (ts-tx-clock-defined-p env) (equal (ts-tx-view t env) (ts-tx-model-view env)))
  :hints (("Goal" :use (ts-tx-fitted-sending-matches-the-serial-model
                    ts-tx-fitted-reply-index-matches-the-serial-model
                    ts-tx-fitted-reply-kind-matches-the-serial-model
                    ts-tx-fitted-reply-low-matches-the-serial-model
                    ts-tx-fitted-reply-high-matches-the-serial-model
                    ts-tx-fitted-reply-crc-matches-the-serial-model
                    ts-tx-fitted-baud-counter-matches-the-serial-model
                    ts-tx-fitted-bit-index-matches-the-serial-model
                    ts-tx-fitted-shift-register-matches-the-serial-model
                    ts-tx-fitted-busy-matches-the-serial-model
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 0))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 1))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 2))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 3))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 4))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 5))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 6))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 7))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 8))
                   (:instance ts-tx-each-model-equation-selects-one-source-word (slot 9)))
     :in-theory (union-theories '(ts-tx-clock-assumptions-enable-the-gate-check ts-tx-view ts-tx-fields-at
          ts-tx-model-view svexlist-eval nth member-equal car-cons cdr-cons (:e nth) (:e zp) (:e binary-+) (:e <)
          (:e consp) (:e endp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-tx-wire-form ()
  (svex-subst (cadr *s14-tx-outputs*) (pairlis$ (strip-cars *s14-tx-fields*) (ts-tx-fields-at '(6 7 8 9) t))))
(make-event
  (b* ((l (ts-tx-clock-guard (ts-machine-post-equation "uart_tx")))
       (r (ts-tx-clock-guard (ts-tx-wire-form)))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
    (value `(defthmd ts-tx-actual-pad-is-the-source-serial-output
             (equal (svex-eval (ts-tx-clock-guard (ts-machine-post-equation "uart_tx")) env)
                    (svex-eval (ts-tx-clock-guard (ts-tx-wire-form)) env))
             :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                           (lhs (ts-tx-clock-guard (ts-machine-post-equation "uart_tx")))
                           (rhs (ts-tx-clock-guard (ts-tx-wire-form))) (masks nil) (proof ',pf)))
                      :in-theory (union-theories '((:e ts-tx-clock-guard) (:e ts-machine-post-equation) (:e ts-tx-wire-form)
                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                      ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
                      :do-not '(preprocess) :do-not-induct t))))))
(defthmd ts-tx-source-words-drive-the-wire
  (equal (svex-eval (ts-tx-wire-form) env) (s14-wire-level (ts-tx-view t env)))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-wire-form ts-tx-view s14-wire-level s14-tx-outputs
                svex-eval-of-svex-subst ts-tx-paired-inputs-evaluate-in-order svexlist-eval ts-tx-fields-at
                (:e strip-cars) (:e svarlist-p) len car-cons cdr-cons (:e car) (:e cdr) (:e endp)
                (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-each-observed-wire-bit-comes-from-the-source-clock
  (let ((env (ts-row-edge-env rst rx prior)))
    (implies (and (bitp rst) (bitp rx) (ts-tx-clock-defined-p env))
      (equal (svex-env-lookup "uart_tx" (mv-nth 2 (ts-machine-rise prior (list rst rx))))
             (s14-wire-level (ts-tx-model-view env)))))
  :hints (("Goal" :use ((:instance ts-tx-actual-pad-is-the-source-serial-output (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-machine-post-equation-denotes-actual-observed-clock (reset rst) (name "uart_tx")))
           :in-theory (union-theories '(ts-row-edge-env ts-tx-source-words-drive-the-wire
                  ts-tx-all-ten-registers-follow-the-source-clock ts-tx-clock-assumptions-enable-the-gate-check)
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Identify the packet decision and the UART ready signal.

(defthmd ts-tx-reply-and-kind-are-parser-outputs
  (implies (member-equal column '(0 9))
           (equal (svex-eval (ts-packet-model-connected-equation column) env) (nth column (ts-packet-model-edge-cut env))))
  :hints (("Goal" :in-theory (union-theories '(ts-packet-model-connected-equation ts-packet-model-input-names
                     ts-packet-model-ref-terms ts-packet-model-edge-cut ts-packet-model-cut-result ts-packet-model-state
                     ts-fitted-parser-edge svex-eval-of-svex-subst svex-alist-eval svexlist-eval pairlis$
                     (:e ts-parser-register-fields) ts-parser-register-forms ts-row-eval-of-integer
                     member-equal nth (:e nth) endp car-cons cdr-cons (:e zp) (:e svar-p) (:e svar-fix)
                     (:e car) (:e cdr) (:e consp) (:e integerp) (:e binary-+) (:e equal))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-tx-decoded-packet (env)
  (ts-parser-edge-spec (nth 0 (ts-packet-model-state nil env))
        (nth 1 (ts-packet-model-state nil env))
        (nth 2 (ts-packet-model-state nil env))
        (nth 3 (ts-packet-model-state nil env))
        (svex-eval (ts-settings-port 8 "rx_byte") env)
        (nth 4 (ts-packet-model-state nil env))
        (nth 6 (ts-packet-model-state nil env))
        (nth 5 (ts-packet-model-state nil env))
        0
        0
        (svex-eval (ts-row-pre-contact-term "rx_valid") env)
        (svex-eval (ts-row-pre-contact-term "sending") env)
        (svex-eval (ts-control-core-busy-form) env)
        (svex-eval (ts-row-pre-contact-term "reset_n") env)
        (svex-eval (ts-control-phase-form) env)
        (svex-eval (ts-settings-commit-row-field) env)))
(defthmd ts-tx-decoder-supplies-the-software-packet-on-this-clock
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
     (equal (ts-packet-model-edge-cut env) (ts-tx-decoded-packet env)))
  :hints (("Goal" :use (ts-packet-model-known-register-widths ts-packet-model-known-control-bits
                  (:instance ts-fitted-parser-deadline-and-status-transition
                      (index (nth 0 (ts-packet-model-state nil env)))
                      (op (nth 1 (ts-packet-model-state nil env)))
                      (low (nth 2 (ts-packet-model-state nil env)))
                      (high (nth 3 (ts-packet-model-state nil env)))
                      (rx (svex-eval (ts-settings-port 8 "rx_byte") env))
                      (crc (nth 4 (ts-packet-model-state nil env)))
                      (age (nth 6 (ts-packet-model-state nil env)))
                      (length (nth 5 (ts-packet-model-state nil env)))
                      (cached 0)
                      (status 0)
                      (valid (svex-eval (ts-row-pre-contact-term "rx_valid") env))
                      (sending (svex-eval (ts-row-pre-contact-term "sending") env))
                      (core-busy (svex-eval (ts-control-core-busy-form) env))
                      (reset-n (svex-eval (ts-row-pre-contact-term "reset_n") env))
                      (phase (svex-eval (ts-control-phase-form) env))
                      (row (svex-eval (ts-settings-commit-row-field) env))))
                  :in-theory (union-theories '(ts-packet-model-edge-cut ts-packet-model-cut-result ts-tx-decoded-packet (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-parser-response-is-a-bit
  (bitp (car (ts-parser-edge-spec index op low high byte crc age length cached status valid sending busy rst phase row)))
  :hints (("Goal" :in-theory (union-theories '(ts-parser-edge-spec car-cons bitp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-first-column-is-car
  (equal (nth 0 x) (car x)) :hints (("Goal" :in-theory (enable nth))))
(defthmd ts-tx-decoded-response-is-a-bit
  (implies (ts-tx-clock-defined-p env) (bitp (car (ts-tx-events env))))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-clock-defined-p ts-tx-events ts-tx-first-column-is-car
                    ts-tx-reply-and-kind-are-parser-outputs ts-tx-decoder-supplies-the-software-packet-on-this-clock
                    ts-tx-decoded-packet ts-tx-parser-response-is-a-bit car-cons (:e member-equal)) (theory 'minimal-theory))
                  :do-not '(preprocess) :do-not-induct t)))
(defun ts-tx-ready-source-form ()
  (svex-subst (car *s14-tx-outputs*) (pairlis$ (strip-cars *s14-tx-fields*) (ts-tx-fields-at '(6 7 8 9) nil))))
(make-event
 (b* ((l (ts-tx-ready-form)) (r (ts-tx-ready-source-form))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
   (value `(defthmd ts-tx-hardware-ready-is-the-serial-model-ready
     (equal (svex-eval (ts-tx-ready-form) env) (svex-eval (ts-tx-ready-source-form) env))
     :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                   (lhs (ts-tx-ready-form)) (rhs (ts-tx-ready-source-form)) (masks nil) (proof ',pf)))
              :in-theory (union-theories '((:e ts-tx-ready-form) (:e ts-tx-ready-source-form) (:e s14-public-bit-difference)
                        (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment)
                        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(defthmd ts-tx-ready-comes-from-the-uart-state
  (equal (ts-tx-ready env) (car (s14-tx-outputs (cadr (ts-tx-view nil env)))))
  :hints (("Goal" :use (ts-tx-hardware-ready-is-the-serial-model-ready)
             :in-theory (union-theories '(ts-tx-ready ts-tx-ready-source-form ts-tx-view s14-tx-outputs
                svex-eval-of-svex-subst ts-tx-paired-inputs-evaluate-in-order svexlist-eval ts-tx-fields-at
                (:e strip-cars) (:e svarlist-p) len car-cons cdr-cons (:e car) (:e cdr) (:e endp)
                (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Reuse the executable transmitter, including its full frame checksum.

(defthmd ts-tx-status-high-fits-a-byte
  (implies (unsigned-byte-p 1 x) (unsigned-byte-p 8 x))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd ts-tx-compact-checksum-is-the-source-checksum-in-the-real-frame
  (implies (ts-tx-clock-defined-p env)
     (equal (svexlist-eval *s14-compact-serializer-eqs* (ts-tx-reply-env env))
            (svexlist-eval *s14-serializer-eqs* (ts-tx-reply-env env))))
  :hints (("Goal" :use (ts-tx-decoded-response-is-a-bit ts-packet-model-known-control-bits
                  (:instance s14-compact-serializer-gives-all-six-original-registers
                    (sending (svex-eval (ts-tx-field 0 nil) env)) (idx (svex-eval (ts-tx-field 1 nil) env)) (kind (svex-eval (ts-tx-field 2 nil) env)) (low (svex-eval (ts-tx-field 3 nil) env)) (high (svex-eval (ts-tx-field 4 nil) env)) (crc (svex-eval (ts-tx-field 5 nil) env))
                    (reply (car (ts-tx-events env))) (nextkind (cadr (ts-tx-events env))) (tok (caddr (ts-tx-events env)))
                    (ready (ts-tx-ready env)) (rst (ts-tx-reset env))))
            :in-theory (union-theories '(ts-tx-clock-defined-p ts-tx-control-values ts-product-clock-defined-operands-p
                 ts-tx-reply-env ts-tx-events ts-tx-view ts-tx-reset ts-tx-fields-at svexlist-eval
                 ts-uart-known-bits-have-width-one ts-tx-status-high-fits-a-byte binary-append car-cons cdr-cons
                 (:e natp) (:e consp) (:e car) (:e cdr) (:e endp) (:e binary-append) (:e equal)) (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-source-clock-is-the-executable-transmit-step
  (implies (ts-tx-clock-defined-p env)
     (equal (ts-tx-model-view env)
            (s14-transmit-step (ts-tx-view nil env) (ts-tx-reset env)
                       (car (ts-tx-events env)) (cadr (ts-tx-events env)) (caddr (ts-tx-events env)))))
  :hints (("Goal" :use (ts-tx-compact-checksum-is-the-source-checksum-in-the-real-frame)
           :in-theory (union-theories '(ts-tx-model-view ts-tx-unit-env ts-tx-reply-env s14-transmit-step
                  s14-tx-next ts-tx-ready-comes-from-the-uart-state ts-tx-events ts-tx-view ts-tx-fields-at
                  svexlist-eval binary-append car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e endp)
                  (:e binary-append) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Carry the writes to the following edge and establish the reset state.

(defthmd ts-tx-encoding-preserves-equal-words
  (implies (equal (svex-eval a env1) (svex-eval b env2))
      (and (equal (svex-eval (s14-public-status-byte a nil) env1)
                  (svex-eval (s14-public-status-byte b nil) env2))
           (equal (svex-eval (svex-call 'bitor (list 512 a)) env1)
                  (svex-eval (svex-call 'bitor (list 512 b)) env2))))
  :hints (("Goal" :in-theory (union-theories '(s14-public-status-byte svex-eval-of-svex-call svexlist-eval svex-apply 4veclist-nth-safe-of-cons
         4veclist-fix 4vec-fix-of-4vec return-type-of-svex-eval.val ts-row-eval-of-integer
         car-cons cdr-cons (:e integerp) (:e consp) (:e zp) (:e fnsym-fix) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-tx-raw-field (slot nextp)
  (let* ((row (nth slot (ts-tx-fields))) (name (cadr row)))
    (s14-public-limit-term (caddr row) (if nextp (ts-row-fitted-state-form name)
                                       (svex-var (s14-public-register-key name))))))
(defthmd ts-tx-the-next-clock-reads-each-register-write
  (let ((env (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (member-equal slot '(0 1 2 3 4 5 6 7 8 9)) (bitp rst) (bitp rx))
            (equal (svex-eval (ts-tx-raw-field slot nil) after) (svex-eval (ts-tx-raw-field slot t) env))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (cadr (nth slot (ts-tx-fields))))))
           :in-theory (union-theories '(ts-tx-raw-field (:e ts-tx-fields) (:e nth) s14-public-limit-term
                           ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
                           ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append
                           ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                           (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                           (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-field-decodes-the-stored-word
  (equal (ts-tx-field slot nextp)
         (let ((raw (ts-tx-raw-field slot nextp)))
           (case (cadddr (nth slot (ts-tx-fields)))
             (:status (s14-public-status-byte raw nil)) (:stop (svex-call 'bitor (list 512 raw))) (otherwise raw))))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-field ts-tx-raw-field) (theory 'minimal-theory)))))
(defthmd ts-tx-the-next-clock-sees-each-source-word
  (let ((env (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (member-equal slot '(0 1 2 3 4 5 6 7 8 9)) (bitp rst) (bitp rx))
            (equal (svex-eval (ts-tx-field slot nil) after) (svex-eval (ts-tx-field slot t) env))))
  :hints (("Goal" :use (ts-tx-the-next-clock-reads-each-register-write
                (:instance ts-tx-encoding-preserves-equal-words (a (ts-tx-raw-field slot nil)) (b (ts-tx-raw-field slot t))
                    (env1 (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                    (env2 (ts-row-edge-env rst rx prior))))
            :in-theory (union-theories '(ts-tx-field-decodes-the-stored-word) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-tx-the-next-clock-sees-the-previous-transmitter-update
  (implies (and (bitp rst) (bitp rx))
    (equal (ts-tx-view nil (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
           (ts-tx-view t (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-tx-the-next-clock-sees-each-source-word (slot 0))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 1))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 2))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 3))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 4))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 5))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 6))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 7))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 8))
                   (:instance ts-tx-the-next-clock-sees-each-source-word (slot 9)))
        :in-theory (union-theories '(ts-tx-view ts-tx-fields-at svexlist-eval car-cons cdr-cons (:e member-equal) (:e endp) (:e consp)
                (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defund ts-tx-reset-words (serializer first-rx rst rx)
  (svexlist-mono-eval (ts-tx-fields-at (if serializer '(0 1 2 3 4 5) '(6 7 8 9)) nil)
                      (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))))
(defthmd ts-tx-minimum-reset-supplies-both-groups-of-registers
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
      (and (equal (ts-tx-reset-words t first-rx rst rx) '(0 0 0 0 0 0))
           (equal (ts-tx-reset-words nil first-rx rst rx) '(0 0 1023 0))))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e ts-tx-reset-words)) (theory 'minimal-theory)))))
(defthmd ts-tx-reset-sets-the-entire-transmitter-to-idle
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
    (equal (ts-tx-view nil (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))
           '((0 0 0 0 0 0) (0 0 1023 0))))
  :hints (("Goal" :use (ts-tx-minimum-reset-supplies-both-groups-of-registers
              (:instance ts-settings-minimum-after-reset-bounds-arbitrary-prior-state (rx first-rx))
              (:instance ts-settings-next-pin-environment-preserves-the-reset-bound
                  (lower (ts-settings-minimum-after-reset first-rx)) (actual (ts-row-state-after prior (list 0 first-rx))))
              (:instance ts-packet-model-known-word-list-survives-refinement (forms (ts-tx-fields-at '(0 1 2 3 4 5) nil))
                 (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))) (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))))
              (:instance ts-packet-model-known-word-list-survives-refinement (forms (ts-tx-fields-at '(6 7 8 9) nil))
                 (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))) (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
           :in-theory (union-theories '(ts-tx-view ts-tx-reset-words (:e integer-listp) car-cons cdr-cons)
                           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Compare every observed serial bit with an independently clocked transmitter.

(defun ts-tx-clock-inputs (pins prior)
  (if (endp pins) nil
    (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
      (cons (cons (car p) (ts-tx-events env))
            (ts-tx-clock-inputs (cdr pins) (ts-row-state-after prior p))))))
(defun ts-tx-pad-sample (prior pin)
  (b* (((mv & & post) (ts-machine-rise prior pin))) (svex-env-lookup "uart_tx" post)))
(defun ts-tx-observed-wire (pins prior)
  (if (endp pins) nil
    (cons (ts-tx-pad-sample prior (car pins)) (ts-tx-observed-wire (cdr pins) (ts-row-state-after prior (car pins))))))
(defun ts-tx-reference-next (row transmitter)
  (s14-transmit-step transmitter (car row) (cadr row) (caddr row) (cadddr row)))
(defun ts-tx-reference-wire-history (rows transmitter)
  (if (endp rows) nil
    (let ((next (ts-tx-reference-next (car rows) transmitter)))
      (cons (s14-wire-level next) (ts-tx-reference-wire-history (cdr rows) next)))))
(defun ts-tx-clock-history-p (pins prior)
  (if (endp pins) t
    (let ((p (car pins)))
      (and (bitp (car p)) (bitp (cadr p)) (ts-tx-clock-defined-p (ts-row-edge-env (car p) (cadr p) prior))
           (ts-tx-clock-history-p (cdr pins) (ts-row-state-after prior p))))))
(defthmd ts-tx-rise-uses-the-two-sampled-bits-for-the-pad
  (equal (mv-nth 2 (ts-machine-rise prior pins))
         (mv-nth 2 (ts-machine-rise prior (list (car pins) (cadr pins)))))
  :hints (("Goal" :in-theory (union-theories '(ts-machine-rise car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-tx-one-clock-supplies-the-next-transmitter-and-pad
  (let* ((rst (car pin)) (rx (cadr pin)) (env (ts-row-edge-env rst rx prior))
         (actual (ts-row-state-after prior pin)) (after (ts-row-edge-env next-rst next-rx actual))
         (next (ts-tx-reference-next (cons rst (ts-tx-events env)) transmitter)))
    (implies (and (bitp rst) (bitp rx) (ts-tx-clock-defined-p env) (equal transmitter (ts-tx-view nil env)))
      (and (equal (ts-tx-view nil after) next)
           (equal (svex-env-lookup "uart_tx" (mv-nth 2 (ts-machine-rise prior pin))) (s14-wire-level next)))))
  :hints (("Goal" :use ((:instance ts-tx-each-observed-wire-bit-comes-from-the-source-clock (rst (car pin)) (rx (cadr pin)))
                        (:instance ts-tx-the-next-clock-sees-the-previous-transmitter-update (rst (car pin)) (rx (cadr pin)))
                        (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins pin))
                        (:instance ts-tx-rise-uses-the-two-sampled-bits-for-the-pad (pins pin)))
            :in-theory (union-theories '(ts-tx-all-ten-registers-follow-the-source-clock
                  ts-tx-source-clock-is-the-executable-transmit-step ts-tx-reference-next ts-tx-reset
                  ts-rng-reset-contact-is-the-qualified-service-pin car-cons cdr-cons) (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t)))
(defun ts-tx-history-induction (pins prior transmitter)
  (if (endp pins) (list prior transmitter)
    (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
      (ts-tx-history-induction (cdr pins) (ts-row-state-after prior p)
                   (ts-tx-reference-next (cons (car p) (ts-tx-events env)) transmitter)))))
(defthmd ts-tx-register-and-pad-agreement-persists-for-every-clock
  (implies (and (ts-tx-clock-history-p pins prior)
                (equal transmitter (ts-tx-view nil (ts-row-edge-env (caar pins) (cadar pins) prior))))
           (equal (ts-tx-observed-wire pins prior)
                  (ts-tx-reference-wire-history (ts-tx-clock-inputs pins prior) transmitter)))
  :hints (("Goal" :induct (ts-tx-history-induction pins prior transmitter)
             :in-theory (union-theories '((:induction ts-tx-history-induction) ts-tx-observed-wire ts-tx-clock-inputs
                 ts-tx-reference-wire-history ts-tx-clock-history-p ts-tx-pad-sample car-cons cdr-cons endp (:e endp)) (theory 'minimal-theory))
             :do-not '(preprocess))
          ("Subgoal *1/2" :use ((:instance ts-tx-one-clock-supplies-the-next-transmitter-and-pad
                                     (pin (car pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))))))
(defthmd ts-tx-reference-supplies-every-physical-serial-bit-after-reset
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-tx-clock-history-p pins start))
             (equal (ts-tx-observed-wire pins start)
                    (ts-tx-reference-wire-history (ts-tx-clock-inputs pins start) '((0 0 0 0 0 0) (0 0 1023 0))))))
  :hints (("Goal" :cases ((consp pins))
           :use ((:instance ts-tx-register-and-pad-agreement-persists-for-every-clock
                    (prior (ts-row-state-after powerup (list 0 first-rx))) (transmitter '((0 0 0 0 0 0) (0 0 1023 0))))
                 (:instance ts-tx-reset-sets-the-entire-transmitter-to-idle (prior powerup) (rst (caar pins)) (rx (cadar pins))))
           :expand ((ts-tx-clock-history-p pins (ts-row-state-after powerup (list 0 first-rx))))
           :in-theory (union-theories '(ts-tx-observed-wire ts-tx-reference-wire-history ts-tx-clock-inputs endp (:e endp) (:e consp))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Include the serial bit on the first configured rising edge.

(defthmd ts-tx-first-required-reset-contact
  (implies (and (consp wanted) (ts-reset-contact-values-p wanted observed))
           (equal (svex-env-lookup (caar wanted) observed) (cdar wanted)))
  :hints (("Goal" :expand ((ts-reset-contact-values-p wanted observed))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-tx-reference-supplies-the-wire-from-the-first-configured-edge
  (let* ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
         (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 (ts-configured-first-rise powerup fall-first row)))))
    (implies (and (acl2::s14-pu-row-p row) (ts-tx-clock-history-p pins start))
       (equal (cons first-bit (ts-tx-observed-wire pins start))
              (cons 1 (ts-tx-reference-wire-history (ts-tx-clock-inputs pins start) '((0 0 0 0 0 0) (0 0 1023 0)))))))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                    ts-fitted-configured-startup-initializes-observed-state
                    (:instance ts-tx-first-required-reset-contact (wanted *ts-reset-post-values*)
                             (observed (mv-nth 2 (ts-configured-first-rise powerup fall-first row))))
                    (:instance ts-tx-reference-supplies-every-physical-serial-bit-after-reset
                              (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p ts-row-state-after
                    car-cons cdr-cons (:e car) (:e cdr) (:e consp) mv-nth (:e mv-nth)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
