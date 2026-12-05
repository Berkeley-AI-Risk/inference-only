(in-package "SV")
(include-book "fitted-uart-seed-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-parser"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Bind the extracted packet decoder gates to the next-state equations of the full fitted machine.

(defun ts-packet-model-ref-terms ()
  (let ((r (ts-parser-register-forms (ts-parser-register-fields) nil)))
    (list (nth 0 r) (nth 1 r) (nth 2 r) (nth 3 r) (ts-settings-port 8 "rx_byte") (nth 4 r)
          (nth 6 r) (nth 5 r) 0 0 (ts-row-pre-contact-term "rx_valid") (ts-row-pre-contact-term "sending")
          (ts-control-core-busy-form) (ts-row-pre-contact-term "reset_n") (ts-control-phase-form) (ts-settings-commit-row-field))))
(defun ts-packet-model-input-names ()
  '("rx_index" "opcode" "low_byte" "high_byte" "rx_byte" "checksum" "wait_clocks" "length" "cached" "response_kind"
    "rx_valid" "sending" "core_busy" "service_rst_n" "phase" "row"))
(defun ts-packet-model-connected-equation (column)
  (svex-subst (nth column *ts-parser-equations*) (pairlis$ (ts-packet-model-input-names) (ts-packet-model-ref-terms))))
(defun ts-packet-model-clock-guard (word)
  (ts-product-clock-guarded '(1 1 1 1 4 9 8) (ts-parser-interface-forms)
      (ts-product-clock-guarded '(5 8 8 8 8 8 14) (ts-parser-register-forms (ts-parser-register-fields) nil) word)))
(defun ts-packet-model-physical-update (slot)
  (nth slot (ts-parser-register-forms (ts-parser-register-fields) t)))
(defun ts-packet-model-check-register (slot column name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((l (ts-packet-model-clock-guard (ts-packet-model-physical-update slot)))
       (r (ts-packet-model-clock-guard (ts-packet-model-connected-equation column)))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
    (value `(defthmd ,name
              (equal (svex-eval (ts-packet-model-clock-guard (ts-packet-model-physical-update ,slot)) env)
                     (svex-eval (ts-packet-model-clock-guard (ts-packet-model-connected-equation ,column)) env))
              :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                 (lhs (ts-packet-model-clock-guard (ts-packet-model-physical-update ,slot)))
                                 (rhs (ts-packet-model-clock-guard (ts-packet-model-connected-equation ,column))) (masks nil) (proof ',pf)))
                       :in-theory (union-theories '((:e ts-packet-model-clock-guard) (:e ts-packet-model-physical-update) (:e ts-packet-model-connected-equation)
                                          (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                          ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
                       :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-packet-model-check-register 0 1 'ts-packet-model-fitted-index-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 1 2 'ts-packet-model-fitted-opcode-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 2 3 'ts-packet-model-fitted-low-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 3 4 'ts-packet-model-fitted-high-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 4 5 'ts-packet-model-fitted-checksum-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 5 7 'ts-packet-model-fitted-length-matches-the-compiled-parser state))
(make-event (ts-packet-model-check-register 6 6 'ts-packet-model-fitted-timeout-matches-the-compiled-parser state))

; Read the seven numerical outputs of the existing parser circuit specification.

(defund ts-packet-model-state (nextp env)
  (svexlist-eval (ts-parser-register-forms (ts-parser-register-fields) nextp) env))
(defun ts-packet-model-counters (outputs)
  (list (nth 1 outputs) (nth 2 outputs) (nth 3 outputs) (nth 4 outputs) (nth 5 outputs) (nth 7 outputs) (nth 6 outputs)))
(defun ts-packet-model-next (registers valid byte sending busy rst phase row)
  (ts-packet-model-counters (ts-parser-edge-spec (nth 0 registers) (nth 1 registers) (nth 2 registers) (nth 3 registers) byte (nth 4 registers) (nth 6 registers) (nth 5 registers) 0 0 valid sending busy rst phase row)))
(defun ts-packet-model-cut-result (registers valid byte sending busy rst phase row)
  (ts-fitted-parser-edge (nth 0 registers) (nth 1 registers) (nth 2 registers) (nth 3 registers) byte (nth 4 registers) (nth 6 registers) (nth 5 registers) 0 0 valid sending busy rst phase row))
(defun ts-packet-model-edge-cut (env)
  (ts-packet-model-cut-result (ts-packet-model-state nil env)
       (svex-eval (ts-row-pre-contact-term "rx_valid") env) (svex-eval (ts-settings-port 8 "rx_byte") env)
       (svex-eval (ts-row-pre-contact-term "sending") env) (svex-eval (ts-control-core-busy-form) env)
       (svex-eval (ts-row-pre-contact-term "reset_n") env) (svex-eval (ts-control-phase-form) env)
       (svex-eval (ts-settings-commit-row-field) env)))
(defthmd ts-packet-model-mapped-column-selects-the-cut-output
  (implies (member-equal column '(1 2 3 4 5 6 7))
           (equal (svex-eval (ts-packet-model-connected-equation column) env) (nth column (ts-packet-model-edge-cut env))))
  :hints (("Goal" :in-theory (union-theories '(ts-packet-model-connected-equation ts-packet-model-input-names
                     ts-packet-model-ref-terms ts-packet-model-edge-cut ts-packet-model-cut-result ts-packet-model-state
                     ts-fitted-parser-edge svex-eval-of-svex-subst svex-alist-eval svexlist-eval pairlis$
                     (:e ts-parser-register-fields) ts-parser-register-forms ts-row-eval-of-integer
                     member-equal nth (:e nth) endp car-cons cdr-cons (:e zp) (:e svar-p) (:e svar-fix)
                     (:e car) (:e cdr) (:e consp) (:e integerp) (:e binary-+) (:e equal))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-typed-fields-enable-the-circuit-check
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
           (equal (svex-eval (ts-packet-model-clock-guard word) env) (svex-eval word env)))
  :hints (("Goal" :in-theory (union-theories '(ts-packet-model-clock-guard ts-product-clock-defined-operands-select-the-term
                     ts-parser-registers-defined-p ts-parser-interface-defined-p) (theory 'minimal-theory)))))
(defthmd ts-packet-model-fitted-updates-are-the-seven-reference-outputs
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
           (equal (ts-packet-model-state t env) (ts-packet-model-counters (ts-packet-model-edge-cut env))))
  :hints (("Goal" :use (ts-packet-model-fitted-index-matches-the-compiled-parser
                        ts-packet-model-fitted-opcode-matches-the-compiled-parser
                        ts-packet-model-fitted-low-matches-the-compiled-parser
                        ts-packet-model-fitted-high-matches-the-compiled-parser
                        ts-packet-model-fitted-checksum-matches-the-compiled-parser
                        ts-packet-model-fitted-length-matches-the-compiled-parser
                        ts-packet-model-fitted-timeout-matches-the-compiled-parser)
           :in-theory (union-theories '(ts-packet-model-typed-fields-enable-the-circuit-check
                       ts-packet-model-mapped-column-selects-the-cut-output ts-packet-model-state ts-packet-model-counters
                       ts-packet-model-physical-update ts-parser-register-forms (:e ts-parser-register-fields)
                       (:e member-equal) svexlist-eval nth car-cons cdr-cons (:e endp) (:e zp) (:e binary-+)
                       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Apply the checked numerical specification to the actual register and interface values.

(defthmd ts-packet-model-known-control-bits
  (implies (ts-parser-interface-defined-p env)
    (and (bitp (svex-eval (ts-row-pre-contact-term "rx_valid") env)) (bitp (svex-eval (ts-row-pre-contact-term "sending") env)) (bitp (svex-eval (ts-control-core-busy-form) env)) (bitp (svex-eval (ts-row-pre-contact-term "reset_n") env)) (unsigned-byte-p 8 (svex-eval (ts-settings-port 8 "rx_byte") env)) (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env)) (unsigned-byte-p 9 (svex-eval (ts-settings-commit-row-field) env))))
  :hints (("Goal" :in-theory (union-theories '(ts-parser-interface-defined-p ts-parser-interface-forms
             ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one endp car-cons cdr-cons
             (:e natp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)))))
(defthmd ts-packet-model-known-register-widths
  (implies (ts-parser-registers-defined-p nil env)
     (and (unsigned-byte-p 5 (nth 0 (ts-packet-model-state nil env)))
          (unsigned-byte-p 8 (nth 1 (ts-packet-model-state nil env)))
          (unsigned-byte-p 8 (nth 2 (ts-packet-model-state nil env)))
          (unsigned-byte-p 8 (nth 3 (ts-packet-model-state nil env)))
          (unsigned-byte-p 8 (nth 4 (ts-packet-model-state nil env)))
          (unsigned-byte-p 8 (nth 5 (ts-packet-model-state nil env)))
          (unsigned-byte-p 14 (nth 6 (ts-packet-model-state nil env)))))
  :hints (("Goal" :in-theory (union-theories '(ts-parser-registers-defined-p ts-packet-model-state
                 ts-parser-register-forms (:e ts-parser-register-fields) ts-product-clock-defined-operands-p svexlist-eval
                 nth (:e zp) (:e binary-+) endp car-cons cdr-cons (:e natp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)))))
(defthmd ts-packet-model-physical-update-matches-the-software-parser
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
           (equal (ts-packet-model-state t env)
                  (ts-packet-model-next (ts-packet-model-state nil env) (svex-eval (ts-row-pre-contact-term "rx_valid") env)
                    (svex-eval (ts-settings-port 8 "rx_byte") env)
                    (svex-eval (ts-row-pre-contact-term "sending") env)
                    (svex-eval (ts-control-core-busy-form) env)
                    (svex-eval (ts-row-pre-contact-term "reset_n") env)
                    (svex-eval (ts-control-phase-form) env)
                    (svex-eval (ts-settings-commit-row-field) env))))
  :hints (("Goal" :use (ts-packet-model-fitted-updates-are-the-seven-reference-outputs ts-packet-model-known-register-widths
                        ts-packet-model-known-control-bits
                        (:instance ts-fitted-parser-deadline-and-status-transition
                         (index (nth 0 (ts-packet-model-state nil env))) (op (nth 1 (ts-packet-model-state nil env))) (low (nth 2 (ts-packet-model-state nil env))) (high (nth 3 (ts-packet-model-state nil env))) (crc (nth 4 (ts-packet-model-state nil env))) (length (nth 5 (ts-packet-model-state nil env))) (age (nth 6 (ts-packet-model-state nil env)))
                         (cached 0) (status 0) (valid (svex-eval (ts-row-pre-contact-term "rx_valid") env))
                         (rx (svex-eval (ts-settings-port 8 "rx_byte") env))
                         (sending (svex-eval (ts-row-pre-contact-term "sending") env))
                         (core-busy (svex-eval (ts-control-core-busy-form) env))
                         (reset-n (svex-eval (ts-row-pre-contact-term "reset_n") env))
                         (phase (svex-eval (ts-control-phase-form) env))
                         (row (svex-eval (ts-settings-commit-row-field) env))))
           :in-theory (union-theories '(ts-packet-model-next ts-packet-model-edge-cut ts-packet-model-cut-result
                            (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Initialize the independent parser and advance it on the six per-clock input values.

(defthmd ts-packet-model-seven-registers-observe-the-fitted-writes
  (implies (and (bitp rst) (bitp rx))
           (equal (ts-packet-model-state nil (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (ts-packet-model-state t (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use ((:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(5 "rx_index")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "opcode")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "low_byte")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "high_byte")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "checksum")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "length")))
                        (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(14 "wait_clocks"))))
           :in-theory (union-theories '(ts-packet-model-state ts-parser-register-forms (:e ts-parser-register-fields)
                       svexlist-eval car-cons cdr-cons endp (:e member-equal) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-known-word-list-survives-refinement
  (implies (and (svex-env-<<= lower actual) (integer-listp (svexlist-mono-eval forms lower)))
           (equal (svexlist-eval forms actual) (svexlist-mono-eval forms lower)))
  :hints (("Goal" :induct (len forms)
           :expand ((svexlist-mono-eval forms lower) (svexlist-eval forms actual))
           :in-theory (union-theories '((:induction len) svexlist-eval svexlist-mono-eval integer-listp
                                ts-settings-a-known-lower-value-is-the-real-field endp car-cons cdr-cons) (theory 'minimal-theory)))))
(defund ts-packet-model-reset-words (first-rx rst rx)
  (svexlist-mono-eval (ts-parser-register-forms (ts-parser-register-fields) nil)
                      (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))))
(defthmd ts-packet-model-reset-lower-words
  (implies (and (bitp first-rx) (bitp rst) (bitp rx)) (equal (ts-packet-model-reset-words first-rx rst rx) '(0 0 0 0 0 0 0)))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e ts-packet-model-reset-words)) (theory 'minimal-theory)))))
(defthmd ts-packet-model-reset-gives-the-empty-parser
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
           (equal (ts-packet-model-state nil (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))) '(0 0 0 0 0 0 0)))
  :hints (("Goal" :use (ts-packet-model-reset-lower-words
                       (:instance ts-settings-minimum-after-reset-bounds-arbitrary-prior-state (rx first-rx))
                       (:instance ts-settings-next-pin-environment-preserves-the-reset-bound
                                   (lower (ts-settings-minimum-after-reset first-rx)) (actual (ts-row-state-after prior (list 0 first-rx))))
                       (:instance ts-packet-model-known-word-list-survives-refinement
                                   (forms (ts-parser-register-forms (ts-parser-register-fields) nil))
                                   (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx)))
                                   (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
           :in-theory (union-theories '(ts-packet-model-state ts-packet-model-reset-words (:e integer-listp)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-packet-control-row (rst rx env)
  (list rst rx (svex-eval (ts-row-pre-contact-term "sending") env) (svex-eval (ts-control-core-busy-form) env)
               (svex-eval (ts-control-phase-form) env) (svex-eval (ts-settings-commit-row-field) env)))
(defun ts-packet-control-rows (pins prior)
  (if (endp pins) nil
    (cons (ts-packet-control-row (caar pins) (cadar pins) (ts-row-edge-env (caar pins) (cadar pins) prior))
          (ts-packet-control-rows (cdr pins) (ts-row-state-after prior (car pins))))))
(defun ts-packet-next-registers (row byte registers)
  (ts-packet-model-next registers (if (integerp byte) 1 0) (if (integerp byte) byte 0)
                        (nth 2 row) (nth 3 row) (nth 0 row) (nth 4 row) (nth 5 row)))
(defun ts-packet-command-step (row byte registers)
  (ts-uart-command-step (nth 0 row) byte (nth 2 row) (nth 3 row) (nth 4 row) (nth 5 row)
    (nth 0 registers) (nth 1 registers) (nth 2 registers) (nth 3 registers) (nth 4 registers) (nth 5 registers)))
(defun ts-packet-reference-steps (rows receiver registers)
  (if (endp rows) nil
    (let* ((row (car rows)) (byte (nth 6 receiver)))
      (cons (ts-packet-command-step row byte registers)
            (ts-packet-reference-steps (cdr rows) (ts-uart-next-receiver (nth 0 row) (nth 1 row) receiver)
                                       (ts-packet-next-registers row byte registers))))))
(defthmd ts-packet-model-reset-does-not-consume-an-input-byte
  (equal (ts-packet-model-next regs valid byte sending busy 0 phase row) '(0 0 0 0 0 0 0))
  :hints (("Goal" :in-theory (union-theories '(ts-packet-model-next ts-parser-edge-spec ts-packet-model-counters
                              nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-invalid-byte-is-irrelevant
  (equal (ts-packet-model-next regs 0 byte sending busy rst phase row) (ts-packet-model-next regs 0 0 sending busy rst phase row))
  :hints (("Goal" :in-theory (union-theories '(ts-packet-model-next ts-parser-edge-spec ts-packet-model-counters
                              nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Connect physical and software register values across one rising edge.

(defthmd ts-packet-model-software-receive-event-drives-the-next-registers
  (let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
         (registers (ts-packet-model-state nil env)))
    (implies (and (bitp rst) (s14-rxp receiver))
             (equal (ts-packet-model-next registers (svex-eval (ts-row-pre-contact-term "rx_valid") env)
                           (svex-eval (ts-settings-port 8 "rx_byte") env) (svex-eval (ts-row-pre-contact-term "sending") env)
                           (svex-eval (ts-control-core-busy-form) env) (svex-eval (ts-row-pre-contact-term "reset_n") env)
                           (svex-eval (ts-control-phase-form) env) (svex-eval (ts-settings-commit-row-field) env))
                    (ts-packet-next-registers (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) registers))))
  :hints (("Goal" :cases ((equal rst 0) (equal (nth 6 (s14-fitted-receiver-view prior)) 1))
           :use ((:instance ts-packet-model-invalid-byte-is-irrelevant
                             (regs (ts-packet-model-state nil (ts-row-edge-env rst rx prior)))
                             (byte (svex-eval (ts-settings-port 8 "rx_byte") (ts-row-edge-env rst rx prior)))
                             (sending (svex-eval (ts-row-pre-contact-term "sending") (ts-row-edge-env rst rx prior)))
                             (busy (svex-eval (ts-control-core-busy-form) (ts-row-edge-env rst rx prior)))
                             (phase (svex-eval (ts-control-phase-form) (ts-row-edge-env rst rx prior)))
                             (row (svex-eval (ts-settings-commit-row-field) (ts-row-edge-env rst rx prior))))
                 ts-rng-reset-contact-is-the-qualified-service-pin ts-uart-released-inputs-are-the-real-receiver-valid-bit-and-byte)
           :in-theory (union-theories '(ts-packet-next-registers ts-packet-control-row ts-packet-model-reset-does-not-consume-an-input-byte
                   ts-uart-reference-byte-is-present-on-the-valid-clock
                   s14-rxp s14-rx-widths bitp unsigned-byte-p integer-range-p (:e expt) nth car-cons cdr-cons
                   (:e zp) (:e binary-+) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-physical-registers-follow-the-software-packet-step
  (let* ((env (ts-row-edge-env rst rx prior)) (r (s14-fitted-receiver-view prior))
         (next-env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (s14-rxp r) (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
             (equal (ts-packet-model-state nil next-env)
                    (ts-packet-next-registers (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode r)) (ts-packet-model-state nil env)))))
  :hints (("Goal" :use (ts-packet-model-seven-registers-observe-the-fitted-writes
                         ts-packet-model-software-receive-event-drives-the-next-registers
                         (:instance ts-packet-model-physical-update-matches-the-software-parser (env (ts-row-edge-env rst rx prior))))
           :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-effective-commit-row
  (equal (svex-eval (ts-settings-commit-row-field) env)
         (if (equal (svex-eval (ts-control-phase-form) env) 9) (svex-eval (ts-sampler-current-row-form) env) 0))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-commit-row-field ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                  ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-packet-model-registers-classify-the-reference-byte
  (equal (ts-uart-step-from-received-byte rst receiver env)
         (ts-packet-command-step (ts-packet-control-row rst rx env) (nth 6 receiver) (ts-packet-model-state nil env)))
  :hints (("Goal" :use ((:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(5 "rx_index")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "opcode")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "low_byte")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "high_byte")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "checksum")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length"))))
           :in-theory (union-theories '(ts-uart-step-from-received-byte ts-packet-command-step ts-packet-control-row ts-packet-model-state
                  ts-packet-model-effective-commit-row ts-uart-command-step ts-parser-register-forms (:e ts-parser-register-fields)
                  svexlist-eval nth car-cons cdr-cons endp (:e member-equal) (:e car) (:e cdr) (:e consp) (:e zp)
                  (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Induct over the simultaneous fitted and software packet histories.

(defun ts-packet-joint-induction (pins prior receiver registers)
  (if (endp pins) (list prior receiver registers)
    (let* ((rst (caar pins)) (rx (cadar pins))
           (row (ts-packet-control-row rst rx (ts-row-edge-env rst rx prior))))
      (ts-packet-joint-induction (cdr pins) (ts-row-state-after prior (car pins)) (ts-uart-next-receiver rst rx receiver)
                                 (ts-packet-next-registers row (nth 6 receiver) registers)))))
(defthmd ts-packet-joint-induction-step
  (let* ((rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env rst rx prior))
         (next (ts-row-state-after prior (car pins))) (after (ts-row-edge-env (caadr pins) (cadadr pins) next))
         (row (ts-packet-control-row rst rx env)))
    (implies (and (consp pins) (ts-uart-service-history-p pins prior)
              (s14-rxp (s14-fitted-receiver-view prior)) (equal receiver (s14-rx-decode (s14-fitted-receiver-view prior)))
              (bitp (svex-eval (ts-uart-reset-memory) env)) (ts-parser-registers-defined-p nil env)
              (equal registers (ts-packet-model-state nil env)))
      (and (s14-rxp (s14-fitted-receiver-view next)) (equal (s14-rx-decode (s14-fitted-receiver-view next)) (ts-uart-next-receiver rst rx receiver))
           (bitp (svex-eval (ts-uart-reset-memory) after)) (ts-parser-registers-defined-p nil after)
           (equal (ts-packet-model-state nil after) (ts-packet-next-registers row (nth 6 receiver) registers))
           (equal (ts-settings-pin-step env) (ts-packet-command-step row (nth 6 receiver) registers)))))
  :hints (("Goal" :use (ts-uart-the-next-pin-clock-has-the-reference-receiver-and-known-reset-level
                        (:instance ts-uart-service-controls-and-receiver-type-all-parser-inputs (rst (caar pins)) (rx (cadar pins)))
                        (:instance ts-parser-physical-edge-preserves-all-seven-register-types (rst (caar pins)) (rx (cadar pins))
                                   (next-rst (caadr pins)) (next-rx (cadadr pins)))
                        (:instance ts-packet-model-physical-registers-follow-the-software-packet-step (rst (caar pins)) (rx (cadar pins))
                                   (next-rst (caadr pins)) (next-rx (cadadr pins)))
                        (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
                        (:instance ts-packet-model-registers-classify-the-reference-byte (rst (caar pins)) (rx (cadar pins))
                                   (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
                        (:instance ts-uart-reference-receiver-supplies-the-parser-step (rst (caar pins)) (rx (cadar pins))))
           :expand ((ts-uart-service-history-p pins prior)) :in-theory (union-theories '(endp) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-packet-model-reference-steps-follow-all-clock-edges
  (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (implies (and (ts-uart-service-history-p pins prior)
              (s14-rxp (s14-fitted-receiver-view prior)) (equal receiver (s14-rx-decode (s14-fitted-receiver-view prior)))
              (bitp (svex-eval (ts-uart-reset-memory) env)) (ts-parser-registers-defined-p nil env)
              (equal registers (ts-packet-model-state nil env)))
      (equal (ts-settings-decoded-steps pins prior)
             (ts-packet-reference-steps (ts-packet-control-rows pins prior) receiver registers))))
  :hints (("Goal" :induct (ts-packet-joint-induction pins prior receiver registers)
           :in-theory (union-theories '((:induction ts-packet-joint-induction) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use (ts-packet-joint-induction-step)
           :expand ((ts-uart-service-history-p pins prior) (ts-settings-decoded-steps pins prior) (ts-packet-control-rows pins prior))
           :in-theory (union-theories '(ts-packet-reference-steps ts-packet-control-row nth car-cons cdr-cons
                            (:e zp) (:e binary-+) endp) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-settings-decoded-steps pins prior) (ts-packet-control-rows pins prior))
           :in-theory (union-theories '(ts-packet-reference-steps endp (:e endp) (:e consp)) (theory 'minimal-theory)))))
(defthmd ts-packet-control-history-supplies-the-first-pin-types
  (implies (and (consp pins) (ts-uart-service-history-p pins prior)) (and (bitp (caar pins)) (bitp (cadar pins))))
  :hints (("Goal" :expand ((ts-uart-service-history-p pins prior)) :in-theory (union-theories '(endp) (theory 'minimal-theory)))))
(defthmd ts-packet-reset-and-service-controls-determine-the-received-command-history
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-uart-service-history-p pins start))
             (equal (ts-settings-decoded-steps pins start)
                    (ts-packet-reference-steps (ts-packet-control-rows pins start) (acl2::tp-rx-reset) '(0 0 0 0 0 0 0)))))
  :hints (("Goal" :cases ((consp pins))
           :use ((:instance ts-packet-control-history-supplies-the-first-pin-types (prior (ts-row-state-after powerup (list 0 first-rx))))
                 (:instance ts-packet-model-reference-steps-follow-all-clock-edges
                           (prior (ts-row-state-after powerup (list 0 first-rx))) (receiver (acl2::tp-rx-reset)) (registers '(0 0 0 0 0 0 0)))
                 (:instance ts-uart-next-edge-knows-the-previous-reset-level (prior powerup) (rx first-rx) (rst 0)
                             (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-asserted-reset-initializes-the-fitted-receiver (prior powerup) (rx first-rx))
                 (:instance ts-parser-reset-initializes-the-seven-registers (prior powerup) (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-packet-model-reset-gives-the-empty-parser (prior powerup) (rst (caar pins)) (rx (cadar pins))))
           :expand ((ts-uart-service-history-p pins (ts-row-state-after powerup (list 0 first-rx))))
           :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth) (:e bitp) (:e s14-rxp)
                  (:e s14-rx-decode) (:e acl2::tp-rx-reset) endp (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)
          ("Subgoal 2" :expand ((ts-settings-decoded-steps pins (ts-row-state-after powerup (list 0 first-rx)))
                                 (ts-packet-control-rows pins (ts-row-state-after powerup (list 0 first-rx))))
           :in-theory (union-theories '(ts-packet-reference-steps endp (:e endp) (:e consp)) (theory 'minimal-theory)))))

(defun ts-packet-seed-actions (rows)
  (ts-settings-actions (ts-packet-reference-steps rows (acl2::tp-rx-reset) '(0 0 0 0 0 0 0)) 0))

(defun ts-packet-generator-words (rows)
  (cadr (ts-rng-replay-actions (ts-packet-seed-actions rows) '(1 0) '(1 0))))

(defthmd ts-packet-decoder-model-reconstructs-every-seed-action-after-reset
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-uart-service-history-p pins start))
             (equal (ts-rng-pin-actions pins start) (ts-packet-seed-actions (ts-packet-control-rows pins start)))))
  :hints (("Goal" :use (ts-packet-reset-and-service-controls-determine-the-received-command-history
                         ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes
                         ts-parser-reset-and-interface-history-determine-the-decoder-types
                         ts-settings-reset-history-supplies-defined-actions-from-received-bytes)
           :in-theory (union-theories '(ts-packet-seed-actions) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-packet-configured-powerup-starts-the-independent-command-history
  (let ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
    (implies (and (acl2::s14-pu-row-p row) (ts-uart-service-history-p pins start))
             (equal (ts-rng-pin-actions pins start) (ts-packet-seed-actions (ts-packet-control-rows pins start)))))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                         (:instance ts-packet-decoder-model-reconstructs-every-seed-action-after-reset
                                    (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p ts-row-state-after
                                       car-cons cdr-cons mv-nth (:e mv-nth)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-packet-command-history-determines-the-fitted-tape-token
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (frame (ts-row-replay before-frame start))
         (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
         (head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw-start (ts-cdf-draw-entry clears head-pins frame mass-pins))
         (draw (ts-row-edge-env rst rx draw-start))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after draw-start (list rst rx))))
         (product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
         (selection (ts-row-replay product-pins product))
         (cross (ts-head-arithmetic-slot-env 1023 cdf-pins selection))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (bitp first-rx) (ts-uart-service-history-p pins start)
                  (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0)
                  (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins selection 0))
             (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) cross)
                         (car (acl2::ts-sample scores table (ts-packet-generator-words (ts-packet-control-rows pins start))))))))
  :hints (("Goal" :use (ts-uart-serial-byte-history-supplies-the-fitted-tape-token
                         (:instance ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes
                           (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins)))
                         (:instance ts-packet-reset-and-service-controls-determine-the-received-command-history
                           (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
           :in-theory (union-theories '(ts-packet-generator-words ts-packet-seed-actions ts-uart-generator-from-serial)
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
