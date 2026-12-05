(in-package "SV")
(include-book "fitted-transmit-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-known" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

; Decode response requests, status codes and payloads from the verified packet model.

(defun ts-link-reply-pair (regs valid byte sending busy rst phase row)
  (let ((out (ts-parser-edge-spec (nth 0 regs) (nth 1 regs) (nth 2 regs) (nth 3 regs) byte
                  (nth 4 regs) (nth 6 regs) (nth 5 regs) 0 0 valid sending busy rst phase row)))
    (list (car out) (nth 9 out))))
(defun ts-link-packet-reply (row byte regs)
  (ts-link-reply-pair regs (if (integerp byte) 1 0) (if (integerp byte) byte 0)
       (nth 2 row) (nth 3 row) (nth 0 row) (nth 4 row) (nth 5 row)))
(defthmd ts-link-invalid-byte-does-not-change-the-reply
  (equal (ts-link-reply-pair regs 0 byte sending busy 1 phase row)
         (ts-link-reply-pair regs 0 0 sending busy 1 phase row))
  :hints (("Goal" :in-theory (union-theories '(ts-link-reply-pair ts-parser-edge-spec nth car-cons cdr-cons
                         (:e zp) (:e binary-+) (:e logand) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-reset-suppresses-every-reply
  (equal (ts-link-reply-pair regs valid byte sending busy 0 phase row) '(0 0))
  :hints (("Goal" :in-theory (union-theories '(ts-link-reply-pair ts-parser-edge-spec nth car-cons cdr-cons
                         (:e zp) (:e binary-+) (:e logand) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-reference-receiver-supplies-the-reply-decision
  (let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
         (registers (ts-packet-model-state nil env)))
    (implies (and (bitp rst) (s14-rxp receiver))
             (equal (ts-link-reply-pair registers (svex-eval (ts-row-pre-contact-term "rx_valid") env)
                           (svex-eval (ts-settings-port 8 "rx_byte") env) (svex-eval (ts-row-pre-contact-term "sending") env)
                           (svex-eval (ts-control-core-busy-form) env) (svex-eval (ts-row-pre-contact-term "reset_n") env)
                           (svex-eval (ts-control-phase-form) env) (svex-eval (ts-settings-commit-row-field) env))
                    (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) registers))))
  :hints (("Goal" :cases ((equal rst 0) (equal (nth 6 (s14-fitted-receiver-view prior)) 1))
           :use ((:instance ts-link-invalid-byte-does-not-change-the-reply
                             (regs (ts-packet-model-state nil (ts-row-edge-env rst rx prior)))
                             (byte (svex-eval (ts-settings-port 8 "rx_byte") (ts-row-edge-env rst rx prior)))
                             (sending (svex-eval (ts-row-pre-contact-term "sending") (ts-row-edge-env rst rx prior)))
                             (busy (svex-eval (ts-control-core-busy-form) (ts-row-edge-env rst rx prior)))
                             (phase (svex-eval (ts-control-phase-form) (ts-row-edge-env rst rx prior)))
                             (row (svex-eval (ts-settings-commit-row-field) (ts-row-edge-env rst rx prior))))
                 ts-rng-reset-contact-is-the-qualified-service-pin ts-uart-released-inputs-are-the-real-receiver-valid-bit-and-byte)
           :in-theory (union-theories '(ts-link-packet-reply ts-packet-control-row ts-link-reset-suppresses-every-reply
                   ts-uart-reference-byte-is-present-on-the-valid-clock
                   s14-rxp s14-rx-widths bitp unsigned-byte-p integer-range-p (:e expt) nth car-cons cdr-cons
                   (:e zp) (:e binary-+) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-link-reply-terms ()
   (list (ts-packet-model-connected-equation 0) (ts-packet-model-connected-equation 9)))
(defthmd ts-link-decoded-reply-fields-come-from-the-independent-packet-parser
  (let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
         (regs (ts-packet-model-state nil env)))
    (implies (and (bitp rst) (s14-rxp receiver) (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
             (equal (svexlist-eval (ts-link-reply-terms) env)
                    (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs))))
  :hints (("Goal" :use (ts-link-reference-receiver-supplies-the-reply-decision)
           :in-theory (union-theories '(ts-link-reply-terms svexlist-eval ts-link-reply-pair ts-tx-first-column-is-car
                       ts-tx-reply-and-kind-are-parser-outputs ts-tx-decoder-supplies-the-software-packet-on-this-clock
                       ts-tx-decoded-packet (:e member-equal) (:e endp) car-cons cdr-cons (:e consp))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-response-data (status payload)
  (cond ((equal status #x81) payload) ((equal status #x83) 2) (t 0)))
(defun ts-link-payload-form ()
  (svex-call '?* (list (svex-call '=== (list (ts-packet-model-connected-equation 9) 129)) (ts-cdf-tape-payload)
        (svex-call '?* (list (svex-call '=== (list (ts-packet-model-connected-equation 9) 131)) 2 0)))))
(make-event
  (b* ((l (ts-packet-model-clock-guard (ts-tx-token-form))) (r (ts-packet-model-clock-guard (ts-link-payload-form)))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
    (value `(defthmd ts-link-the-parser-status-selects-the-physical-reply-payload
      (equal (svex-eval (ts-packet-model-clock-guard (ts-tx-token-form)) env)
             (svex-eval (ts-packet-model-clock-guard (ts-link-payload-form)) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                  (lhs (ts-packet-model-clock-guard (ts-tx-token-form))) (rhs (ts-packet-model-clock-guard (ts-link-payload-form)))
                  (masks nil) (proof ',pf)))
                  :in-theory (union-theories '((:e ts-packet-model-clock-guard) (:e ts-tx-token-form) (:e ts-link-payload-form)
                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                      ts-sampler-no-masks-allow-any-environment) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(defun ts-link-status-byte (word)
  (4vec-bitor 0 (4vec-bitor (4vec-bitand 203 word) (4vec-bitand 4 (4vec-rsh 1 word)))))
(defthmd ts-link-status-decoding-restores-the-eliminated-status-bit
  (equal (svex-eval (s14-public-status-byte term nil) env) (ts-link-status-byte (svex-eval term env)))
  :hints (("Goal" :in-theory (e/d (s14-public-status-byte ts-link-status-byte svex-eval-of-svex-call
                      svexlist-eval svex-apply 4veclist-nth-safe-of-cons 4veclist-fix ts-row-eval-of-integer)
                    (svex-eval 4vec-bitor 4vec-bitand 4vec-rsh (tau-system))) :do-not '(preprocess) :do-not-induct t)))

; Join those reply values to the fitted transmitter.

(defthmd ts-link-the-status-supplies-the-serialized-payload
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
     (equal (svex-eval (ts-tx-token-form) env)
            (ts-link-response-data (svex-eval (ts-packet-model-connected-equation 9) env)
                                   (svex-eval (ts-cdf-tape-payload) env))))
  :hints (("Goal" :use (ts-link-the-parser-status-selects-the-physical-reply-payload)
           :in-theory (union-theories '(ts-packet-model-typed-fields-enable-the-circuit-check
                     ts-link-payload-form ts-link-response-data ts-head-clock-eval-boolean-mux ts-head-clock-eval-constant-test
                     ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-reply-events (pair payload)
  (list (car pair) (ts-link-status-byte (cadr pair)) (ts-link-response-data (cadr pair) payload)))
(defthmd ts-link-reply-fields-supply-the-three-physical-transmitter-inputs
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
    (equal (ts-tx-events env)
      (ts-link-reply-events (svexlist-eval (ts-link-reply-terms) env) (svex-eval (ts-cdf-tape-payload) env))))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-events ts-link-reply-events ts-link-reply-terms
                   ts-link-status-decoding-restores-the-eliminated-status-bit ts-link-the-status-supplies-the-serialized-payload
                   svexlist-eval car-cons cdr-cons (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-core-row (rst rx env)
  (list rst rx (svex-eval (ts-control-core-busy-form) env) (svex-eval (ts-control-phase-form) env)
            (svex-eval (ts-settings-commit-row-field) env) (svex-eval (ts-cdf-tape-payload) env)))
(defun ts-link-packet-row (row transmitter)
  (list (nth 0 row) (nth 1 row) (caar transmitter) (nth 2 row) (nth 3 row) (nth 4 row)))
(defthmd ts-link-serializer-state-supplies-the-command-parsers-sending-flag
  (equal (caar (ts-tx-view nil env)) (svex-eval (ts-row-pre-contact-term "sending") env))
  :hints (("Goal" :in-theory (union-theories '(ts-tx-view ts-tx-fields-at svexlist-eval (:e ts-tx-field)
                  (:e ts-row-pre-contact-term) car-cons cdr-cons (:e endp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
                  :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-three-core-controls-and-transmitter-supply-the-command-row
  (equal (ts-link-packet-row (ts-link-core-row rst rx env) (ts-tx-view nil env))
         (ts-packet-control-row rst rx env))
  :hints (("Goal" :in-theory (union-theories '(ts-link-packet-row ts-link-core-row ts-packet-control-row
         ts-link-serializer-state-supplies-the-command-parsers-sending-flag nth car-cons cdr-cons (:e zp) (:e binary-+)
         (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-command-events (core-row receiver regs transmitter)
  (ts-link-reply-events (ts-link-packet-reply (ts-link-packet-row core-row transmitter) (nth 6 receiver) regs) (nth 5 core-row)))
(defthmd ts-link-payload-in-the-core-row
  (equal (nth 5 (ts-link-core-row rst rx env)) (svex-eval (ts-cdf-tape-payload) env))
  :hints (("Goal" :in-theory (union-theories '(ts-link-core-row nth car-cons cdr-cons (:e zp) (:e binary-+) (:e consp)) (theory 'minimal-theory)))))
(defthmd ts-link-pins-core-and-independently-decoded-command-supply-every-reply-field
  (let* ((env (ts-row-edge-env rst rx prior)) (rx-state (s14-fitted-receiver-view prior)))
    (implies (and (bitp rst) (s14-rxp rx-state) (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
        (equal (ts-tx-events env)
               (ts-link-command-events (ts-link-core-row rst rx env) (s14-rx-decode rx-state)
                                        (ts-packet-model-state nil env) (ts-tx-view nil env)))))
  :hints (("Goal" :use (ts-link-decoded-reply-fields-come-from-the-independent-packet-parser
                        (:instance ts-link-reply-fields-supply-the-three-physical-transmitter-inputs (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-link-command-events ts-link-three-core-controls-and-transmitter-supply-the-command-row
                ts-link-payload-in-the-core-row) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Prove that each clock preserves the widths of all ten transmitter registers.

(defun ts-link-commit-payload ()
  (svex-call '?* (list (ts-row-pre-contact-term "commit") (ts-cdf-tape-payload) 0)))
(defun ts-link-transmitter-typed-p (nextp env)
  (ts-product-clock-defined-operands-p '(1 3 8 8 1 8 8 4 10 1) (ts-tx-fields-at '(0 1 2 3 4 5 6 7 8 9) nextp) env))
(defun ts-link-checked-next-widths ()
  (ts-product-clock-guard-defined '(1 3 8 8 1 8 8 4 10 1) (ts-tx-fields-at '(0 1 2 3 4 5 6 7 8 9) t)))
(defun ts-link-width-guard (term)
  (ts-tx-clock-guard (ts-product-clock-guarded '(9) (list (ts-link-commit-payload)) term)))
(make-event
  (b* ((l (ts-link-width-guard (ts-link-checked-next-widths))) (r (ts-link-width-guard -1))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
    (value `(defthmd ts-link-propagation-of-the-ten-fitted-register-widths
       (equal (svex-eval (ts-link-width-guard (ts-link-checked-next-widths)) env) (svex-eval (ts-link-width-guard -1) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                (lhs (ts-link-width-guard (ts-link-checked-next-widths))) (rhs (ts-link-width-guard -1)) (masks nil) (proof ',pf)))
                :in-theory (union-theories '((:e ts-link-width-guard) (:e ts-link-checked-next-widths)
                   (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                   ts-sampler-no-masks-allow-any-environment) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(defthmd ts-link-sizing-test-reports-the-actual-field-width
  (implies (member-equal w '(1 3 4 8 10))
           (equal (svex-eval (ts-head-clock-sized w term) env) (if (unsigned-byte-p w (svex-eval term env)) -1 0)))
  :hints (("Goal" :use (ts-parser-symbolic-test-is-the-unsigned-type s14-public-symbolic-unsigned-check-is-the-integer-type)
           :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test member-equal (:e integerp) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-width-list-p (sizes)
  (if (endp sizes) t (and (member-equal (car sizes) '(1 3 4 8 10)) (ts-link-width-list-p (cdr sizes)))))
(defthmd ts-link-known-word-test-is-exact-for-the-transmitter
  (implies (ts-link-width-list-p sizes)
           (equal (svex-eval (ts-product-clock-guard-defined sizes forms) env)
                  (if (ts-product-clock-defined-operands-p sizes forms env) -1 0)))
  :hints (("Goal" :induct (ts-product-clock-guard-defined sizes forms)
           :in-theory (union-theories '((:induction ts-product-clock-guard-defined) ts-product-clock-defined-operands-p
                              ts-product-clock-guard-defined ts-link-width-list-p ts-link-sizing-test-reports-the-actual-field-width
                              ts-head-clock-eval-boolean-and ts-row-eval-of-integer member-equal endp
                              (:e natp) (:e member-equal) (:e integerp) (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))
(defthmd ts-link-next-transmitter-registers-remain-typed
  (implies (and (ts-tx-clock-defined-p env) (unsigned-byte-p 9 (svex-eval (ts-link-commit-payload) env)))
           (ts-link-transmitter-typed-p t env))
  :hints (("Goal" :use (ts-link-propagation-of-the-ten-fitted-register-widths)
           :in-theory (union-theories '(ts-link-width-guard ts-link-checked-next-widths ts-link-transmitter-typed-p
                   ts-tx-clock-assumptions-enable-the-gate-check ts-product-clock-defined-operands-select-the-term
                   ts-product-clock-defined-operands-p ts-link-known-word-test-is-exact-for-the-transmitter
                   ts-row-eval-of-integer (:e ts-link-width-list-p) (:e integerp) (:e natp) car-cons cdr-cons
                   (:e consp) (:e car) (:e cdr) (:e endp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defund ts-link-core-inputs-p (env)
  (and (ts-product-clock-defined-operands-p '(1 4 9)
           (list (ts-control-core-busy-form) (ts-control-phase-form) (ts-settings-commit-row-field)) env)
       (unsigned-byte-p 9 (svex-eval (ts-link-commit-payload) env))))
(defthmd ts-link-transmitter-and-reset-memory-satisfy-the-transmit-clock-guard
  (implies (and (ts-link-transmitter-typed-p nil env) (bitp (svex-eval (ts-uart-reset-memory) env)))
           (ts-tx-control-values env))
  :hints (("Goal" :in-theory (union-theories '(ts-link-transmitter-typed-p ts-tx-control-values ts-tx-fields-at
             ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one binary-append car-cons cdr-cons
             (:e binary-append) (:e natp) (:e consp) (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-transmitter-and-core-supply-the-receiver-service-controls
  (implies (and (ts-link-transmitter-typed-p nil env) (ts-link-core-inputs-p env))
           (ts-uart-service-controls-defined-p env))
  :hints (("Goal" :in-theory (union-theories '(ts-link-transmitter-typed-p ts-link-core-inputs-p ts-uart-service-controls-defined-p
             ts-tx-fields-at ts-product-clock-defined-operands-p (:e ts-tx-field) (:e ts-row-pre-contact-term)
             car-cons cdr-cons (:e natp) (:e endp) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-following-clock-retains-all-transmitter-types
  (let* ((env (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-link-transmitter-typed-p t env))
             (ts-link-transmitter-typed-p nil after)))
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
    :in-theory (union-theories '(ts-link-transmitter-typed-p ts-product-clock-defined-operands-p ts-tx-fields-at car-cons cdr-cons
      (:e member-equal) (:e natp) (:e endp) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Carry the receiver, packet parser and transmitter together on a rising edge.

(defun ts-link-view-widths-p (view)
  (and (unsigned-byte-p 1 (nth 0 (car view)))
       (unsigned-byte-p 3 (nth 1 (car view)))
       (unsigned-byte-p 8 (nth 2 (car view)))
       (unsigned-byte-p 8 (nth 3 (car view)))
       (unsigned-byte-p 1 (nth 4 (car view)))
       (unsigned-byte-p 8 (nth 5 (car view)))
       (unsigned-byte-p 8 (nth 0 (cadr view)))
       (unsigned-byte-p 4 (nth 1 (cadr view)))
       (unsigned-byte-p 10 (nth 2 (cadr view)))
       (unsigned-byte-p 1 (nth 3 (cadr view)))))
(defthmd ts-link-view-widths-are-the-physical-transmitter-types
  (iff (ts-link-view-widths-p (ts-tx-view nextp env)) (ts-link-transmitter-typed-p nextp env))
  :hints (("Goal" :in-theory (union-theories '(ts-link-view-widths-p ts-tx-view ts-link-transmitter-typed-p
           ts-product-clock-defined-operands-p ts-tx-fields-at svexlist-eval nth car-cons cdr-cons
           (:e zp) (:e binary-+) (:e natp) (:e endp) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-hardware-reset-establishes-every-transmitter-type
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
    (ts-link-transmitter-typed-p nil (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))))
  :hints (("Goal" :use ((:instance ts-link-view-widths-are-the-physical-transmitter-types (nextp nil)
                                 (env (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
           :in-theory (union-theories '(ts-tx-reset-sets-the-entire-transmitter-to-idle (:e ts-link-view-widths-p))
                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-core-rows (pins prior)
  (if (endp pins) nil
    (let ((p (car pins)))
      (cons (ts-link-core-row (car p) (cadr p) (ts-row-edge-env (car p) (cadr p) prior))
            (ts-link-core-rows (cdr pins) (ts-row-state-after prior p))))))
(defun ts-link-core-history-p (pins prior)
  (if (endp pins) t
    (let ((p (car pins)))
      (and (bitp (car p)) (bitp (cadr p))
           (ts-link-core-inputs-p (ts-row-edge-env (car p) (cadr p) prior))
           (ts-link-core-history-p (cdr pins) (ts-row-state-after prior p))))))
(defund ts-link-agreement-p (pins prior receiver regs transmitter)
  (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)) (physical-rx (s14-fitted-receiver-view prior)))
    (and (s14-rxp physical-rx) (bitp (svex-eval (ts-uart-reset-memory) env))
         (ts-parser-registers-defined-p nil env) (ts-link-transmitter-typed-p nil env)
         (equal receiver (s14-rx-decode physical-rx)) (equal regs (ts-packet-model-state nil env))
         (equal transmitter (ts-tx-view nil env)))))
(defthmd ts-link-core-and-registers-satisfy-the-clock-hypotheses
  (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-link-agreement-p pins prior receiver regs transmitter))
       (and (ts-uart-service-controls-defined-p env) (ts-parser-interface-defined-p env) (ts-tx-clock-defined-p env)
            (unsigned-byte-p 9 (svex-eval (ts-link-commit-payload) env)))))
  :hints (("Goal" :use ((:instance ts-uart-service-controls-and-receiver-type-all-parser-inputs (rst (caar pins)) (rx (cadar pins)))
                        (:instance ts-link-transmitter-and-core-supply-the-receiver-service-controls (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
                        (:instance ts-link-transmitter-and-reset-memory-satisfy-the-transmit-clock-guard (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
            :expand ((ts-link-core-history-p pins prior))
            :in-theory (union-theories '(ts-link-agreement-p ts-link-core-inputs-p ts-tx-clock-defined-p endp)
                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-link-software-state-after (row receiver regs transmitter)
  (let* ((packet (ts-link-packet-row row transmitter))
         (byte (nth 6 receiver))
         (next-tx (ts-tx-reference-next (cons (car row) (ts-link-command-events row receiver regs transmitter)) transmitter)))
     (list (ts-uart-next-receiver (car row) (cadr row) receiver) (ts-packet-next-registers packet byte regs) next-tx)))
(defthmd ts-link-first-two-core-values-are-the-pin-samples
  (and (equal (car (ts-link-core-row rst rx env)) rst) (equal (cadr (ts-link-core-row rst rx env)) rx))
  :hints (("Goal" :in-theory (union-theories '(ts-link-core-row car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd ts-link-software-step-matches-the-fitted-wire-and-next-state
  (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
         (row (ts-link-core-row rst rx env)) (packet (ts-link-packet-row row transmitter))
         (next (ts-link-software-state-after row receiver regs transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-link-agreement-p pins prior receiver regs transmitter))
       (and (ts-link-agreement-p (cdr pins) (ts-row-state-after prior p) (car next) (cadr next) (caddr next))
            (equal (ts-tx-pad-sample prior p) (s14-wire-level (caddr next)))
            (equal (ts-packet-control-row rst rx env) packet))))
  :hints (("Goal" :use (ts-link-core-and-registers-satisfy-the-clock-hypotheses
            ts-uart-the-next-pin-clock-has-the-reference-receiver-and-known-reset-level
            (:instance ts-link-pins-core-and-independently-decoded-command-supply-every-reply-field (rst (caar pins)) (rx (cadar pins)))
            (:instance ts-tx-one-clock-supplies-the-next-transmitter-and-pad (pin (car pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-parser-physical-edge-preserves-all-seven-register-types (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-packet-model-physical-registers-follow-the-software-packet-step (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-link-next-transmitter-registers-remain-typed (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
            (:instance ts-link-following-clock-retains-all-transmitter-types (rst (caar pins)) (rx (cadar pins))
                       (next-rst (caadr pins)) (next-rx (cadadr pins)))
            (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
         :expand ((ts-link-core-history-p pins prior))
         :in-theory (union-theories '(ts-link-agreement-p ts-link-software-state-after ts-tx-pad-sample
                ts-link-first-two-core-values-are-the-pin-samples ts-link-three-core-controls-and-transmitter-supply-the-command-row
                car-cons cdr-cons endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Induct over the serial pin history and start the protocol from configured power-up.

(defun ts-link-replay (rows receiver regs transmitter)
  (if (endp rows) (list nil nil)
    (let* ((row (car rows)) (next (ts-link-software-state-after row receiver regs transmitter))
           (rest (ts-link-replay (cdr rows) (car next) (cadr next) (caddr next))))
      (list (cons (s14-wire-level (caddr next)) (car rest))
            (cons (ts-link-packet-row row transmitter) (cadr rest))))))
(defun ts-link-history-induction (pins prior receiver regs transmitter)
  (if (endp pins) (list prior receiver regs transmitter)
    (let* ((p (car pins)) (row (ts-link-core-row (car p) (cadr p) (ts-row-edge-env (car p) (cadr p) prior)))
           (next (ts-link-software-state-after row receiver regs transmitter)))
      (ts-link-history-induction (cdr pins) (ts-row-state-after prior p) (car next) (cadr next) (caddr next)))))
(defthmd ts-link-joint-model-accounts-for-the-whole-wire-and-command-history
  (let ((replay (ts-link-replay (ts-link-core-rows pins prior) receiver regs transmitter)))
    (implies (and (ts-link-core-history-p pins prior) (ts-link-agreement-p pins prior receiver regs transmitter))
       (and (ts-uart-service-history-p pins prior)
            (equal (ts-tx-observed-wire pins prior) (car replay))
            (equal (ts-packet-control-rows pins prior) (cadr replay)))))
  :hints (("Goal" :induct (ts-link-history-induction pins prior receiver regs transmitter)
      :in-theory (union-theories '((:induction ts-link-history-induction) ts-link-replay ts-link-core-rows
                  ts-uart-service-history-p ts-tx-observed-wire ts-packet-control-rows ts-link-core-history-p
                  car-cons cdr-cons endp (:e consp) (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory))
      :do-not '(preprocess))
    ("Subgoal *1/2" :use (ts-link-software-step-matches-the-fitted-wire-and-next-state
                          ts-link-core-and-registers-satisfy-the-clock-hypotheses))))
(defun ts-link-from-reset (rows)
  (ts-link-replay rows (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0))))
(defthmd ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement
  (let ((start (ts-row-state-after prior (list 0 first-rx))))
    (implies (and (bitp first-rx) (bitp (caar pins)) (bitp (cadar pins)))
             (ts-link-agreement-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)))))
  :hints (("Goal" :use ((:instance ts-uart-next-edge-knows-the-previous-reset-level (rst 0) (rx first-rx)
                                        (next-rst (caar pins)) (next-rx (cadar pins)))
                 (:instance ts-asserted-reset-initializes-the-fitted-receiver (rx first-rx))
                 (:instance ts-parser-reset-initializes-the-seven-registers (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-packet-model-reset-gives-the-empty-parser (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-link-hardware-reset-establishes-every-transmitter-type (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-tx-reset-sets-the-entire-transmitter-to-idle (rst (caar pins)) (rx (cadar pins))))
      :in-theory (union-theories '(ts-link-agreement-p ts-row-state-after s14-fitted-receiver-view
                (:e acl2::tp-rx-reset) (:e s14-rx-decode) (:e s14-rxp) (:e bitp)
                car-cons cdr-cons mv-nth (:e mv-nth) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-independent-protocol-gives-the-wire-and-service-rows-after-reset
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (replay (ts-link-from-reset (ts-link-core-rows pins start))))
    (implies (and (bitp first-rx) (ts-link-core-history-p pins start))
       (and (ts-uart-service-history-p pins start)
            (equal (ts-tx-observed-wire pins start) (car replay))
            (equal (ts-packet-control-rows pins start) (cadr replay)))))
  :hints (("Goal" :cases ((consp pins))
     :use ((:instance ts-link-joint-model-accounts-for-the-whole-wire-and-command-history
                  (prior (ts-row-state-after powerup (list 0 first-rx))) (receiver (acl2::tp-rx-reset))
                  (regs '(0 0 0 0 0 0 0)) (transmitter '((0 0 0 0 0 0) (0 0 1023 0))))
           (:instance ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement (prior powerup)))
     :expand ((ts-link-core-history-p pins (ts-row-state-after powerup (list 0 first-rx))))
     :in-theory (union-theories '(ts-link-from-reset ts-link-replay ts-link-core-rows ts-uart-service-history-p ts-tx-observed-wire
                   ts-packet-control-rows car-cons cdr-cons endp (:e endp) (:e consp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-every-physical-seed-action-and-wire-bit-follow-the-independent-protocol
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (replay (ts-link-from-reset (ts-link-core-rows pins start))))
    (implies (and (bitp first-rx) (ts-link-core-history-p pins start))
       (and (equal (ts-tx-observed-wire pins start) (car replay))
            (equal (ts-rng-pin-actions pins start) (ts-packet-seed-actions (cadr replay))))))
  :hints (("Goal" :use (ts-link-independent-protocol-gives-the-wire-and-service-rows-after-reset
                         ts-packet-decoder-model-reconstructs-every-seed-action-after-reset)
                  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-link-configured-startup-supplies-the-first-bit-and-the-independent-protocol
  (let* ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
         (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 (ts-configured-first-rise powerup fall-first row))))
         (replay (ts-link-from-reset (ts-link-core-rows pins start))))
    (implies (and (acl2::s14-pu-row-p row) (ts-link-core-history-p pins start))
       (and (equal (cons first-bit (ts-tx-observed-wire pins start)) (cons 1 (car replay)))
            (equal (ts-rng-pin-actions pins start) (ts-packet-seed-actions (cadr replay))))))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                    ts-fitted-configured-startup-initializes-observed-state
                    (:instance ts-tx-first-required-reset-contact (wanted *ts-reset-post-values*)
                             (observed (mv-nth 2 (ts-configured-first-rise powerup fall-first row))))
                    (:instance ts-link-every-physical-seed-action-and-wire-bit-follow-the-independent-protocol
                              (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p ts-row-state-after
                    car-cons cdr-cons (:e car) (:e cdr) (:e consp) mv-nth (:e mv-nth)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Bind the independently reconstructed seed history to the sampled tape write.

(defthmd ts-link-qualifying-tape-write-agrees-with-the-joint-wire-protocol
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
    (implies (and (bitp first-rx) (ts-link-core-history-p pins start)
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
                         (car (acl2::ts-sample scores table (ts-packet-generator-words (cadr (ts-link-from-reset (ts-link-core-rows pins start))))))))))
  :hints (("Goal" :use (ts-packet-command-history-determines-the-fitted-tape-token
                     (:instance ts-link-independent-protocol-gives-the-wire-and-service-rows-after-reset
                         (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
                  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
