(in-package "SV")
(include-book "fitted-parser-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-receiver-startup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Select the fitted receiver outputs and the remembered reset level.

(defun ts-uart-reset-memory () (s14-public-limit-term 1 (svex-var (s14-public-register-key "n6_6"))))
(defun ts-uart-next-reset-memory () (s14-public-limit-term 1 (ts-row-fitted-state-form "n6_6")))

(defun ts-uart-input-form (i) (if (equal i 6) (ts-row-pre-contact-term "rx_valid") (ts-settings-port 8 "rx_byte")))
(defun ts-uart-stored-input (i) (s14-public-previous-term (nth i *s14-public-rx-fields*)))
(defun ts-uart-live-input (term)
  (svex-call '?* (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 1)) term 0)))
(defun ts-uart-input-when-clock-defined (i term)
  (ts-product-clock-guarded (list 1 1 (if (equal i 6) 1 8))
     (list (ts-row-pre-contact-term "reset_n") (ts-uart-reset-memory) (ts-uart-stored-input i)) term))
(defun ts-uart-input-width-form (i)
  (ts-head-clock-sized (if (equal i 6) 1 8) (ts-uart-input-form i)))

; Compare both decoder inputs to their receiver registers on a real clock.

(defmacro ts-uart-check-input (name left right)
  `(make-event
    (b* ((lhs ,left) (rhs ,right)
         (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
      (value (list 'defthmd ',name
                   '(equal (svex-eval ,left env) (svex-eval ,right env))
                   :hints (list (list "Goal" :use (list (list :instance 's14-public-verified-outputs-agree
                                      '(lhs ,left) '(rhs ,right) '(masks nil) (list 'proof (list 'quote pf))))
                      :in-theory '(union-theories '((:e ts-uart-live-input) (:e ts-uart-input-form) (:e ts-uart-stored-input)
                               (:e ts-uart-input-when-clock-defined) (:e ts-uart-input-width-form)
                               (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                               ts-sampler-no-masks-allow-any-environment ts-row-eval-of-integer (:e integerp) (:e equal))
                               (theory 'minimal-theory)) :do-not ''(preprocess) :do-not-induct t)))))))
(ts-uart-check-input ts-uart-live-valid-is-the-previous-receiver-flag
                      (ts-uart-live-input (ts-uart-input-form 6)) (ts-uart-live-input (ts-uart-stored-input 6)))
(ts-uart-check-input ts-uart-live-byte-is-the-previous-receiver-byte
                      (ts-uart-live-input (ts-uart-input-form 7)) (ts-uart-live-input (ts-uart-stored-input 7)))
(ts-uart-check-input ts-uart-clocked-valid-is-binary-on-both-reset-levels
                      (ts-uart-input-when-clock-defined 6 (ts-uart-input-width-form 6)) (ts-uart-input-when-clock-defined 6 -1))
(ts-uart-check-input ts-uart-clocked-byte-is-binary-on-both-reset-levels
                      (ts-uart-input-when-clock-defined 7 (ts-uart-input-width-form 7)) (ts-uart-input-when-clock-defined 7 -1))

; Identify the two fields in the proved receiver view.

(defthmd ts-uart-reset-memory-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key "n6_6") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-uart-reset-memory-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-uart-reset-memory)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-uart-next-reset-memory) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-uart-reset-memory-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "n6_6")))
           :in-theory (union-theories '(ts-uart-reset-memory ts-uart-next-reset-memory
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))

                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-uart-bitnot-has-its-four-valued-meaning
  (equal (svex-eval (svex-call 'bitnot (list word)) env) (4vec-bitnot (svex-eval word env)))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply 4veclist-fix
              4veclist-nth-safe-of-cons 4vec-fix-of-4vec return-type-of-svex-eval.val car-cons cdr-cons (:e zp)
              (:e consp) (:e fnsym-fix) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-uart-next-edge-knows-the-previous-reset-level
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-uart-reset-memory) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (if (equal rst 0) 1 0)))
  :hints (("Goal" :use (ts-uart-reset-memory-observes-the-next-fitted-value
                        (:instance svex-rewrite-top-correct (x (ts-uart-next-reset-memory)) (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-row-eval-constant-width-concat (width 1) (low '(bitnot "service_rst_n")) (high 0)
                                    (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-uart-bitnot-has-its-four-valued-meaning (word "service_rst_n") (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-probability-variable-is-its-environment-binding (key "service_rst_n") (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '((:e ts-uart-next-reset-memory) (:e svex-rewrite-top) ts-row-eval-of-integer
                     ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding (:e svex-var) (:e svex-call) bitp
                     (:e natp) (:e integerp) (:e 4vec-fix) (:e 4vec-bitnot) (:e 4vec-concat) (:e equal)
                     (:e svar-p) (:e svar-fix)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-stored-inputs-are-the-final-two-receiver-fields
  (and (equal (svex-eval (ts-uart-stored-input 6) (ts-row-edge-env rst rx prior)) (nth 6 (s14-fitted-receiver-view prior)))
       (equal (svex-eval (ts-uart-stored-input 7) (ts-row-edge-env rst rx prior)) (nth 7 (s14-fitted-receiver-view prior))))
  :hints (("Goal" :in-theory (union-theories '(ts-uart-stored-input s14-fitted-receiver-view s14-public-read-fields
                             s14-rx-eval-register-view-word ts-row-edge-env s14-public-base-env
                             ts-row-lookup-of-binding svex-env-lookup-of-append (:e svex-env-boundp) (:e ts-machine-tables)
                             (:e s14-public-register-key) nth (:e nth) car-cons cdr-cons (:e zp) (:e binary-+)
                             endp (:e endp) (:e car) (:e cdr) (:e member-equal) (:e svar-p) (:e svar-fix) (:e equal))
                           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Derive both input widths, including on clocks where reset changes.

(defthmd ts-uart-known-bits-have-width-one
  (iff (unsigned-byte-p 1 x) (bitp x))
  :hints (("Goal" :in-theory (union-theories '(unsigned-byte-p integer-range-p bitp (:e expt) (:e integerp) (:e <)) (theory 'minimal-theory)))))
(defthmd ts-uart-clocked-word-has-the-width-of-its-receiver-register
  (let ((w (if (equal i 6) 1 8)))
    (implies (and (member-equal i '(6 7)) (bitp (svex-eval (ts-row-pre-contact-term "reset_n") env))
                  (bitp (svex-eval (ts-uart-reset-memory) env)) (unsigned-byte-p w (svex-eval (ts-uart-stored-input i) env)))
             (unsigned-byte-p w (svex-eval (ts-uart-input-form i) env))))
  :hints (("Goal" :use (ts-uart-clocked-valid-is-binary-on-both-reset-levels ts-uart-clocked-byte-is-binary-on-both-reset-levels
                         (:instance ts-product-clock-defined-operands-select-the-term
                           (sizes (list 1 1 (if (equal i 6) 1 8)))
                           (forms (list (ts-row-pre-contact-term "reset_n") (ts-uart-reset-memory) (ts-uart-stored-input i)))
                           (body (ts-uart-input-width-form i)))
                         (:instance ts-product-clock-defined-operands-select-the-term
                           (sizes (list 1 1 (if (equal i 6) 1 8)))
                           (forms (list (ts-row-pre-contact-term "reset_n") (ts-uart-reset-memory) (ts-uart-stored-input i))) (body -1)))
           :in-theory (union-theories '(ts-uart-input-when-clock-defined ts-uart-input-width-form ts-parser-sizing-test-reports-the-actual-field-width
                       ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one ts-row-eval-of-integer
                       member-equal endp car-cons cdr-cons (:e natp) (:e member-equal) (:e consp) (:e car) (:e cdr) (:e equal) (:e integerp))
                          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-the-receiver-supplies-both-parser-input-types
  (let ((env (ts-row-edge-env rst rx prior)))
    (implies (and (bitp rst) (s14-rxp (s14-fitted-receiver-view prior)) (bitp (svex-eval (ts-uart-reset-memory) env)))
             (and (bitp (svex-eval (ts-row-pre-contact-term "rx_valid") env))
                  (unsigned-byte-p 8 (svex-eval (ts-settings-port 8 "rx_byte") env)))))
  :hints (("Goal" :use (ts-uart-stored-inputs-are-the-final-two-receiver-fields ts-rng-reset-contact-is-the-qualified-service-pin
                         (:instance ts-uart-clocked-word-has-the-width-of-its-receiver-register (i 6) (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-uart-clocked-word-has-the-width-of-its-receiver-register (i 7) (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(s14-rxp s14-rx-widths ts-uart-input-form ts-uart-known-bits-have-width-one
                             (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-released-inputs-are-the-real-receiver-valid-bit-and-byte
  (let ((env (ts-row-edge-env 1 rx prior)) (state (s14-fitted-receiver-view prior)))
    (and (equal (svex-eval (ts-row-pre-contact-term "rx_valid") env) (nth 6 state))
         (equal (svex-eval (ts-settings-port 8 "rx_byte") env) (nth 7 state))))
  :hints (("Goal" :use ((:instance ts-uart-stored-inputs-are-the-final-two-receiver-fields (rst 1))
                        (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 1))
                        (:instance ts-uart-live-valid-is-the-previous-receiver-flag (env (ts-row-edge-env 1 rx prior)))
                        (:instance ts-uart-live-byte-is-the-previous-receiver-byte (env (ts-row-edge-env 1 rx prior))))
           :in-theory (union-theories '(ts-uart-live-input ts-uart-input-form ts-head-clock-eval-constant-test
                     ts-head-clock-eval-boolean-mux (:e bitp) (:e member-equal) (:e integerp) (:e equal))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Decode each seed action with the byte supplied by the UART reference.

(defun ts-uart-command-step (rst byte sending busy phase row index op low high crc length)
  (let* ((receive (and (equal rst 1) (integerp byte) (equal sending 0)))
         (end (and receive (equal byte crc)))
         (clear (and end (equal index 4) (equal op 2) (equal low 0) (equal high 0)))
         (settings (and end (equal index 19) (equal op 3) (equal low 2) (equal length 0)
                        (equal busy 0) (equal phase 0)))
         (kind (cond ((equal rst 0) :reset) (clear :clear) (settings :set)
                     ((and (equal phase 9) (equal row 511)) :commit) (t :hold))))
    (list kind (and receive (equal op 3) (not (member-equal index '(0 1 2 19))) byte))))
(defun ts-uart-step-from-received-byte (rst receiver env)
  (ts-uart-command-step rst (nth 6 receiver)
    (svex-eval (ts-row-pre-contact-term "sending") env) (svex-eval (ts-control-core-busy-form) env)
    (svex-eval (ts-control-phase-form) env) (svex-eval (ts-sampler-current-row-form) env)
    (svex-eval (ts-settings-port 5 "rx_index") env) (svex-eval (ts-settings-port 8 "opcode") env)
    (svex-eval (ts-settings-port 8 "low_byte") env) (svex-eval (ts-settings-port 8 "high_byte") env)
    (svex-eval (ts-settings-port 8 "checksum") env) (svex-eval (ts-settings-port 8 "length") env)))
(defthmd ts-uart-decoded-data-in-a-canonical-receiver
  (equal (nth 6 (s14-rx-decode (list phase count index shift meta sync valid byte))) (if (equal valid 1) byte nil))
  :hints (("Goal" :in-theory (union-theories '(s14-rx-decode nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-reference-byte-is-present-on-the-valid-clock
  (implies (s14-rxp s) (equal (nth 6 (s14-rx-decode s)) (if (equal (nth 6 s) 1) (nth 7 s) nil)))
  :hints (("Goal" :use ((:instance ts-uart-decoded-data-in-a-canonical-receiver (phase (nth 0 s)) (count (nth 1 s)) (index (nth 2 s)) (shift (nth 3 s)) (meta (nth 4 s)) (sync (nth 5 s)) (valid (nth 6 s)) (byte (nth 7 s))))
           :in-theory (union-theories '(s14-rxp s14-canonical-rx) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-reference-receiver-supplies-the-parser-step
  (let* ((env (ts-row-edge-env rst rx prior)) (state (s14-fitted-receiver-view prior)))
    (implies (and (bitp rst) (s14-rxp state))
             (equal (ts-settings-pin-step env) (ts-uart-step-from-received-byte rst (s14-rx-decode state) env))))
  :hints (("Goal" :cases ((equal rst 0)) :use (ts-rng-reset-contact-is-the-qualified-service-pin
                         ts-uart-released-inputs-are-the-real-receiver-valid-bit-and-byte)
           :in-theory (union-theories '(bitp ts-settings-pin-step ts-settings-decoded-kind ts-settings-reset-p
                  ts-settings-clear-p ts-settings-accepted-p ts-settings-valid-frame-end-p ts-settings-commit-p ts-settings-canceled-p
                  ts-settings-captures-p ts-uart-command-step ts-uart-step-from-received-byte ts-uart-reference-byte-is-present-on-the-valid-clock
                  s14-rxp s14-rx-widths unsigned-byte-p integer-range-p car-cons cdr-cons (:e expt) (:e integerp) (:e equal))
                                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Induct jointly over incoming serial bits, receiver state and fitted service state.

(defund ts-uart-service-controls-defined-p (env)
  (ts-product-clock-defined-operands-p '(1 1 4 9)
    (list (ts-row-pre-contact-term "sending") (ts-control-core-busy-form) (ts-control-phase-form) (ts-settings-commit-row-field)) env))
(defun ts-uart-service-history-p (pins prior)
  (if (endp pins) t
    (and (bitp (caar pins)) (bitp (cadar pins))
         (ts-uart-service-controls-defined-p (ts-row-edge-env (caar pins) (cadar pins) prior))
         (ts-uart-service-history-p (cdr pins) (ts-row-state-after prior (car pins))))))
(defun ts-uart-next-receiver (rst rx receiver)
  (if (equal rst 0) (acl2::tp-rx-reset) (acl2::tp-rx rx receiver)))
(defun ts-uart-reference-steps (pins prior receiver)
  (if (endp pins) nil
    (let* ((rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env rst rx prior)))
      (cons (ts-uart-step-from-received-byte rst receiver env)
            (ts-uart-reference-steps (cdr pins) (ts-row-state-after prior (car pins)) (ts-uart-next-receiver rst rx receiver))))))
(defthmd ts-uart-service-controls-and-receiver-type-all-parser-inputs
  (let ((env (ts-row-edge-env rst rx prior)))
    (implies (and (bitp rst) (s14-rxp (s14-fitted-receiver-view prior)) (bitp (svex-eval (ts-uart-reset-memory) env))
                  (ts-uart-service-controls-defined-p env))
             (ts-parser-interface-defined-p env)))
  :hints (("Goal" :use (ts-uart-the-receiver-supplies-both-parser-input-types ts-rng-reset-contact-is-the-qualified-service-pin)
           :in-theory (union-theories '(ts-uart-service-controls-defined-p ts-parser-interface-defined-p ts-parser-interface-forms
                        ts-product-clock-defined-operands-p ts-uart-known-bits-have-width-one
                        car-cons cdr-cons endp (:e natp) (:e consp) (:e endp)) (theory 'minimal-theory)))))
(defthmd ts-uart-the-next-pin-clock-has-the-reference-receiver-and-known-reset-level
  (let* ((rst (caar pins)) (rx (cadar pins)) (next (ts-row-state-after prior (car pins)))
         (env (ts-row-edge-env (caadr pins) (cadadr pins) next)))
    (implies (and (bitp rst) (bitp rx) (s14-rxp (s14-fitted-receiver-view prior))
                  (equal receiver (s14-rx-decode (s14-fitted-receiver-view prior))))
             (and (s14-rxp (s14-fitted-receiver-view next))
                  (equal (s14-rx-decode (s14-fitted-receiver-view next)) (ts-uart-next-receiver rst rx receiver))
                  (bitp (svex-eval (ts-uart-reset-memory) env)))))
  :hints (("Goal" :use ((:instance ts-receiver-clock-preserves-typing-and-emits-reference-state (rst (caar pins)) (rx (cadar pins)))
                        (:instance ts-uart-next-edge-knows-the-previous-reset-level
                                   (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins))))
           :in-theory (union-theories '(ts-row-state-after ts-uart-next-receiver car-cons cdr-cons mv-nth (:e mv-nth)
                                       (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-uart-all-reference-bytes-give-the-physical-steps
  (implies (and (ts-uart-service-history-p pins prior) (s14-rxp (s14-fitted-receiver-view prior))
                (equal receiver (s14-rx-decode (s14-fitted-receiver-view prior)))
                (bitp (svex-eval (ts-uart-reset-memory) (ts-row-edge-env (caar pins) (cadar pins) prior))))
           (and (ts-parser-interface-history-p pins prior)
                (equal (ts-settings-decoded-steps pins prior) (ts-uart-reference-steps pins prior receiver))))
  :hints (("Goal" :induct (ts-uart-reference-steps pins prior receiver)
           :in-theory (union-theories '((:induction ts-uart-reference-steps) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use (ts-uart-the-next-pin-clock-has-the-reference-receiver-and-known-reset-level
                               (:instance ts-uart-service-controls-and-receiver-type-all-parser-inputs (rst (caar pins)) (rx (cadar pins)))
                               (:instance ts-uart-reference-receiver-supplies-the-parser-step (rst (caar pins)) (rx (cadar pins))))
           :expand ((ts-uart-service-history-p pins prior) (ts-parser-interface-history-p pins prior)
                    (ts-settings-decoded-steps pins prior) (ts-uart-reference-steps pins prior receiver))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-parser-interface-history-p pins prior) (ts-settings-decoded-steps pins prior)
                                   (ts-uart-reference-steps pins prior receiver))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))))
(defthmd ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-uart-service-history-p pins start))
             (and (ts-parser-interface-history-p pins start)
                  (equal (ts-settings-decoded-steps pins start) (ts-uart-reference-steps pins start (acl2::tp-rx-reset))))))
  :hints (("Goal" :use ((:instance ts-uart-all-reference-bytes-give-the-physical-steps
                                    (prior (ts-row-state-after powerup (list 0 first-rx))) (receiver (acl2::tp-rx-reset)))
                         (:instance ts-asserted-reset-initializes-the-fitted-receiver (prior powerup) (rx first-rx))
                         (:instance ts-uart-next-edge-knows-the-previous-reset-level (prior powerup) (rst 0) (rx first-rx)
                                    (next-rst (caar pins)) (next-rx (cadar pins))))
           :in-theory (union-theories '(ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth) (:e s14-rxp)
                                       (:e s14-rx-decode) (:e acl2::tp-rx-reset) (:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-uart-generator-from-serial (pins start)
  (cadr (ts-rng-replay-actions (ts-settings-actions (ts-uart-reference-steps pins start (acl2::tp-rx-reset)) 0)
                               '(1 0) '(1 0))))

(defthmd ts-uart-configured-first-edge-starts-the-reference-byte-history
  (let ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
    (implies (and (acl2::s14-pu-row-p row) (ts-uart-service-history-p pins start))
             (and (ts-parser-interface-history-p pins start)
                  (equal (ts-settings-decoded-steps pins start) (ts-uart-reference-steps pins start (acl2::tp-rx-reset))))))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                         (:instance ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes
                                    (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))))
           :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p ts-row-state-after
                                       car-cons cdr-cons mv-nth (:e mv-nth)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-uart-serial-byte-history-supplies-the-fitted-tape-token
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
                         (car (acl2::ts-sample scores table (ts-uart-generator-from-serial pins start)))))))
  :hints (("Goal" :use (ts-parser-reset-and-inputs-supply-the-seed-history-for-the-tape-token
                         (:instance ts-uart-reset-and-serial-bits-supply-the-decoded-command-bytes
                           (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
           :in-theory (union-theories '(ts-uart-generator-from-serial ts-settings-replayed-generator) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
