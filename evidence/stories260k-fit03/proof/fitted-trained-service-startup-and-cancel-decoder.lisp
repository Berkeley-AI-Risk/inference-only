; The configured first clock and the independent Reset/CLEAR decision.
(in-package "SV")
(include-book "fitted-trained-service-reached-clock-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd ts-service-known-reset-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-service-true-reset-guard-selects-its-value
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))


(local (defthmd ts-service-zero-reset-input-asserts-cancel
 (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env 0 rx prior)) 1)
 :hints (("Goal" :use (
        (:instance ts-runidle-the-fitted-service-reset-asserts-cancel (env (ts-row-edge-env 0 rx prior)))
        (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 0)))
   :in-theory (union-theories '(ts-runidle-reset-cancel-contact ts-runidle-reset-guard
     ts-service-known-reset-equality ts-service-true-reset-guard-selects-its-value
     ts-row-eval-of-integer (:e bitp) (:e integerp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-configured-startup-establishes-idle-tape-and-serial-state
 (let* ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
        (rst (caar pins)) (rx (cadar pins))
        (env (ts-row-edge-env rst rx start)))
  (implies (and (acl2::s14-pu-row-p row) (bitp rst) (bitp rx))
   (and (ts-link-agreement-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)))
        (ts-link-core-inputs-p env)
        (equal (svex-eval (ts-control-core-busy-form) env) 0)
        (equal (svex-eval (ts-control-phase-form) env) 0)
        (equal (svex-eval (ts-launch-word 7 "cached" nil) env) 0)
        (ts-lpos-tape-snapshot-p 0 -1 start nil)
        (ts-fp-safe-p start) (ts-iter-initial-engines-p pins start) (ts-dual-lut-ready-p start)
        (equal (ts-rng-configured-words env) '(1 0))
        (equal (ts-rng-current-words env) '(1 0)))))
 :hints (("Goal" :use (
      (:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
      (:instance ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement
         (prior (ts-machine-cold powerup)) (first-rx (cadddr row)))
      ts-runidle-configured-power-up-supplies-the-first-arithmetic-ready-state
      (:instance ts-service-zero-reset-input-asserts-cancel (rx (cadddr row)) (prior (ts-machine-cold powerup)))
      (:instance ts-service-cancel-clears-the-registered-layer-and-sampler-controls
         (env (ts-row-edge-env 0 (cadddr row) (ts-machine-cold powerup))))
      (:instance ts-control-next-phase-is-observed-at-the-next-clock
         (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup)) (next-rst (caar pins)) (next-rx (cadar pins)))
      (:instance ts-launch-the-physical-cursor-observes-each-update
         (field :busy) (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup))
         (next-rst (caar pins)) (next-rx (cadar pins)))
      (:instance ts-launch-reading-a-counter-observes-the-preceding-write
         (width 7) (name "cached") (rst 0) (rx (cadddr row)) (prior (ts-machine-cold powerup))
         (next-rst (caar pins)) (next-rx (cadar pins)))
      (:instance ts-rng-asserted-service-reset-establishes-all-four-words
         (rx (cadddr row)) (prior (ts-machine-cold powerup)) (next-rst (caar pins)) (next-rx (cadar pins)))
      (:instance ts-tape-the-empty-tape-needs-no-fitted-memory-initialization
         (prior (ts-row-state-after (ts-machine-cold powerup) (list 0 (cadddr row)))))
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-row-edge-env (caar pins) (cadar pins) (ts-row-state-after (ts-machine-cold powerup) (list 0 (cadddr row)))))))
   :in-theory (union-theories '(ts-configured-first-rise ts-row-state-after acl2::s14-pu-row-p
       ts-launch-observe ts-head-clock-field
       unsigned-byte-p integer-range-p car-cons cdr-cons mv-nth (:e mv-nth) (:e equal)
       (:e expt) (:e <) (:e integerp) (:e bitp) (:e member-equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-parser-and-interface-types-cover-the-seed-decoder
 (implies (and (ts-parser-interface-defined-p env) (ts-parser-registers-defined-p nil env))
   (ts-settings-fields-defined-p env))
 :hints (("Goal" :use (
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(5 "rx_index")))
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "opcode")))
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "low_byte")))
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "high_byte")))
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "checksum")))
     (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length"))))
   :in-theory (union-theories '(ts-parser-interface-defined-p ts-parser-interface-forms
       ts-parser-registers-defined-p ts-parser-register-forms ts-settings-fields-defined-p ts-settings-raw-fields
       ts-product-clock-defined-operands-p endp car-cons cdr-cons (:e ts-parser-register-fields)
       (:e consp) (:e endp) (:e natp) (:e equal) (:e member-equal) (:e car) (:e cdr))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-only-reset-and-clear-cancel-an-independent-parser-action
 (equal (member-equal (ts-settings-decoded-kind env) '(:reset :clear))
        (cond ((ts-settings-reset-p env) '(:reset :clear))
              ((ts-settings-clear-p env) '(:clear))
              (t nil)))
 :hints (("Goal" :in-theory (union-theories '(ts-settings-decoded-kind member-equal
      (:e member-equal) (:e equal) (:e consp)) (theory 'minimal-theory))))))

(defthmd ts-service-a-fitted-cancel-bit-matches-the-independent-parser-action
 (let* ((env (ts-row-edge-env rst rx prior))
        (receiver (s14-fitted-receiver-view prior))
        (byte (nth 6 (s14-rx-decode receiver)))
        (action (ts-packet-command-step (ts-packet-control-row rst rx env) byte (ts-packet-model-state nil env))))
  (implies (and (bitp rst) (s14-rxp receiver)
                (ts-parser-interface-defined-p env)
                (ts-parser-registers-defined-p nil env))
   (equal (svex-eval (ts-control-cancel-form) env)
          (if (member-equal (car action) '(:reset :clear)) 1 0))))
 :hints (("Goal" :use (
      (:instance ts-service-the-parser-and-interface-types-cover-the-seed-decoder
         (env (ts-row-edge-env rst rx prior)))
      (:instance ts-settings-the-fitted-decoder-implements-the-three-service-tests
         (env (ts-row-edge-env rst rx prior)))
      (:instance ts-service-only-reset-and-clear-cancel-an-independent-parser-action
         (env (ts-row-edge-env rst rx prior)))
      ts-uart-reference-receiver-supplies-the-parser-step
      (:instance ts-packet-model-registers-classify-the-reference-byte
         (env (ts-row-edge-env rst rx prior)) (receiver (s14-rx-decode (s14-fitted-receiver-view prior)))))
   :in-theory (union-theories '(ts-settings-pin-step ts-settings-canceled-p car-cons (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
