(in-package "SV")

(include-book "source-observed-tape-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; The tape request appears twice: once at the core port and once at the RAM enable.
(defund s260-tape-fetch-quiet-paths ()
 (cons "done" (remove-equal '("core" . "tape_read") (remove-equal '("tape_ram" . "CEB") *s260-work-enable-paths*))))
(defund s260-fetch-with-stopped-engines () (append (s260-first-fetch-bits) (cdr (s260-parked-bits))))
(defund s260-fetch-engine-inputs () (append '(("clk" . 0) ("rst_n" . 1)) (s260-fetch-with-stopped-engines)))
(defthmd s260-first-tape-read-controls-checked
 (and (s260-exact-integer-ports-p (s260-tape-fetch-quiet-paths) (s260-instrumented-ports) (s260-first-fetch-inputs) (repeat (len (s260-tape-fetch-quiet-paths)) 0))
      (s260-internal-keys-p (s260-fetch-with-stopped-engines)) (true-listp (s260-first-fetch-bits))
      (equal (s260-specialize-expressions (s260-raised-expressions (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports))
                    (car (s260-machine))) (s260-fetch-engine-inputs)) '(0 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-exact-integer-ports-p) (:e s260-tape-fetch-quiet-paths) (:e s260-first-fetch-inputs)
                (:e s260-instrumented-ports) (:e repeat) (:e len) (:e s260-first-fetch-bits) (:e true-listp) (:e s260-internal-keys-p)
                (:e s260-fetch-with-stopped-engines) (:e s260-fetch-engine-inputs) (:e s260-specialize-expressions) (:e s260-raised-expressions)
                (:e s260-port-rhses) (:e s260-parked-engines) (:e s260-machine) (:e car)) (theory 'minimal-theory)))))
(defthmd s260-fetch-sample-bindings
 (and (implies (s260-binding-agrees-p (s260-first-fetch-bits) prior)
          (s260-binding-agrees-p (s260-first-fetch-inputs) (s260-driving-env prior 0 1 rx fixed)))
      (implies (s260-binding-agrees-p (s260-fetch-with-stopped-engines) prior)
          (s260-binding-agrees-p (s260-fetch-engine-inputs) (s260-driving-env prior 0 1 rx fixed))))
 :hints (("Goal" :use (s260-first-cursor-checked s260-first-tape-read-controls-checked (:instance s260-driving-released-low-clock (before prior))
     (:instance s260-internal-bindings-see-prior (bits (s260-first-fetch-bits)) (level 0) (rst 1))
     (:instance s260-internal-bindings-see-prior (bits (s260-fetch-with-stopped-engines)) (level 0) (rst 1)))
    :in-theory (union-theories '(s260-first-fetch-inputs s260-fetch-engine-inputs s260-identity-bindings-append (:e true-listp)) (theory 'minimal-theory)))))
(defthmd s260-other-first-fetch-enables-are-zero
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (s260-binding-agrees-p (s260-first-fetch-bits) prior) (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre)))
 :hints (("Goal" :use (s260-first-tape-read-controls-checked s260-fetch-sample-bindings
         (:instance s260-exact-integer-ports-denote (paths (s260-tape-fetch-quiet-paths)) (table (s260-instrumented-ports))
              (bindings (s260-first-fetch-inputs)) (words (repeat (len (s260-tape-fetch-quiet-paths)) 0)) (env (s260-driving-env prior 0 1 rx fixed)))
         (:instance s260-zero-words-imply-quiet (paths (s260-tape-fetch-quiet-paths)) (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
         :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-no-iterative-launch-at-first-read
  (implies (and (4vec-p rx) (s260-binding-agrees-p (s260-fetch-with-stopped-engines) prior))
    (equal (s260-port-values (s260-parked-engines) (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) '(0 0)))
  :hints (("Goal" :use (s260-fetch-sample-bindings s260-first-tape-read-controls-checked s260-parked-after-engines-checked
            (:instance s260-specialized-expressions-denote (bindings (s260-fetch-engine-inputs))
              (xs (s260-raised-expressions (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports)) (car (s260-machine))))
              (env (s260-driving-env prior 0 1 rx fixed)))
            (:instance s260-raised-expressions-denote (xs (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports))) (next (car (s260-machine))) (rst 1))
            (:instance s260-projected-expressions-denote (paths (s260-parked-engines)) (table (s260-instrumented-ports))
              (env (s260-driving-env (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 1 rx fixed)) 1 1 rx fixed))))
    :in-theory (union-theories '(s260-instrumented-rise s260-evaluate-list-of-integers (:e integer-listp)
                                 mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-iterative-bits-in-parked-state
 (implies (equal (s260-key-values (strip-cars (s260-parked-bits)) env) (list busy 0 0))
     (s260-binding-agrees-p (cdr (s260-parked-bits)) env))
 :hints (("Goal" :in-theory (union-theories '(s260-key-values s260-binding-agrees-p (:e s260-parked-bits) (:e strip-cars)
       (:e car) (:e cdr) (:e svar-p) (:e consp) (:e endp) endp atom cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-engines-and-cursor-after-launch
 (let ((next (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
           (eql (nth 1 (s260-nonrunning-actions s)) 1))
    (s260-binding-agrees-p (s260-fetch-with-stopped-engines) next)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-accepted-launch-establishes-first-cursor s260-parked-controls-after-rise s260-parked-physical-command
              s260-nonrunning-facts-at-launch s260-first-tape-read-controls-checked
        (:instance s260-iterative-bits-in-parked-state (busy 1) (env (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))))
    :in-theory (union-theories '(s260-command-invariant s260-fetch-with-stopped-engines s260-identity-bindings-append
              s260-bit-pins-are-four-state (:e 4vec-?*) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-first-read-port-p (path) (member-equal path (s260-tape-fetch-quiet-paths)))
(defund s260-first-read-ports-p (paths) (subsetp-equal paths (s260-tape-fetch-quiet-paths)))
(defthmd s260-first-read-port-zero
  (implies (and (s260-first-read-port-p path) (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre)) (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-tape-fetch-quiet-paths)) (sample pre)))
          :in-theory (enable s260-first-read-port-p))))
(defthmd s260-first-read-ports-zero
  (implies (and (s260-first-read-ports-p paths) (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre))
            (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-tape-fetch-quiet-paths)))) :in-theory (enable s260-first-read-ports-p))))
(deftheory s260-first-read-observer-theory
  (union-theories '(s260-first-read-port-zero s260-first-read-ports-zero (:e s260-first-read-port-p) (:e s260-first-read-ports-p))
      (theory 's260-observer-low-theory)))
(defthmd s260-first-read-local-rows
  (implies (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre)
        (and (not (s260-local-bank-rows *s14-model-banks* t pre post)) (not (s260-local-bank-rows *s14-model-banks* nil pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth)) (theory 's260-first-read-observer-theory))
           :do-not-induct t)))
(defthmd s260-first-read-cache-rows
  (implies (and (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
           :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-first-read-observer-theory)))))
(defthmd s260-first-read-no-rom-or-tape-write
  (implies (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre)
       (and (not (s260-rom-rows pre post)) (not (s260-tape-row t pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row) (theory 's260-first-read-observer-theory)))))
(defthmd s260-first-read-only-tape-reads
  (implies (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre)
      (and (not (s260-source-access-rows t pre post)) (equal (s260-source-access-rows nil pre post) (s260-tape-row nil pre post))))
  :hints (("Goal" :use (s260-first-read-local-rows s260-first-read-no-rom-or-tape-write)
           :in-theory (union-theories '(s260-source-access-rows s260-first-read-cache-rows booleanp (:e binary-append) (:e booleanp)
                      (:e bitp) (:e member-equal) s260-append-null-of-list s260-tape-row-is-list binary-append endp atom) (theory 'minimal-theory)))))
(defthmd s260-first-read-no-issue
  (implies (and (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0)))
           (equal (s260-issued-computation pre post) nil))
  :hints (("Goal" :use (s260-parked-engine-end-signals)
                  :in-theory (union-theories '(s260-issued-computation s260-engine-launch) (theory 's260-first-read-observer-theory)))))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-idle-uart-with-unused-data
 (let ((s (list (list 0 i k l h c) (list counter bit shift 0))))
  (implies (s14-idle-transmitterp s)
    (let ((next (s14-transmit-step s 1 0 kind tok)))
      (and (equal (s14-wire-level next) 1) (s14-idle-transmitterp next)))))
 :rule-classes nil)
(defthmd s260-idle-uart-with-arbitrary-registers
 (implies (s14-idle-transmitterp s)
    (let ((next (s14-transmit-step s 1 0 kind tok)))
      (and (equal (s14-wire-level next) 1) (s14-idle-transmitterp next))))
 :hints (("Goal" :do-not '(preprocess)
     :use ((:instance s260-idle-uart-with-unused-data (i (cadar s)) (k (caddar s)) (l (cadddr (car s))) (h (car (cddddr (car s))))
                  (c (cadr (cddddr (car s)))) (counter (caadr s)) (bit (cadadr s)) (shift (caddr (cadr s)))))
     :expand ((s14-idle-transmitterp s))
     :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-empty-serializer-view-is-idle
 (implies (and (s14-ghost-agrees s g) (not (s14-ghost-view g))) (s14-idle-transmitterp s))
 :hints (("Goal" :in-theory (union-theories '(s14-ghost-agrees s14-ghost-valid s14-ghost-view s14-ref-phase car-cons cdr-cons
                    (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-released-idle-uart-without-request
 (b* ((pins (list 1 rx)) ((mv next pre post) (s260-instrumented-rise prior pins fixed)))
  (implies (and (bitp rx) (s14-idle-transmitterp (s260-saved-transmitter prior fixed)) (equal (s260-pin "respond" pre) 0))
    (and (s14-idle-transmitterp (s260-saved-transmitter next fixed)) (equal (s260-pin "uart_tx" post) 1))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-response-step-on-source (pins (list 1 rx)))
         (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
         (:instance s260-idle-uart-with-arbitrary-registers (s (s260-saved-transmitter prior fixed))
           (kind (s260-pin "kind" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
           (tok (s260-pin "response_token" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
      :in-theory (union-theories '(s260-same-service-state s260-same-command-contact (:e s260-original-name-p)
                 s260-tx-response-step s260-measured-command-fields (:e bitp) car-cons cdr-cons)
                 (theory 'minimal-theory)))))
(defthmd s260-tx-idle-at-first-launch
 (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (s14-idle-transmitterp (s260-saved-transmitter next fixed))))
 :hints (("Goal" :use (s260-tx-after-command s260-nonrunning-facts-at-launch s260-no-packet-while-already-transmitting
          (:instance s260-empty-serializer-view-is-idle (s (s260-saved-transmitter (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))
                    (g (s260-next-command-ghost prior rx fixed g))))
      :in-theory (union-theories '(s260-reply-after-command (:e consp) (:e equal)) (theory 'minimal-theory)))))

(defconst *s260-first-read-fields* '("respond" "busy" ("core" . "pc") ("core" . "age")))
(defthmd s260-first-read-fields-certified
 (s260-projected-circuit-okp *s260-first-read-fields* '("clear") '("c") '("c" 1 0 0) (s260-instrumented-ports) (s260-first-fetch-inputs))
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports) (:e s260-first-fetch-inputs)) (theory 'minimal-theory)))))
(defthmd s260-first-read-fields-from-clear
 (equal (svexlist-eval '("c" 1 0 0) (pairlis$ '("c") (s260-port-values '("clear") pre))) (list (s260-pin "clear" pre) 1 0 0))
 :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-env-lookup pairlis$ s260-port-values s260-pin))))
(defthmd s260-first-read-fields-as-pins
 (equal (s260-port-values *s260-first-read-fields* pre)
        (list (s260-pin "respond" pre) (s260-pin "busy" pre) (s260-core-pin "pc" pre) (s260-core-pin "age" pre)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthmd s260-first-read-sampled-fields
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (s260-binding-agrees-p (s260-first-fetch-bits) prior)
     (and (equal (s260-pin "respond" pre) (s260-pin "clear" pre)) (equal (s260-pin "busy" pre) 1)
          (equal (s260-core-pin "age" pre) 0) (equal (s260-core-pin "pc" pre) 0))))
 :hints (("Goal" :use (s260-fetch-sample-bindings s260-first-read-fields-certified
       (:instance s260-projected-circuit-denotes (outputs *s260-first-read-fields*) (inputs '("clear")) (locals '("c"))
                  (exprs '("c" 1 0 0)) (table (s260-instrumented-ports)) (pins (s260-first-fetch-inputs)) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-first-read-fields-from-clear s260-first-read-fields-as-pins s260-instrumented-rise mv-nth (:e zp) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-tape-read-record-is-one-effect
 (b* ((row (list :tape '(:tape 0) tok)) (owner (car ghost)))
  (implies (and (s260-zero-pins-p (s260-tape-fetch-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
                (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "busy" pre) 1)
                (equal (s260-core-pin "age" pre) 0) (equal (s260-core-pin "pc" pre) 0)
                (equal (s260-pin "uart_tx" post) 1) (equal (s260-tape-row nil pre post) (list row)))
      (equal (s260-observe-source-edge pre post edge ghost)
             (list (list '((:uart-tx . 1)) (list (list :read owner '(:tape 0) tok))) (list owner (list row))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-read-only-tape-reads s260-first-read-no-rom-or-tape-write s260-first-read-no-issue)
    :in-theory (union-theories '(s260-observe-source-edge s260-effect-rows s260-issue-events s260-reorder-source-reads
             (:e s260-pin-word) (:e nth) (:e natp) (:e len) (:e unary--) s260-core-pin assoc-equal remove1-equal
             binary-append (:e binary-append) (:e s260-effect-rows) (:e s260-issue-events) (:e remove1-equal) (:e equal) (:e natp)
             (:e integerp) (:e bitp) (:e eql) (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 's260-first-read-observer-theory)))))

(defthmd s260-controlled-first-compute-observation
 (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (s260-binding-agrees-p (s260-first-fetch-bits) prior)
           (s260-binding-agrees-p (s260-fetch-with-stopped-engines) prior)
           (equal (nth 0 (cadr (s260-saved-front prior fixed))) 0)
           (s14-idle-transmitterp (s260-saved-transmitter prior fixed))
           (equal (s260-tape-row nil pre post) (list (list :tape '(:tape 0) tok))))
     (equal (s260-observe-source-edge pre post edge ghost)
          (list (list '((:uart-tx . 1)) (list (list :read (car ghost) '(:tape 0) tok))) (list (car ghost) (list (list :tape '(:tape 0) tok)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-other-first-fetch-enables-are-zero s260-no-iterative-launch-at-first-read
        s260-released-clock-after-empty-parser-has-clear-low s260-first-read-sampled-fields s260-released-idle-uart-without-request
        s260-parked-released-reset-pin (:instance s260-tape-read-record-is-one-effect
                (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
      :in-theory (union-theories '(s260-bit-pins-are-four-state) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-compute-edge-emits-only-the-reference-tape-read
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history)))
      (tok (car (acl2::tp-get :tape ref))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 launch-rx) fixed)) ((mv & pre post) (s260-instrumented-rise launched (list 1 fetch-rx) fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp launch-rx) (bitp fetch-rx))
       (equal (s260-observe-source-edge pre post (1+ owner) (list owner nil))
              (list (list '((:uart-tx . 1)) (list (list :read owner '(:tape 0) tok))) (list owner (list (list :tape '(:tape 0) tok)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-context-from-reset stories260k-rtl-first-compute-read-records-the-first-reference-token-at-slot-zero
        (:instance s260-accepted-launch-establishes-first-cursor (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx launch-rx) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
        (:instance s260-engines-and-cursor-after-launch (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx launch-rx) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
        (:instance s260-parser-after-launch-is-at-index-zero (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx launch-rx) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
        (:instance s260-tx-idle-at-first-launch (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx launch-rx) (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
        (:instance s260-controlled-first-compute-observation (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 launch-rx) (s260-source-configuration)))) (rx fetch-rx) (fixed (s260-source-configuration))
                    (tok (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (ghost (list (1+ (len history)) nil))))
       :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-reference-launch-tape-and-serial-prefix
 (b* (((mv ref & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (not (acl2::tp-get :plan s)) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (and (not (acl2::tp-get :partial ref)) (equal (acl2::tp-get :tape ref) (acl2::tp-get :tape s))
          (equal (acl2::tp-get :index ref) 0) (equal (acl2::tp-get :age ref) 0))))
 :hints (("Goal" :use (s260-nonrunning-facts-at-launch (:instance s260-returned-frame-empties-prefix (byte (nth 6 (acl2::tp-get :rx s))) (partial (acl2::tp-get :partial s)))) :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <) (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len) s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))

(defthmd s260-first-reference-instruction-block
 (implies (posp n)
   (and (consp (acl2::tp-plan 0 n)) (equal (car (acl2::tp-plan 0 n)) (acl2::tp-block nil '((:copy (:token) (:tape acl2::pos))) 0 0))))
 :hints (("Goal" :expand ((acl2::tp-plan 0 n))
     :in-theory (union-theories '(posp zp acl2::tp-position acl2::tp-block binary-append car-cons cdr-cons endp atom (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-reference-first-copy-transaction
 (let ((result (ifix (car tape))))
   (equal (acl2::tp-transaction (acl2::tp-decode (acl2::tp-block nil '((:copy (:token) (:tape acl2::pos))) 0 0) 0) ram rom tape)
          (list :copy (list (list '(:tape 0) result)) '(:token) result)))
 :hints (("Goal" :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-read acl2::tp-address acl2::tp-value)
                 (acl2::tp-write)) :do-not-induct t)))
(defthmd s260-engine-first-copy-read
 (b* ((tape (acl2::tp-get :tape s)) (owner (acl2::tp-get :owner s)) ((mv next effects commit) (acl2::tp-engine rom s)))
  (implies (and (posp n) (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 n)) (equal (acl2::tp-get :index s) 0)
                (equal (acl2::tp-get :age s) 0) (not (acl2::tp-get :tx s)))
    (and (not (acl2::tp-get :tx next)) (not commit)
         (equal effects (list (list :read owner '(:tape 0) (ifix (car tape))))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-reference-instruction-block (:instance s260-reference-first-copy-transaction (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
   :in-theory (union-theories '(acl2::tp-engine s260-reference-first-copy-transaction s260-reference-get-after-set acl2::tp-reads
     (:e acl2::tp-block) (:e acl2::tp-decode) (:e acl2::tp-slot) nth (:e zp) (:e eql) (:e eq) (:e binary-+) (:e integerp) (:e nfix) (:e unary--)
     (:e member-equal) mv-nth car-cons cdr-cons endp atom (:e consp) (:e endp) (:e equal) (:e atom) (:e not)) (theory 'minimal-theory)))))
(defthmd s260-new-parser-cannot-complete-a-frame
 (not (car (acl2::tp-packet byte nil)))
 :hints (("Goal" :in-theory (enable acl2::tp-packet))))
(defthmd s260-cycle-first-copy-read
 (b* ((tape (acl2::tp-get :tape s)) (owner (acl2::tp-get :owner s)) ((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (posp n) (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 n)) (equal (acl2::tp-get :index s) 0)
                (equal (acl2::tp-get :age s) 0) (not (acl2::tp-get :tx s)) (not (acl2::tp-get :partial s)))
    (and (not (acl2::tp-get :tx next)) (not commit) (equal effects (list (list :read owner '(:tape 0) (ifix (car tape))))))))
 :hints (("Goal" :use (s260-first-reference-instruction-block
           (:instance s260-engine-first-copy-read (s (acl2::tp-set :partial (cadr (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) nil))
                                       (acl2::tp-set :rx (acl2::tp-rx rx (acl2::tp-get :rx s)) s)))))
      :in-theory (union-theories '(acl2::tp-cycle acl2::tp-dispatch s260-new-parser-cannot-complete-a-frame s260-reference-get-after-set
                s260-packet-has-two-values mv-nth (:e zp) (:e binary-+) (:e eql) (:e acl2::tp-kind) (:e equal) (:e acl2::tp-token)
                car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-reference-first-read-after-the-launch
 (b* ((ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history))) (tok (car (acl2::tp-get :tape ref)))
      ((mv start & &) (acl2::tp-cycle (list 1 launch-rx) owner rom ref)) ((mv next effects commit) (acl2::tp-cycle (list 1 fetch-rx) (1+ owner) rom start)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp launch-rx))
       (and (not (acl2::tp-get :tx next)) (not commit) (equal effects (list (list :read owner '(:tape 0) tok))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-context-from-reset s260-first-launch-after-reset-has-no-cached-tokens
        s260-reset-establishes-command-invariant
        (:instance s260-reference-tape-width-under-command-prefix (pins history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (s (acl2::tp-reset)) (g nil))
        (:instance s260-first-tape-token-is-an-integer (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))
        (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
        (:instance s260-reference-at-launch-is-quiet (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (rx launch-rx) (edge (1+ (len history))))
        (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (rx launch-rx) (edge (1+ (len history))))
        (:instance s260-launched-reference-plan (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (rx launch-rx) (edge (1+ (len history))))
        (:instance s260-cycle-first-copy-read (s (mv-nth 0 (acl2::tp-cycle (list 1 launch-rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (n (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (rx fetch-rx) (edge (1+ (1+ (len history))))))
      :in-theory (union-theories '(s260-command-invariant s260-reference-coordinate posp nfix ifix cons-equal
                  (:e nfix) (:e integerp) (:e <) (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::unsigned-byte-listp) (:type-prescription len) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-consume-physical-read-record
 (b* (((mv next effects commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (equal effects (list (list :read owner '(:tape 0) tok))) (not commit) (not (acl2::tp-get :tx next)))
     (equal (acl2::tp-v2-matches (cons p rest) (cons (list '((:uart-tx . 1)) (list (list :read owner '(:tape 0) tok))) records) edge rom s)
            (acl2::tp-v2-matches rest records (1+ edge) rom next))))
 :hints (("Goal" :expand ((:free (r) (acl2::tp-v2-matches (cons p rest) (cons r records) edge rom s)))
      :in-theory (union-theories '(s260-records-match-their-own-effects true-listp len endp atom (:e true-listp) (:e len) (:e consp) (:e acl2::tp-tx-pin)
                   (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-fetch-continues-with-matched-reads
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history))) (edge (1+ owner))
      (p (list 1 fetch-rx)) (tok (car (acl2::tp-get :tape ref))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 launch-rx) fixed)) ((mv next & &) (s260-instrumented-rise launched p fixed))
      ((mv start & &) (acl2::tp-cycle (list 1 launch-rx) owner rom ref)) ((mv model & &) (acl2::tp-cycle p edge rom start)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions ref)) 1)
                 (bitp launch-rx) (bitp fetch-rx))
       (equal (acl2::tp-v2-matches (cons p suffix) (s260-observed-trace (cons p suffix) launched fixed edge (list owner nil)) edge rom start)
              (acl2::tp-v2-matches suffix (s260-observed-trace suffix next fixed (1+ edge) (list owner (list (list :tape '(:tape 0) tok)))) (1+ edge) rom model))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-reference-first-read-after-the-launch stories260k-rtl-first-compute-edge-emits-only-the-reference-tape-read
           (:instance s260-consume-physical-read-record (p (list 1 fetch-rx)) (edge (1+ (1+ (len history)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 launch-rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (owner (1+ (len history))) (tok (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (rest suffix)
              (records (s260-observed-trace suffix (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 launch-rx) (s260-source-configuration))) (list 1 fetch-rx) (s260-source-configuration))) (s260-source-configuration) (1+ (1+ (1+ (len history)))) (list (1+ (len history)) (list (list :tape '(:tape 0) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))))))
      :expand ((:free (prior fixed edge ghost) (s260-observed-trace (cons (list 1 fetch-rx) suffix) prior fixed edge ghost)))
      :in-theory (union-theories '(nfix natp mv-nth (:e zp) (:e binary-+) (:type-prescription len) (:e integerp) (:e <)
            endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-command-history-through-the-first-compute-read-satisfies-v2
 (b* ((ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (seq (append history (list (list 1 launch-rx) (list 1 fetch-rx))))
      (records (s260-observed-from-reset seq powerup)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions ref)) 1)
                  (bitp launch-rx) (bitp fetch-rx))
       (and (equal (car records) '(((:uart-tx . 1)) ((:reset)))) (acl2::tp-v2-matches seq (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use ((:instance s260-first-fetch-continues-with-matched-reads (suffix nil))
               (:instance stories260k-rtl-v2-after-the-first-accepted-step-continues-with-its-physical-owner (rx launch-rx) (suffix (list (list 1 fetch-rx)))))
       :in-theory (union-theories '(s260-v2-empty (:e endp) endp atom (:e consp)) (theory 'minimal-theory))
       :expand ((:free (prior fixed edge ghost) (s260-observed-trace nil prior fixed edge ghost))))) :rule-classes nil)
