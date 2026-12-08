(in-package "SV")

(include-book "source-cached-step-issue-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; No memory port is active on issue.

(defthmd s260-reference-read-ports-inactive-at-issue
  (equal (s260-reference-read-port-rows pc 2 tx) nil)
  :hints (("Goal"
           :use ((:instance s260-reference-local-read-rows-are-empty-after-clock-zero
                   (banks *s14-model-banks*) (age 2)))
           :in-theory (union-theories '(s260-reference-read-port-rows
                                        s260-reference-cache-bank-read-rows s260-reference-tape-read-rows
                                        s260-reference-rom-fetch-rows (:e equal) (:e binary-append))
                                      (theory 'minimal-theory)))))

(defconst *s260-issue-inactive-write-paths*
  (append '("done" ("core" . "store") ("tape_ram" . "CEA"))
          (s260-local-write-enable-paths *s14-model-banks*)
          (s260-all-bank-ports '("CEA"))))

(defthmd s260-source-observer-write-ports-are-low-on-the-released-issue-sample
  (s260-exact-integer-ports-p *s260-issue-inactive-write-paths* (s260-instrumented-ports)
    (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age 2))
    (repeat (len *s260-issue-inactive-write-paths*) 0))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exact-integer-ports-p) (:e s260-instrumented-ports)
                                              (:e s260-busy-core-at-age)
                                              (:e len) (:e repeat) (:e binary-append))
                                            (theory 'minimal-theory)))))

(defthmd s260-a-released-issue-clock-samples-no-write-enables
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (s260-busy-age-state-is-cropped prior)
                  (equal (s260-port-values *s260-busy-age-ports* pre) '(1 2)))
             (s260-zero-pins-p *s260-issue-inactive-write-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
                 s260-source-observer-write-ports-are-low-on-the-released-issue-sample
                 s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-the-busy-age-sample-values-supply-the-interior-clock-bindings
                   (env (s260-driving-env prior 0 1 rx fixed)) (age 2))
                 (:instance s260-exact-integer-ports-denote
                   (paths *s260-issue-inactive-write-paths*) (table (s260-instrumented-ports))
                   (bindings (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age 2)))
                   (words (repeat (len *s260-issue-inactive-write-paths*) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zero-words-imply-quiet
                   (paths *s260-issue-inactive-write-paths*)
                   (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise s260-busy-age-state-is-cropped
                                        s260-identity-bindings-append (:e true-listp) (:e natp)
                                        mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-issue-inactive-write-path-p (path)
  (member-equal path *s260-issue-inactive-write-paths*))

(defund s260-issue-inactive-write-paths-p (paths)
  (subsetp-equal paths *s260-issue-inactive-write-paths*))

(defthmd s260-inactive-issue-write-pin-is-zero
  (implies (and (s260-issue-inactive-write-path-p path)
                (s260-zero-pins-p *s260-issue-inactive-write-paths* pre))
           (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set
                         (paths *s260-issue-inactive-write-paths*) (sample pre)))
           :in-theory (enable s260-issue-inactive-write-path-p))))

(defthmd s260-inactive-issue-write-port-group-is-zero
  (implies (and (s260-issue-inactive-write-paths-p paths)
                (s260-zero-pins-p *s260-issue-inactive-write-paths* pre))
           (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all *s260-issue-inactive-write-paths*)))
           :in-theory (enable s260-issue-inactive-write-paths-p))))

(deftheory s260-issue-inactive-write-observer-theory
  (union-theories '(s260-inactive-issue-write-pin-is-zero s260-inactive-issue-write-port-group-is-zero
                    (:e s260-issue-inactive-write-path-p) (:e s260-issue-inactive-write-paths-p))
                  (theory 's260-observer-low-theory)))

(defthmd s260-quiet-local-write-ports-have-no-issue-write-rows
  (implies (s260-zero-pins-p *s260-issue-inactive-write-paths* pre)
           (not (s260-local-bank-rows *s14-model-banks* t pre post)))
  :hints (("Goal" :do-not-induct t
           :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth))
                                      (theory 's260-issue-inactive-write-observer-theory)))))

(defthmd s260-quiet-cache-write-ports-have-no-issue-write-rows
  (implies (and (s260-zero-pins-p *s260-issue-inactive-write-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half))
           (not (s260-kv-half-row bank unit half t pre post)))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1))
           :in-theory (union-theories '(s260-kv-half-row bitp member-equal)
                                      (theory 's260-issue-inactive-write-observer-theory)))))

(defthmd s260-the-observer-reports-no-write-with-inactive-issue-write-ports
  (implies (s260-zero-pins-p *s260-issue-inactive-write-paths* pre)
           (and (not (s260-tape-row t pre post))
                (not (s260-source-access-rows t pre post))))
  :hints (("Goal" :use (s260-quiet-local-write-ports-have-no-issue-write-rows)
           :in-theory (union-theories '(s260-source-access-rows s260-tape-row
                                        s260-quiet-cache-write-ports-have-no-issue-write-rows
                                        (:e bitp) (:e member-equal))
                                      (theory 's260-issue-inactive-write-observer-theory)))))

; Establish the arithmetic request, launch and observed operation.

(defthmd s260-idle-to-busy-expression-is-directed-by-its-request
  (implies (and (member-eq engine '(:root :divider)) (bitp req))
           (equal (s260-specialize-expressions
                    (list (cadr (s260-arithmetic-eqs engine)))
                    (list '("rst_n" . 1) '("cancel_i" . 0) '("busy_q" . 0)
                          '("response_valid_o" . 0)
                          (cons "request_valid_i" req)))
                  (list req)))
  :hints (("Goal" :cases ((eq engine :root) (equal req 0))
           :in-theory (union-theories '(member-equal endp atom eq bitp
                                        (:e equal) (:e consp) (:e bitp)
                                        (:e s260-arithmetic-eqs) (:e car) (:e cdr)
                                        (:e s260-specialize-expressions)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))


(defthmd s260-the-idle-unit-busy-equation-inputs-match-the-registers-and-request
  (implies (and (member-eq engine '(:root :divider)) (bitp req)
                (s260-typed-idle-unit engine cold))
           (s260-binding-agrees-p
             (list '("rst_n" . 1) '("cancel_i" . 0) '("busy_q" . 0)
                   '("response_valid_o" . 0) (cons "request_valid_i" req))
             (s260-engine-edge-env engine cold 1 0 req x d consume)))
  :hints (("Goal" :cases ((eq engine :root) (equal req 0))
           :in-theory (e/d (s260-typed-idle-unit s14-root-cold s14-div-cold bitp
                            s260-engine-edge-env s260-arithmetic-input-names
                            svex-env-lookup s260-binding-agrees-p)
                           (s14-root-idle-inputsp s14-div-idle-inputsp)))))

(defthmd s260-an-idle-engine-saves-the-request-in-busy
  (implies (and (member-eq engine '(:root :divider)) (bitp req)
                (s260-typed-idle-unit engine cold))
           (equal (cadr (s260-engine-edge engine cold 1 0 req x d consume)) req))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-idle-to-busy-expression-is-directed-by-its-request
                 s260-the-idle-unit-busy-equation-inputs-match-the-registers-and-request
                 (:instance s260-the-quiet-unit-has-a-busy-equation-and-it-is-zero)
                 (:instance s260-specialized-expressions-denote
                   (xs (list (cadr (s260-arithmetic-eqs engine))))
                   (bindings (list '("rst_n" . 1) '("cancel_i" . 0) '("busy_q" . 0)
                                   '("response_valid_o" . 0) (cons "request_valid_i" req)))
                   (env (s260-engine-edge-env engine cold 1 0 req x d consume))))
           :in-theory (union-theories '(s260-cdr-of-engine-edge
                         s260-nonempty-svexlist-evaluation-starts-with-the-first-expression
                         svexlist-eval-of-cons svexlist-eval-nil s260-literal-word-evaluates
                         bitp (:e bitp) (:e consp) (:e equal) (:e integerp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-idle-physical-unit-launches-precisely-on-its-request
  (b* ((pins (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (path (append (s260-arithmetic-prefix engine) "busy_q"))
       (req (s260-engine-pin engine "request_valid_i" pre))
       (cold (s260-saved-engine engine prior fixed)))
    (implies (and (bitp rx) (bitp req) (member-eq engine '(:root :divider))
                  (s260-typed-idle-unit engine cold)
                  (equal (s260-engine-pin engine "rst_n" pre) 1)
                  (equal (s260-engine-pin engine "cancel_i" pre) 0))
             (equal (s260-engine-launch path engine pre post)
                    (if (equal req 1) (list engine) nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-live-unit-busy-on-each-side
                 (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx)))
                 (:instance s260-saved-unit-on-source-edge (pins (list 1 rx)))
                 (:instance s260-typed-idle-arithmetic-has-zero-busy (cold (s260-saved-engine engine prior fixed)))
                 (:instance s260-an-idle-engine-saves-the-request-in-busy
                   (cold (s260-saved-engine engine prior fixed))
                   (req (s260-engine-pin engine "request_valid_i"
                          (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (x (s260-unit-x engine (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (d (s260-engine-pin engine "request_denominator_i" (mv-nth 1 (s260-instrumented-rise prior
                       (list 1 rx) fixed))))
                   (consume (s260-engine-pin engine "response_ready_i" (mv-nth 1 (s260-instrumented-rise prior
                       (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-engine-pin s260-engine-launch bitp eql
                                        (:e bitp) (:e eql) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; At each of the first three clocks, the real opcode controls the request
; wires. Neither iterative engine consumes a response during those clocks.

(defthmd s260-the-early-clock-drives-the-iterative-unit-requests
  (b* ((pins (list 1 rx))
       (original (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (age (acl2::tp-get :age s))
       (op (car (acl2::m5d-inflight rom s))))
    (implies (and (bitp rx) (equal (s260-pin "clear" original) 0)
                  (s260-core-matches-running-model prior fixed s rom)
                  (member-eq age '(0 1 2))
                  (member-eq engine '(:root :divider)))
             (and (equal (s260-engine-pin engine "rst_n" pre) 1)
                  (equal (s260-engine-pin engine "cancel_i" pre) 0)
                  (equal (s260-engine-pin engine "response_ready_i" pre) 0)
                  (equal (s260-engine-pin engine "request_valid_i" pre)
                         (if (and (equal age 2) (equal op (s260-engine-operation engine))) 1 0)))))
  :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
           :use (s260-on-each-uncancelled-running-clock-the-iterative-unit-controls-come-from-the-real-instruction
                 s260-aligned-transaction-has-a-four-bit-operation
                 (:instance s260-unit-inherited-reset-and-cancel (pins (list 1 rx)))
                 (:instance s260-request-pair-on-source (pins (list 1 rx)) (rst 1) (cancel 0) (busy 1) (fault 0)
                   (age (acl2::tp-get :age s)) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*)))
                 (:instance s14-slow-engine-issue-and-consume-from-the-core (rst 1) (cancel 0) (busy 1) (fault 0)
                   (age (acl2::tp-get :age s)) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*)))
                 (:instance s260-other-operations-do-not-encode-a-request-for-the-unit
                   (op (car (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories '(s260-slot-contact-values s260-pair-of-request-samples
                         s260-engine-op s260-engine-operation member-equal eq eql
                         (:e equal) (:e s14-op-code) (:e consp) (:e bitp) (:e unsigned-byte-p) (:e car) (:e cdr)
                         cons-equal car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-fetch-clock-retains-an-idle-iterative-unit
  (b* ((pins (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior pins fixed))
       (original (mv-nth 1 (s260-service-rise prior pins fixed)))
       (cold (s260-saved-engine engine prior fixed)))
    (implies (and (bitp rx) (equal (s260-pin "clear" original) 0)
                  (s260-core-matches-running-model prior fixed s rom)
                  (member-eq (acl2::tp-get :age s) '(0 1))
                  (member-eq engine '(:root :divider))
                  (s260-typed-idle-unit engine cold))
             (equal (s260-saved-engine engine next fixed) cold)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-early-clock-drives-the-iterative-unit-requests
                 (:instance s260-saved-unit-on-source-edge (pins (list 1 rx)))
                 (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx)))
                 (:instance s260-typed-idle-unit-retains-its-registers-when-another-opcode-runs
                   (cold (s260-saved-engine engine prior fixed))
                   (x (s260-unit-x engine (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (d (s260-engine-pin engine "request_denominator_i"
                         (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(member-equal endp atom (:e bitp) (:e equal) (:e consp) (:e car)
               (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-encoded-four-bit-operation-decodes-to-itself
  (let ((code (s14-op-code op *s14-operation-order*)))
    (implies (unsigned-byte-p 4 code)
             (and (equal (nth code *s14-operation-order*) op)
                  (member-eq op *s14-operation-order*)
                  (equal (member-equal code '(5 6 7))
                         (case op (:mul '(5 6 7)) (:mac '(6 7)) (:msub '(7)) (otherwise nil))))))
  :hints (("Goal" :in-theory (enable s14-op-code))))

(defthmd s260-the-reached-issue-opcode-and-multiplier-controls
  (b* ((pins (list 1 rx))
       (original (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (tx (acl2::m5d-inflight rom s))
       (op (car tx)))
    (implies (and (bitp rx) (equal (s260-pin "clear" original) 0)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 2))
             (and (equal (s260-core-pin "issue" pre) 1)
                  (natp (s260-core-pin "op" pre))
                  (equal (nth (s260-core-pin "op" pre) *s14-operation-order*) op)
                  (member-eq op *s14-operation-order*)
                  (equal (s260-core-pin "multiply" pre) (if (member-eq op '(:mul :mac :msub)) 1 0))
                  (equal (s260-core-pin "use_w10" pre) (s260-transaction-trained-product tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-on-each-uncancelled-running-clock-the-iterative-unit-controls-come-from-the-real-instruction
                 s260-aligned-transaction-has-a-four-bit-operation
                 s260-the-reached-transaction-identifies-the-source-product-lane
                 (:instance s260-slot-contact-values (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-issue-and-store-are-timed-independently-of-the-unit-responses
                   (pins (list 1 rx)) (age 2) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*)))
                 (:instance s260-measured-multiply-mode-follows-the-instruction (pins (list 1 rx)))
                 (:instance s260-an-encoded-four-bit-operation-decodes-to-itself
                   (op (car (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories '(member-equal unsigned-byte-p integer-range-p natp
                         (:e expt) (:e equal) (:e car) (:e cdr) (:e consp)
                         cons-equal car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defund s260-reference-issue-class (tx)
  (case (car tx)
    (:div :divider)
    (:isqrt :root)
    ((:mul :mac :msub) (if (equal (s260-transaction-trained-product tx) 1) :trained :general))
    (otherwise :fast)))

(defthmd s260-observer-reports-one-compatible-issue-on-the-decoded-unit
  (let* ((op (car tx))
         (class (s260-reference-issue-class tx)))
    (implies (and (member-eq op *s14-operation-order*)
                  (equal (s260-core-pin "issue" pre) 1)
                  (natp (s260-core-pin "op" pre))
                  (equal (nth (s260-core-pin "op" pre) *s14-operation-order*) op)
                  (equal (s260-core-pin "multiply" pre) (if (member-eq op '(:mul :mac :msub)) 1 0))
                  (equal (s260-core-pin "use_w10" pre) (s260-transaction-trained-product tx))
                  (equal (s260-engine-launch '("core" "divider" . "busy_q") :divider pre post)
                         (if (eq op :div) '(:divider) nil))
                  (equal (s260-engine-launch '("core" "root" . "busy_q") :root pre post)
                         (if (eq op :isqrt) '(:root) nil)))
             (and (equal (s260-issued-computation pre post) (list class))
                  (equal (s260-issue-events (list class) owner op args dst)
                         (list (list :issue owner op args dst))))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-reference-issue-class s260-issued-computation
                         s260-issue-events s260-transaction-trained-product s14-b
                         member-equal eq eql binary-append endp atom (:e equal) (:e car) (:e cdr) (:e not) (:e consp)
                         car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(defthmd s260-at-a-matched-issue-with-idle-units-the-observer-reports-the-one-reference-class
  (b* ((pins (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (original (mv-nth 1 (s260-service-rise prior pins fixed)))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (bitp rx) (equal (s260-pin "clear" original) 0)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 2)
                  (s260-idle-arithmetic-units-p prior fixed))
             (and (equal (s260-issued-computation pre post) (list (s260-reference-issue-class tx)))
                  (equal (s260-issue-events (s260-issued-computation pre post) owner (car tx) args dst)
                         (list (list :issue owner (car tx) args dst))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-reached-issue-opcode-and-multiplier-controls
                 (:instance s260-the-early-clock-drives-the-iterative-unit-requests (engine :root))
                 (:instance s260-the-early-clock-drives-the-iterative-unit-requests (engine :divider))
                 (:instance s260-an-idle-physical-unit-launches-precisely-on-its-request (engine :root))
                 (:instance s260-an-idle-physical-unit-launches-precisely-on-its-request (engine :divider))
                 (:instance s260-observer-reports-one-compatible-issue-on-the-decoded-unit
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (tx (acl2::m5d-inflight rom s))))
           :in-theory (union-theories '(s260-idle-arithmetic-units-p s260-engine-operation
                         (:e s260-arithmetic-prefix) (:e binary-append) (:e member-equal)
                         (:e bitp) (:e equal) (:e consp))
                                      (theory 'minimal-theory)))))

; The reached arithmetic units are idle before their issue clock.

(defthmd s260-at-each-cached-instruction-entry-both-units-are-idle
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running)
                  (equal (acl2::tp-get :age ref) 0))
             (s260-idle-arithmetic-units-p after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-needs-only-reference-running-inputs (pins segment))
                 (:instance s260-first-run-empty-prefix-matches
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-cached-continuations-end-with-idle-units-at-age-zero
                   (segment nil) (following segment)))
           :expand ((append nil segment)
                    (:free (launched fixed) (s260-state-after-pins nil launched fixed))
                    (:free (origin rom running) (s260-reference-after-pins nil origin rom running)))
           :in-theory (union-theories '(s260-matching-running-prefix-p
                                        (:e true-listp) (:e endp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-running-clock-has-clear-low
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (prior (s260-state-after-pins segment launched fixed))
       (pins (list 1 finish-rx))
       (original (mv-nth 1 (s260-service-rise prior pins fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list pins)) origin rom running))
             (equal (s260-pin "clear" original) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-permitted-released-clock-has-a-low-clear-contact
                   (p (list 1 finish-rx))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-each-cached-fetch-preserves-the-idle-units
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-eq (acl2::tp-get :age s) '(0 1))
                  (s260-idle-arithmetic-units-p prior fixed))
             (s260-idle-arithmetic-units-p
               (s260-state-after-pins (append segment (list p)) launched fixed) fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-a-cached-running-clock-has-clear-low
                 (:instance s260-exp-state-after-the-appended-pin (prefix segment) (prior launched)
                   (fixed (s260-source-configuration)) (p (list 1 finish-rx)))
                 (:instance s260-a-fetch-clock-retains-an-idle-iterative-unit
                   (engine :root) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (rom (s260-trained-tensors)) (rx finish-rx))
                 (:instance s260-a-fetch-clock-retains-an-idle-iterative-unit
                   (engine :divider) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (rom (s260-trained-tensors)) (rx finish-rx)))
           :in-theory (union-theories '(s260-idle-arithmetic-units-p (:e member-equal) (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-both-units-are-idle-before-any-cached-issue-clock
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (s260-idle-arithmetic-units-p before fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-a-cached-age-two-clock-has-the-same-transaction-as-its-wait-clock
                 s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                 (:instance s260-cached-positive-age-context-includes-its-previous-pin
                   (segment (s260-exp-prefix-before-final-pin segment))
                   (finish-rx (cadr (car (last segment)))))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (a (s260-exp-prefix-before-final-pin segment))
                   (b (list (list 1 (cadr (car (last segment))))))
                   (rom (s260-trained-tensors)))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (a (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (b (list (list 1 (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))))
                   (rom (s260-trained-tensors)))
                 (:instance s260-at-each-cached-instruction-entry-both-units-are-idle
                   (segment (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment))))
                 (:instance s260-each-cached-fetch-preserves-the-idle-units
                   (segment (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (finish-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment))))))
                 (:instance s260-each-cached-fetch-preserves-the-idle-units
                   (segment (s260-exp-prefix-before-final-pin segment))
                   (finish-rx (cadr (car (last segment))))))
           :in-theory (union-theories '((:e member-equal) (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

; Join the physical controls, argument addresses and reference effects.

; Report the actual arithmetic sample and no other program effects on issue.

(defthmd s260-the-issue-edge-reports-just-the-observed-operation
  (b* ((roles (cadr (nth pc *s260-mux-roles*)))
       (words (take (s260-operation-arity (car tx))
                    (s260-port-values (s260-operand-outputs) pre)))
       (args (s260-observed-args roles (cadr ghost) words (car tx) pre))
       (class (s260-reference-issue-class tx)))
    (implies (and (natp pc) (equal (s260-core-pin "pc" pre) pc)
                  (natp (s260-core-pin "op" pre))
                  (equal (nth (s260-core-pin "op" pre) *s14-operation-order*) (car tx))
                  (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (equal (s260-source-issue-target pc pre) (nth 2 tx))
                  (not (s260-source-access-rows nil pre post))
                  (not (s260-source-access-rows t pre post))
                  (not (s260-tape-row t pre post))
                  (equal (s260-issued-computation pre post) (list class))
                  (equal (s260-issue-events (list class) (car ghost) (car tx) args (nth 2 tx))
                         (list (list :issue (car ghost) (car tx) args (nth 2 tx)))))
             (equal (mv-nth 0 (s260-observe-source-edge pre post edge ghost))
                    (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil)))
                          (list (list :issue (car ghost) (car tx) args (nth 2 tx)))))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-observe-source-edge s260-reorder-empty
                         s260-effect-rows (:e s260-effect-rows) binary-append
                         (:e take) (:e len) (:e zp) (:e consp) (:e equal)
                         (:e eql) (:e binary-+) (:e unary--) mv-nth car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-matched-issue-clock-has-no-other-reference-effects
  (b* (((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       ((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (original (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p original)
                  (s260-busy-age-state-is-cropped prior)
                  (not (s260-reference-cancel-p s))
                  (equal (acl2::tp-get :age s) 2))
             (and (not commit) (not (acl2::tp-get :tx next))
                  (equal effects (list (list :issue (acl2::tp-get :owner s) (car tx) (cadr tx) (nth 2 tx))))
                  (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (s260-zero-pins-p *s260-issue-inactive-write-paths* pre))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-middle-clock-samples-the-live-reference-age
                 s260-a-released-issue-clock-samples-no-write-enables
                 (:instance s260-inactive-issue-write-pin-is-zero
                   (path "done") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
                 s260-reference-enqueues-no-bytes-before-commit
                 s260-running-reference-effects-and-storage
                 (:instance s260-permitted-released-clock-has-a-low-clear-contact (p (list 1 rx)))
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "done") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "rst_n") (pins (list 1 rx)))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model
                         s260-transaction-effects (:e s260-issue-inactive-write-path-p)
                         (:e s260-original-name-p) (:e equal) (:e zp) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-sampled-issue-args (pc op pre ghost)
  (s260-observed-args (cadr (nth pc *s260-mux-roles*)) (cadr ghost)
    (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) pre)) op pre))

(defthm stories260k-rtl-every-cached-issue-clock-has-one-matched-operation-with-the-exact-addresses
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (q (s260-saved-cursor before fixed))
       (tx (acl2::m5d-inflight rom s))
       (args (s260-sampled-issue-args (nth 2 q) (car tx) pre ghost))
       (edge (+ origin (len segment)))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (and (equal (s260-issued-computation pre post) (list (s260-reference-issue-class tx)))
                  (equal (strip-cars args) (strip-cars (cadr tx)))
                  (equal record (list '((:uart-tx . 1))
                                      (list (list :issue (car ghost) (car tx) args (nth 2 tx)))))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom s)))
                  (not (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle p edge rom s))))
                  (equal (mv-nth 1 (acl2::tp-cycle p edge rom s))
                         (list (list :issue (acl2::tp-get :owner s) (car tx) (cadr tx) (nth 2 tx)))))))
  :hints (("Goal"
           :do-not '(preprocess)
           :use (s260-the-observer-control-fields-stay-cropped-after-any-launch
                 s260-cached-age-two-observer-history-keeps-the-two-actual-fetches
                 (:instance s260-reference-read-ports-inactive-at-issue
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (s260-source-configuration)))) (tx (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-running-clock-has-clear-low (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-both-units-are-idle-before-any-cached-issue-clock (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-clock-with-idle-reference-has-idle-tx (launched (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-progress-domain-at-an-aligned-source-clock (prior (s260-state-after-pins segment (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration)))
                     (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment origin
                     (s260-trained-tensors) running)) (rom (s260-trained-tensors)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor
                     (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                     (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                 (:instance s260-the-instrumented-program-counter-is-the-saved-cursor
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration))
                       (rx finish-rx))
                 (:instance s260-the-reached-issue-opcode-and-multiplier-controls
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)) (rx finish-rx))
                 (:instance s260-at-a-matched-issue-with-idle-units-the-observer-reports-the-one-reference-class
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)) (rx finish-rx)
                   (owner (car (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration) origin launch-ghost))) (dst (nth 2
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running)))) (args (s260-sampled-issue-args (nth 2 (s260-saved-cursor
                       (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (car
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running))) (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment
                       (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration)) (list 1 finish-rx) (s260-source-configuration)))
                       (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration) origin launch-ghost))))
                 (:instance s260-a-matched-issue-clock-has-no-other-reference-effects
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)) (rx finish-rx) (edge (+ origin (len segment))))
                 (:instance s260-the-observer-reports-no-write-with-inactive-issue-write-ports (pre (mv-nth 1
                     (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                     (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                     (list 1 finish-rx) (s260-source-configuration)))) (post (mv-nth 2 (s260-instrumented-rise
                     (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                     (s260-source-configuration))) (s260-source-configuration)) (list 1 finish-rx)
                     (s260-source-configuration)))))
                 (:instance s260-the-aligned-issue-target-is-the-reference-destination
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)) (rx finish-rx))
                 (:instance s260-an-aligned-issue-uses-the-reference-operand-addresses-from-saved-reads
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom
                       (s260-trained-tensors)) (pre (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment
                       (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration)) (list 1 finish-rx) (s260-source-configuration))))
                   (words (take (s260-operation-arity (car (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins segment origin (s260-trained-tensors) running)))) (s260-port-values
                       (s260-operand-outputs) (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration)))))))
                 (:instance s260-the-issue-edge-reports-just-the-observed-operation
                   (pre (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0
                       (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))
                       (list 1 finish-rx) (s260-source-configuration)))) (post (mv-nth 2 (s260-instrumented-rise
                       (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration)) (list 1 finish-rx)
                       (s260-source-configuration)))) (edge (+ origin (len segment))) (ghost
                       (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin
                       (s260-source-configuration))) (s260-source-configuration) origin launch-ghost)) (tx
                       (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running))) (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment
                       (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration)) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-sampled-issue-args
                                        (:e s260-pin-word) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
