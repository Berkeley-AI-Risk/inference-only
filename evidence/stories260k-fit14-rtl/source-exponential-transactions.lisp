(in-package "SV")

(include-book "source-reached-exponential-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-rom-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; The compiled clock-two request reaches the trained ROM. Its registered
; response is available on the next released clock, at the issue sample.

(defconst *s260-exp-request-core-signals* '("live" "age" "op" "rst_n" "cancel"))
(defconst *s260-exp-request-port-signals* '("request_valid_i" "rst_n" "clear_i"))
(defconst *s260-exp-request-equations*
  '((bitand (bitand (concat 1 "live" 0) (== (concat 7 "age" 0) 1))
            (== (concat 4 "op" 0) 2))
    (concat 1 "rst_n" 0) (concat 1 "cancel" 0)))

(defthmd s260-exp-request-ports-follow-the-extracted-control
  (s260-projected-circuit-okp (s260-exp-paths *s260-exp-request-port-signals*)
                             (s260-child-paths '("core") *s260-exp-request-core-signals*)
                             *s260-exp-request-core-signals* *s260-exp-request-equations*
                             (s260-instrumented-ports) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-exp-paths)
                                               (:e s260-child-paths) (:e s260-instrumented-ports))
                                             (theory 'minimal-theory)))))

(defthmd s260-exp-request-sample-is-the-released-age-one-lookup
  (implies (and (bitp live) (unsigned-byte-p 7 age) (unsigned-byte-p 4 op) (bitp rst) (bitp cancel))
           (equal (svexlist-eval *s260-exp-request-equations*
                   (pairlis$ *s260-exp-request-core-signals* (list live age op rst cancel)))
                  (list (if (and (equal live 1) (equal age 1) (equal op 2)) 1 0) rst cancel)))
  :hints (("Goal" :cases ((equal live 1) (equal age 1) (equal op 2))
           :in-theory (enable svexlist-eval svex-eval svex-apply svex-env-lookup svex-kind svex-var->name
                              4vec-bitand 4vec-concat 4vec-== 3vec-bitand 3vec-== 3vec-fix 3vec-reduction-and 3vec-bitnot 3vec-bitxor 4vec 4vec->upper 4vec->lower
                              4vec-fix 2vec-p 2vec->val 2vec pairlis$))))


(defthmd s260-the-exponential-request-inputs-are-its-core-control-pins
  (equal (s260-port-values (s260-child-paths '("core") *s260-exp-request-core-signals*) pre)
         (list (s260-core-pin "live" pre) (s260-core-pin "age" pre) (s260-core-pin "op" pre)
               (s260-core-pin "rst_n" pre) (s260-core-pin "cancel" pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))

(defthmd s260-exponential-lookup-requests-fire-only-at-age-one
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (live (s260-core-pin "live" pre))
       (age (s260-core-pin "age" pre))
       (op (s260-core-pin "op" pre))
       (rst (s260-core-pin "rst_n" pre))
       (cancel (s260-core-pin "cancel" pre)))
    (implies (and (bitp live) (unsigned-byte-p 7 age) (unsigned-byte-p 4 op) (bitp rst) (bitp cancel))
             (equal (s260-port-values (s260-exp-paths *s260-exp-request-port-signals*) pre)
                    (list (if (and (equal live 1) (equal age 1) (equal op 2)) 1 0) rst cancel))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exp-request-ports-follow-the-extracted-control
             (:instance s260-instrumented-combinational-ports
               (outputs (s260-exp-paths *s260-exp-request-port-signals*))
               (inputs (s260-child-paths '("core") *s260-exp-request-core-signals*))
               (locals *s260-exp-request-core-signals*) (exprs *s260-exp-request-equations*))
             (:instance s260-exp-request-sample-is-the-released-age-one-lookup
               (live (s260-core-pin "live" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
               (age (s260-core-pin "age" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
               (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
               (rst (s260-core-pin "rst_n" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
               (cancel (s260-core-pin "cancel" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
           :in-theory (union-theories '(s260-the-exponential-request-inputs-are-its-core-control-pins (:e equal))
                                     (theory 'minimal-theory)))))

(defund s260-exponential-response-carry-paths ()
  (s260-exp-paths '("response_valid_o" "value_o" "response_fault_o" "range_fault_o"
                    "response_valid_q" "response_index_fault_q" "endpoint_select_q" "low_data_q")))

(defthmd s260-exponential-response-and-state-carry-checked
  (let ((paths (s260-exponential-response-carry-paths)) (table (s260-instrumented-ports)))
    (and (s260-high-regs-preserved-p paths table (car (s260-machine)))
         (s260-low-regs-ignore-rx-p paths table)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine) (:e car)
    (:e s260-exponential-response-carry-paths) (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p))
    (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample
  (b* (((mv next & post) (s260-instrumented-rise prior pins fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed))))
    (equal (s260-port-values (s260-exponential-response-carry-paths) after)
           (s260-port-values (s260-exponential-response-carry-paths) post)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exponential-response-and-state-carry-checked
                 (:instance s260-register-carry-denotes
                    (paths (s260-exponential-response-carry-paths))
                    (table (s260-instrumented-ports)) (next (car (s260-machine)))
                    (rx (cadr pins)) (rst (car pins))
                    (before (svex-alist-eval (car (s260-machine))
                               (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
                 (:instance s260-registers-ignore-serial-denotes
                    (paths (s260-exponential-response-carry-paths)) (table (s260-instrumented-ports))
                    (before (mv-nth 0 (s260-instrumented-rise prior pins fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-the-trained-exponential-entry-is-the-reference-value
  (implies (and (natp idx) (<= idx 4096))
           (and (equal (nth idx (s260-trained-rom-words :exp))
                       (acl2::tp-read (list :rom :exp 0 0 idx) ram (s260-trained-tensors) tape))
                (unsigned-byte-p 31 (nth idx (s260-trained-rom-words :exp)))))
  :hints (("Goal" :use ((:instance s260-all-rom-observer-addresses-select-the-model (bank :exp) (i idx))
                        (:instance s260-exp-selected-trained-word))
           :in-theory (e/d (s260-model-at-bus-address s260-address-from-pins s260-exp-encoded-word-p
                            acl2::tp-read) (s260-trained-rom-words s260-trained-tensors))
           :do-not-induct t)))

(defthm stories260k-rtl-a-released-exponential-request-delivers-the-reference-value-to-the-core-next-clock
  (b* ((fixed (s260-source-configuration))
       (request (list 1 request-rx))
       ((mv next pre &) (s260-instrumented-rise prior request fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 response-rx) fixed)))
       (idx (s260-pin '("core" "exponential" . "index_i") pre)))
    (implies (and (bitp request-rx) (bitp response-rx)
                  (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (natp idx) (<= idx 4096))
             (and (equal (s260-core-pin "exp_valid" after) 1)
                  (equal (s260-core-pin "exp_fault" after) 0)
                  (unsigned-byte-p 31 (s260-core-pin "exp_value" after))
                  (equal (s260-core-pin "exp_value" after)
                         (acl2::tp-read (list :rom :exp 0 0 idx) ram (s260-trained-tensors) tape)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-exponential-port-returns-the-trained-entry-at-every-legal-index
                   (pins (list 1 request-rx)))
                 (:instance stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample
                   (pins (list 1 request-rx)) (rx response-rx) (fixed (s260-source-configuration)))
                 (:instance s260-the-low-exponential-contacts-match-the-core-pins
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 request-rx) (s260-source-configuration))))
                   (pins (list 1 response-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-the-trained-exponential-entry-is-the-reference-value
                   (idx (s260-pin '("core" "exponential" . "index_i")
                          (mv-nth 1 (s260-instrumented-rise prior (list 1 request-rx) (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-port-values s260-pin s260-core-pin
                                       (:e s260-exp-paths) (:e s260-child-paths)
                                       (:e s260-exponential-response-carry-paths) s260-bit-pins-are-four-state
                                       (:e consp) (:e car) (:e cdr) (:e 4vec-p) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-the-lookup-opcode-is-two
  (equal (s14-op-code :lut *s14-operation-order*) 2))

(defthmd s260-exponential-control-is-observed-in-both-low-samples
  (let ((paths (s260-child-paths '("core") *s260-exp-request-core-signals*)))
    (equal (s260-port-values paths (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
           (s260-port-values paths (mv-nth 1 (s260-service-rise prior pins fixed)))))
  :hints (("Goal" :use
           ((:instance s260-original-groups-on-both-edges
             (paths (s260-child-paths '("core") *s260-exp-request-core-signals*))))
           :in-theory (union-theories '((:e s260-projected-paths-known-p) (:e s260-child-paths)
                                       (:e s260-machine) (:e car) (:e cdr))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-matched-age-one-lookup-asserts-the-released-exponential-request
  (b* ((pins (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (pc (nth 2 (s260-saved-cursor prior fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 1) (s260-compute-edge-permitted-p service)
                  (or (equal pc 48) (equal pc 76)))
             (equal (s260-port-values (s260-exp-paths *s260-exp-request-port-signals*) pre) '(1 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                 s260-aligned-transaction-has-the-current-source-operation
                 s260-running-pre-pins-identify-their-program-point
                 s260-current-source-strobes-from-original-instruction
                 s260-the-lookup-opcode-is-two
                 (:instance s260-exponential-sites-take-their-first-argument-from-a
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-exponential-control-is-observed-in-both-low-samples (pins (list 1 rx)))
                 (:instance s260-the-exponential-request-inputs-are-its-core-control-pins
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-the-exponential-request-inputs-are-its-core-control-pins
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-exponential-lookup-requests-fire-only-at-age-one (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-compute-edge-permitted-p
                                       (:e equal) (:e bitp) (:e unsigned-byte-p) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))
