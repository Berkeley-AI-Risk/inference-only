(in-package "SV")

(include-book "source-retired-slow-requests" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fast-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s260-issue-store-contacts* '(("core" . "issue") ("core" . "store")))
(defconst *s260-issue-store-logic*
  (let ((low (s14-settle '(("live" 1) ("slow" 1) ("final_age" 1)) (s14-symbolic-wires *s14-slow-inputs*))))
    (list (s14-node "issue" 1 low) (s14-node "store" 1 low))))
(defthmd s260-issue-store-strobes-use-only-the-running-controls
 (s260-projected-circuit-okp *s260-issue-store-contacts* (s260-slot-contacts) *s14-slow-inputs*
                             *s260-issue-store-logic* (s260-instrumented-ports) '(("clk" . 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-slot-contacts)
                                              (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defun s260-slot-strobe-values (age op)
  (svexlist-eval *s260-issue-store-logic* (pairlis$ *s14-slow-inputs* (list 1 0 1 0 age op))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-running-strobe-times-precede-any-arithmetic-fault-decision
 (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
    (equal (s260-slot-strobe-values age op)
           (list (if (equal age 2) 1 0) (if (equal age (s260-encoded-store-age op)) 1 0))))
 :rule-classes nil)
(defthmd s260-sampled-issue-store-contact-names
  (equal (s260-port-values *s260-issue-store-contacts* pre) (list (s260-core-pin "issue" pre) (s260-core-pin "store" pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthm s260-issue-and-store-are-timed-independently-of-the-unit-responses
 (b* ((sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (and (equal (s260-port-values (s260-slot-contacts) sample) (list 1 0 1 0 age op))
                (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
    (and (equal (s260-core-pin "issue" sample) (if (equal age 2) 1 0))
         (equal (s260-core-pin "store" sample) (if (equal age (s260-encoded-store-age op)) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-issue-store-strobes-use-only-the-running-controls
   s260-running-strobe-times-precede-any-arithmetic-fault-decision
   (:instance s260-instrumented-combinational-ports (outputs *s260-issue-store-contacts*) (inputs (s260-slot-contacts))
                  (locals *s14-slow-inputs*) (exprs *s260-issue-store-logic*)))
   :in-theory (union-theories '(s260-sampled-issue-store-contact-names s260-slot-strobe-values cons-equal car-cons cdr-cons)
                              (theory 'minimal-theory)))) :rule-classes nil)

;; Both paths in each pair name the same elaborated source signal.
(defthmd s260-controller-and-unit-observe-the-same-response-wires
 (b* ((snap (svex-alist-eval (s260-instrumented-ports) env)))
  (and
   (equal (s260-core-pin "root_ready" snap) (s260-engine-pin :root "request_ready_o" snap))
   (equal (s260-core-pin "root_valid" snap) (s260-engine-pin :root "response_valid_o" snap))
   (equal (s260-core-pin "root_fault" snap) (s260-engine-pin :root "response_fault_o" snap))
   (equal (s260-core-pin "root_value" snap) (s260-engine-pin :root "response_result_o" snap))
   (equal (s260-core-pin "div_ready" snap) (s260-engine-pin :divider "request_ready_o" snap))
   (equal (s260-core-pin "div_valid" snap) (s260-engine-pin :divider "response_valid_o" snap))
   (equal (s260-core-pin "div_fault" snap) (s260-engine-pin :divider "response_fault_o" snap))
   (equal (s260-core-pin "quotient" snap) (s260-engine-pin :divider "response_result_o" snap))))
 :hints (("Goal" :in-theory (union-theories '(s260-core-pin s260-engine-pin (:e s260-arithmetic-prefix) s260-pin
    (:e binary-append) (:e svar) (:e svex-lookup) (:e s260-instrumented-ports) svex-env-lookup-of-svex-alist-eval) (theory 'minimal-theory)))))
(defthmd s260-source-unit-status-wires-on-the-low-phase
 (b* ((snap (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
 (and
   (equal (s260-core-pin "root_ready" snap) (s260-engine-pin :root "request_ready_o" snap))
   (equal (s260-core-pin "root_valid" snap) (s260-engine-pin :root "response_valid_o" snap))
   (equal (s260-core-pin "root_fault" snap) (s260-engine-pin :root "response_fault_o" snap))
   (equal (s260-core-pin "root_value" snap) (s260-engine-pin :root "response_result_o" snap))
   (equal (s260-core-pin "div_ready" snap) (s260-engine-pin :divider "request_ready_o" snap))
   (equal (s260-core-pin "div_valid" snap) (s260-engine-pin :divider "response_valid_o" snap))
   (equal (s260-core-pin "div_fault" snap) (s260-engine-pin :divider "response_fault_o" snap))
   (equal (s260-core-pin "quotient" snap) (s260-engine-pin :divider "response_result_o" snap))))
 :hints (("Goal" :use ((:instance s260-controller-and-unit-observe-the-same-response-wires (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
    :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-handshake-and-result-are-original-observations
  (b* ((orig (mv-nth 1 (s260-service-rise prior pins fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (and
     (equal (s260-core-pin "op" orig) (s260-core-pin "op" snap))
     (equal (s260-core-pin "issue" orig) (s260-core-pin "issue" snap))
     (equal (s260-core-pin "store" orig) (s260-core-pin "store" snap))
     (equal (s260-core-pin "result" orig) (s260-core-pin "result" snap))
     (equal (s260-core-pin "root_ready" orig) (s260-core-pin "root_ready" snap))
     (equal (s260-core-pin "root_valid" orig) (s260-core-pin "root_valid" snap))
     (equal (s260-core-pin "root_fault" orig) (s260-core-pin "root_fault" snap))
     (equal (s260-core-pin "div_ready" orig) (s260-core-pin "div_ready" snap))
     (equal (s260-core-pin "div_valid" orig) (s260-core-pin "div_valid" snap))
     (equal (s260-core-pin "div_fault" orig) (s260-core-pin "div_fault" snap))))
 :hints (("Goal" :use (
    (:instance s260-pin-in-both-machine-samples (path '("core" . "op")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "issue")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "store")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "result")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "root_ready")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "root_valid")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "root_fault")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "div_ready")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "div_valid")))
    (:instance s260-pin-in-both-machine-samples (path '("core" . "div_fault"))))
   :in-theory (union-theories '(s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))

(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defthm s260-iterative-response-lanes-fit-the-result-mux
 (and (implies (unsigned-byte-p 23 root) (equal (4vec-sign-ext 24 (4vec-concat 23 root 0)) root))
      (implies (unsigned-byte-p 64 quotient) (equal (4vec-concat 64 quotient 0) quotient)))
 :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 2vec-p signed-byte-p) (logext))))
 :rule-classes nil)
(defthmd s260-result-terms-with-opcode-9
 (equal (s260-specialize-expressions (s260-pipeline-eqs :result) '(("op" . 9)))
        '((concat 64 "quotient" 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory)))))
(defthmd s260-result-terms-with-opcode-11
 (equal (s260-specialize-expressions (s260-pipeline-eqs :result) '(("op" . 11)))
        '((signx 24 (concat 23 "root_value" 0))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory)))))
(defthmd s260-specialized-result-on-op-9
 (implies (equal (svex-env-lookup "op" env) 9)
          (equal (svexlist-eval (s260-pipeline-eqs :result) env)
                 (list (4vec-concat 64 (svex-env-lookup "quotient" env) 0))))
 :hints (("Goal" :use ((:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :result)) (bindings '(("op" . 9)))))
  :in-theory (e/d (s260-result-terms-with-opcode-9 s260-result-terms-with-opcode-11 s260-binding-agrees-p svexlist-eval svex-eval svex-apply s260-literal-word-evaluates)
                  (svex-env-lookup 4vec-concat 4vec-sign-ext s260-pipeline-eqs s260-specialize-expressions))
  )))
(defthmd s260-specialized-result-on-op-11
 (implies (equal (svex-env-lookup "op" env) 11)
          (equal (svexlist-eval (s260-pipeline-eqs :result) env)
                 (list (4vec-sign-ext 24 (4vec-concat 23 (svex-env-lookup "root_value" env) 0)))))
 :hints (("Goal" :use ((:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :result)) (bindings '(("op" . 11)))))
  :in-theory (e/d (s260-result-terms-with-opcode-9 s260-result-terms-with-opcode-11 s260-binding-agrees-p svexlist-eval svex-eval svex-apply s260-literal-word-evaluates)
                  (svex-env-lookup 4vec-concat 4vec-sign-ext s260-pipeline-eqs s260-specialize-expressions))
  )))
(defthm s260-only-the-selected-iterative-response-needs-a-numeric-value
 (and (implies (unsigned-byte-p 23 root)
        (equal (s260-pipeline-values :result (list 11 mac quotient root simple)) (list root)))
      (implies (unsigned-byte-p 64 quotient)
        (equal (s260-pipeline-values :result (list 9 mac quotient root simple)) (list quotient))))
 :hints (("Goal" :use (s260-iterative-response-lanes-fit-the-result-mux
 (:instance s260-specialized-result-on-op-9 (env (pairlis$ (s260-pipeline-input-fields :result) (list 9 mac quotient root simple))))
(:instance s260-specialized-result-on-op-11 (env (pairlis$ (s260-pipeline-input-fields :result) (list 11 mac quotient root simple)))))
 :in-theory (e/d (s260-pipeline-values s260-pipeline-input-fields svex-env-lookup pairlis$) (s260-pipeline-eqs 4vec-concat 4vec-sign-ext))))
 :rule-classes nil)
(defthmd s260-result-mux-contact-names
 (and (equal (s260-port-values (s260-pipeline-inputs :result) snap)
       (list (s260-core-pin "op" snap) (s260-core-pin "mac_value" snap) (s260-core-pin "quotient" snap)
             (s260-core-pin "root_value" snap) (s260-core-pin "simple_value" snap)))
      (equal (s260-port-values (s260-pipeline-outputs :result) snap) (list (s260-core-pin "result" snap))))
 :hints (("Goal" :in-theory (enable s260-pipeline-inputs s260-pipeline-outputs s260-pipeline-input-fields s260-pipeline-output-fields
                                    s260-core-pin s260-port-values s260-pin s260-child-paths))))
(defthm stories260k-rtl-a-selected-divider-or-root-response-drives-the-writeback-bus-even-with-unknowns-on-the-other-inputs
 (b* ((p (list 1 rx)) (snap (mv-nth 1 (s260-instrumented-rise prior p fixed))) (orig (mv-nth 1 (s260-service-rise prior p fixed)))
      (op (s260-core-pin "op" orig)) (result (s260-core-pin "result" orig)))
    (implies (bitp rx)
     (and (implies (and (equal op 9) (unsigned-byte-p 64 (s260-engine-pin :divider "response_result_o" snap)))
                   (equal result (s260-engine-pin :divider "response_result_o" snap)))
          (implies (and (equal op 11) (unsigned-byte-p 23 (s260-engine-pin :root "response_result_o" snap)))
                   (equal result (s260-engine-pin :root "response_result_o" snap))))))
 :hints (("Goal" :do-not '(preprocess) :use
  ((:instance s260-source-unit-status-wires-on-the-low-phase (pins (list 1 rx)))
   (:instance s260-handshake-and-result-are-original-observations (pins (list 1 rx)))
   (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (g :result) (pins (list 1 rx)))
   (:instance s260-only-the-selected-iterative-response-needs-a-numeric-value
     (mac (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (quotient (s260-core-pin "quotient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (root (s260-core-pin "root_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (simple (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-result-mux-contact-names s260-bit-pins-are-four-state (:e member-equal) (:e equal) (:e 4vec-p) car-cons cdr-cons cons-equal)
                             (theory 'minimal-theory)))) :rule-classes nil)
