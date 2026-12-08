(in-package "SV")

(include-book "source-iterative-response-wires" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-copy-slot" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s260-multiply-mode-equation* (list (s14-node "multiply" 1 (s14-symbolic-wires '("op")))))
(defthmd s260-multiply-mode-decodes-only-the-opcode
 (s260-projected-circuit-okp '(("core" . "multiply")) '(("core" . "op")) '("op")
    *s260-multiply-mode-equation* (s260-instrumented-ports) '(("clk" . 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defun s260-multiply-mode-value (op)
 (svexlist-eval *s260-multiply-mode-equation* (pairlis$ '("op") (list op))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-numeric-multiply-mode
 (implies (unsigned-byte-p 4 op) (equal (s260-multiply-mode-value op) (list (if (member-equal op '(5 6 7)) 1 0))))
 :rule-classes nil)
(defthmd s260-measured-multiply-mode-follows-the-instruction
 (b* ((sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (op (s260-core-pin "op" sample)))
  (implies (unsigned-byte-p 4 op) (equal (s260-core-pin "multiply" sample) (if (member-equal op '(5 6 7)) 1 0))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-multiply-mode-decodes-only-the-opcode
   (:instance s260-instrumented-combinational-ports (outputs '(("core" . "multiply"))) (inputs '(("core" . "op"))) (locals '("op"))
              (exprs *s260-multiply-mode-equation*))
   (:instance s260-numeric-multiply-mode (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))))
  :in-theory (union-theories '(s260-port-values s260-core-pin s260-pin s260-multiply-mode-value (:e endp) endp atom (:e consp) (:e car) (:e cdr)
         car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))

(defthmd s260-fast-mux-ignores-other-results
 (implies (member-equal op '(0 1 2 3 4 8 10 12 13 14))
  (equal (s260-specialize-expressions (s260-pipeline-eqs :result) (list (cons "op" op))) '((concat 64 "simple_value" 0))))
 :hints (("Goal" :cases ((equal op 0) (equal op 1) (equal op 2) (equal op 3) (equal op 4) (equal op 8) (equal op 10) (equal op 12) (equal op 13) (equal op 14))
  :in-theory (union-theories '(member-equal (:e car) (:e cdr) (:e consp) (:e s260-specialize-expressions) (:e s260-pipeline-eqs) (:e cons)) (theory 'minimal-theory)))))
(defthmd s260-unissued-simple-register-uses-its-old-word
 (equal (s260-specialize-expressions (s260-pipeline-eqs :simple) '(("issue" . 0))) '((concat 64 "simple_value" 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory)))))
(defthmd s260-single-opcode-binding-agrees
 (implies (and (integerp op) (equal (svex-env-lookup "op" env) op)) (s260-binding-agrees-p (list (cons "op" op)) env))
 :hints (("Goal" :in-theory (enable s260-binding-agrees-p))))
(defthmd s260-fast-mux-uses-only-its-own-register
 (implies (and (member-equal op '(0 1 2 3 4 8 10 12 13 14)) (equal (svex-env-lookup "op" env) op))
   (equal (svexlist-eval (s260-pipeline-eqs :result) env) (list (4vec-concat 64 (svex-env-lookup "simple_value" env) 0))))
 :hints (("Goal" :use ((:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :result)) (bindings (list (cons "op" op))))
    s260-single-opcode-binding-agrees s260-fast-mux-ignores-other-results)
    :in-theory (e/d (member-equal svexlist-eval svex-eval svex-apply s260-literal-word-evaluates)
             (s260-binding-agrees-p svex-env-lookup 4vec-concat s260-pipeline-eqs s260-specialize-expressions)))))
(defthmd s260-unissued-simple-register-denotes-the-old-word
 (implies (equal (svex-env-lookup "issue" env) 0)
   (equal (svexlist-eval (s260-pipeline-eqs :simple) env) (list (4vec-concat 64 (svex-env-lookup "simple_value" env) 0))))
 :hints (("Goal" :use ((:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :simple)) (bindings '(("issue" . 0)))))
    :in-theory (e/d (s260-unissued-simple-register-uses-its-old-word s260-binding-agrees-p svexlist-eval svex-eval svex-apply s260-literal-word-evaluates)
             (svex-env-lookup 4vec-concat s260-pipeline-eqs s260-specialize-expressions)))))
(defthmd s260-selected-fast-result-and-unissued-register
 (implies (unsigned-byte-p 64 simple)
   (and (equal (s260-pipeline-values :simple (list 0 mul op a b c d weight exp simple)) (list simple))
        (implies (member-equal op '(0 1 2 3 4 8 10 12 13 14)) (equal (s260-pipeline-values :result (list op mac quotient root simple)) (list simple)))))
 :hints (("Goal" :use ((:instance s260-iterative-response-lanes-fit-the-result-mux (quotient simple))
    (:instance s260-fast-mux-uses-only-its-own-register (env (pairlis$ (s260-pipeline-input-fields :result) (list op mac quotient root simple))))
    (:instance s260-unissued-simple-register-denotes-the-old-word (env (pairlis$ (s260-pipeline-input-fields :simple) (list 0 mul op a b c d weight exp simple)))))
  :in-theory (e/d (s260-pipeline-values s260-pipeline-input-fields svex-env-lookup pairlis$) (s260-pipeline-eqs 4vec-concat)))))

(defthmd s260-fast-code-selects-the-simple-result-register
 (implies (s260-fast-op-p op)
   (b* ((code (s14-op-code op *s14-operation-order*)))
    (and (unsigned-byte-p 4 code) (member-equal code '(0 1 2 3 4 8 10 12 13 14))
         (not (member-equal code '(5 6 7))) (equal (nth code *s14-operation-order*) op) (equal (s260-encoded-store-age code) 7)
         (equal (acl2::tp-slot op) 8))))
 :hints (("Goal" :in-theory (enable s260-fast-op-p member-equal))))
(defthmd s260-fast-pipeline-contact-names
 (and (equal (s260-port-values (s260-pipeline-inputs :simple) sample) (list (s260-core-pin "issue" sample) (s260-core-pin "multiply" sample) (s260-core-pin "op" sample) (s260-core-pin "arg0" sample) (s260-core-pin "arg1" sample) (s260-core-pin "arg2" sample) (s260-core-pin "arg3" sample) (s260-core-pin "weight_q" sample) (s260-core-pin "exp_value" sample) (s260-core-pin "simple_value" sample)))
      (equal (s260-port-values (s260-pipeline-outputs :simple) sample) (list (s260-core-pin "simple_value" sample))))
 :hints (("Goal" :in-theory (enable s260-pipeline-inputs s260-pipeline-outputs s260-pipeline-input-fields s260-pipeline-output-fields
               s260-core-pin s260-port-values s260-pin s260-child-paths))))
(defund s260-saved-simple-result (prior fixed) (cadr (s260-copy-registers prior fixed)))
(defthmd s260-real-fast-issue-installs-the-selected-operands-result
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior p fixed))
      (code (s260-core-pin "op" pre)))
  (implies (and (bitp rx) (s260-fast-op-p operation) (equal code (s14-op-code operation *s14-operation-order*))
        (equal (s260-core-pin "issue" pre) 1) (s260-fast-needed-p operation (s260-core-pin "arg0" pre) (s260-core-pin "arg1" pre) (s260-core-pin "arg2" pre) (s260-core-pin "arg3" pre) (s260-core-pin "weight_q" pre) (s260-core-pin "exp_value" pre)))
      (equal (s260-saved-simple-result next fixed) (loghead 64 (s260-fast-reference operation (s260-core-pin "arg0" pre) (s260-core-pin "arg1" pre) (s260-core-pin "arg2" pre) (s260-core-pin "arg3" pre) (s260-core-pin "weight_q" pre) (s260-core-pin "exp_value" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-register-components
    (:instance s260-fast-code-selects-the-simple-result-register (op operation))
    (:instance s260-measured-multiply-mode-follows-the-instruction (pins (list 1 rx)))
    (:instance stories260k-rtl-active-fast-operation-needs-only-its-own-initialized-operands (pins (list 1 rx)) (code (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (d (s260-core-pin "arg3" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (w10 (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (stale (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-saved-simple-result s260-bit-pins-are-four-state s260-fast-pipeline-contact-names
     (:e 4vec-p) (:e equal) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))
(defthmd s260-when-issue-is-low-the-source-holds-the-simple-result
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior p fixed)) (old (s260-saved-simple-result prior fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 64 old) (equal (s260-core-pin "issue" pre) 0))
   (equal (s260-saved-simple-result next fixed) old)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-register-components
    (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (pins (list 1 rx)) (g :simple))
    (:instance s260-selected-fast-result-and-unissued-register (mul (s260-core-pin "multiply" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
      (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (d (s260-core-pin "arg3" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (weight (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (simple (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-saved-simple-result s260-bit-pins-are-four-state s260-fast-pipeline-contact-names
     (:e member-equal) (:e eq) (:e 4vec-p) (:e equal) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))
(defthmd s260-fast-writeback-selects-the-saved-register
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))) (op (s260-core-pin "op" pre)) (simple (s260-saved-simple-result prior fixed)))
  (implies (and (bitp rx) (member-equal op '(0 1 2 3 4 8 10 12 13 14)) (unsigned-byte-p 64 simple)) (equal (s260-core-pin "result" pre) simple)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-register-components
  (:instance s260-handshake-and-result-are-original-observations (pins (list 1 rx)))
  (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (pins (list 1 rx)) (g :result))
  (:instance s260-selected-fast-result-and-unissued-register (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (mac (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (quotient (s260-core-pin "quotient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (root (s260-core-pin "root_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (simple (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-saved-simple-result s260-bit-pins-are-four-state s260-result-mux-contact-names
    (:e member-equal) (:e eq) (:e 4vec-p) (:e equal) car-cons cdr-cons cons-equal) (theory 'minimal-theory)))))

(defund s260-fast-specification-shaped-p (tx)
 (if (member-eq (car tx) '(:embed :lut))
     (equal (nth 3 tx) (cadar (last (cadr tx))))
   (equal (nth 3 tx) (acl2::tp-value (car tx) (cadr tx)))))
(defthmd s260-last-extra-fetch-is-the-special-rom-pair
 (equal (last (append args (list pair))) (list pair))
 :hints (("Goal" :induct (len args) :in-theory (enable last))))
(defthmd s260-model-alu-result-is-applied-to-its-recorded-arguments
 (s260-fast-specification-shaped-p (acl2::tp-transaction decoded ram rom tape))
 :hints (("Goal" :do-not-induct t
     :in-theory (e/d (s260-fast-specification-shaped-p acl2::tp-transaction s260-last-extra-fetch-is-the-special-rom-pair)
        (acl2::tp-value acl2::tp-read acl2::tp-args acl2::tp-address acl2::tp-get)))))
(defthmd s260-fast-result-of-a-running-transaction-is-defined-by-its-operands
 (implies (s260-core-matches-running-model prior fixed s rom)
          (s260-fast-specification-shaped-p (acl2::m5d-inflight rom s)))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0)))
    :in-theory (union-theories '(s260-site-transaction-for-cursor s260-model-transaction-at-source-site
              s260-model-alu-result-is-applied-to-its-recorded-arguments (:e bitp)) (theory 'minimal-theory)))))
(defund s260-fast-bus-denotes (wire pair)
 (and (unsigned-byte-p 64 wire) (equal (logext 64 wire) (cadr pair))))
(defund s260-fast-source-operands-match (tx a b c d weight exp)
 (b* ((op (car tx)) (args (cadr tx)))
  (case op
   (:embed (and (unsigned-byte-p 10 weight) (equal (logext 10 weight) (cadar (last args)))))
   (:lut (and (unsigned-byte-p 31 exp) (equal exp (cadar (last args)))))
   (otherwise (and (s260-fast-bus-denotes a (car args))
     (or (member-eq op '(:copy :abs :sat))
       (and (s260-fast-bus-denotes b (cadr args))
            (or (member-eq op '(:add :sub :max))
               (and (s260-fast-bus-denotes c (nth 2 args))
                    (or (eq op :sign-select) (s260-fast-bus-denotes d (nth 3 args))))))))))))
(defthmd s260-correct-fast-operand-buses-supply-the-hardware-reference-calculation
 (implies (and (s260-fast-op-p (car tx)) (s260-fast-specification-shaped-p tx)
               (s260-fast-source-operands-match tx a b c d weight exp))
    (and (s260-fast-needed-p (car tx) a b c d weight exp)
         (equal (s260-fast-reference (car tx) a b c d weight exp) (nth 3 tx))))
 :hints (("Goal" :do-not-induct t
   :in-theory (e/d (s260-fast-op-p s260-fast-specification-shaped-p s260-fast-source-operands-match
     s260-fast-bus-denotes s260-fast-needed-p s260-fast-reference acl2::tp-value member-equal)
      (unsigned-byte-p logext loghead last)))))
