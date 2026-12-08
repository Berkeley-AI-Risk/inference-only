(in-package "SV")

(include-book "source-fast-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-first-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))
; Other operand registers and the previous product may still contain X.
(defthmd s260-general-product-specialization
 (equal (s260-specialize-expressions (s260-pipeline-eqs :product) '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0))) '((concat 64 (* (signx 47 "mul_a") (signx 33 "mul_b")) 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory)))))
(defthmd s260-general-product-active-control
 (s260-binding-agrees-p '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old)))
 :hints (("Goal" :in-theory (enable s260-binding-agrees-p svex-env-lookup svex-env-fastlookup))))
(defthmd s260-general-product-specialized-value
 (implies (and (integerp x) (integerp y)) (equal (svexlist-eval '((concat 64 (* (signx 47 "mul_a") (signx 33 "mul_b")) 0)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old))) (list (loghead 64 (* (logext 47 x) (logext 33 y))))))
 :hints (("Goal" :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup 4vec-times 4vec-concat 4vec-sign-ext
       4vec->lower 4vec->upper 4vec 2vec-p 2vec->val 2vec) ((tau-system))))))
(defthmd s260-general-product-with-arbitrary-inactive-inputs
 (implies (and (integerp x) (integerp y)) (equal (s260-pipeline-values :product (list 1 3 1 0 narrow x y old)) (list (loghead 64 (* (logext 47 x) (logext 33 y))))))
 :hints (("Goal" :use (s260-general-product-active-control s260-general-product-specialized-value
      (:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :product)) (bindings '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 0))) (env (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 0 narrow x y old)))))
     :in-theory (union-theories '(s260-general-product-specialization s260-pipeline-values) (theory 'minimal-theory)))))
(defthmd s260-trained-product-specialization
 (equal (s260-specialize-expressions (s260-pipeline-eqs :product) '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 1))) '((concat 64 (signx 26 "w10_product") 0)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions) (:e s260-pipeline-eqs)) (theory 'minimal-theory)))))
(defthmd s260-trained-product-active-control
 (s260-binding-agrees-p '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 1)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 1 narrow x y old)))
 :hints (("Goal" :in-theory (enable s260-binding-agrees-p svex-env-lookup svex-env-fastlookup))))
(defthmd s260-trained-product-specialized-value
 (implies (integerp narrow) (equal (svexlist-eval '((concat 64 (signx 26 "w10_product") 0)) (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 1 narrow x y old))) (list (loghead 64 (logext 26 narrow)))))
 :hints (("Goal" :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup 4vec-times 4vec-concat 4vec-sign-ext
       4vec->lower 4vec->upper 4vec 2vec-p 2vec->val 2vec) ((tau-system))))))
(defthmd s260-trained-product-with-arbitrary-inactive-inputs
 (implies (integerp narrow) (equal (s260-pipeline-values :product (list 1 3 1 1 narrow x y old)) (list (loghead 64 (logext 26 narrow)))))
 :hints (("Goal" :use (s260-trained-product-active-control s260-trained-product-specialized-value
      (:instance s260-specialized-expressions-denote (xs (s260-pipeline-eqs :product)) (bindings '(("live" . 1) ("age" . 3) ("multiply" . 1) ("use_w10" . 1))) (env (pairlis$ (s260-pipeline-input-fields :product) (list 1 3 1 1 narrow x y old)))))
     :in-theory (union-theories '(s260-trained-product-specialization s260-pipeline-values) (theory 'minimal-theory)))))
(fgl::def-fgl-thm s260-active-operand-capture-5-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) t)
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 5 a b c act coeff x y acc))))
    (and (equal (nth 4 new) 0) (equal (nth 2 new) (loghead 47 a)) (equal (nth 3 new) (loghead 33 b))))) :rule-classes nil)
(fgl::def-fgl-thm s260-active-operand-capture-6-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 6 a b c act coeff x y acc))))
    (and (equal (nth 4 new) a) (equal (nth 2 new) (loghead 47 b)) (equal (nth 3 new) (loghead 33 c))))) :rule-classes nil)
(fgl::def-fgl-thm s260-active-operand-capture-7-0
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 0 7 a b c act coeff x y acc))))
    (and (equal (nth 4 new) a) (equal (nth 2 new) (loghead 47 b)) (equal (nth 3 new) (loghead 33 c))))) :rule-classes nil)
(fgl::def-fgl-thm s260-active-operand-capture-6-1
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))
  (let ((new (s260-pipeline-values :multiply-inputs (list 1 1 1 6 a b c act coeff x y acc))))
    (and (equal (nth 4 new) a) (equal (nth 0 new) (loghead 16 c)) (equal (nth 1 new) (loghead 10 b))))) :rule-classes nil)
(fgl::def-fgl-thm s260-active-product-accumulation
 (implies (and (member-equal op '(5 6 7)) (unsigned-byte-p 64 acc) (unsigned-byte-p 64 product))
    (equal (s260-pipeline-values :accumulate (list 1 4 1 op acc product old))
           (list (loghead 64 (if (equal op 7) (- acc product) (+ acc product)))))) :rule-classes nil)
(fgl::def-fgl-thm s260-product-writeback-with-arbitrary-inactive-values
 (implies (and (member-equal op '(5 6 7)) (unsigned-byte-p 64 mac))
   (equal (s260-pipeline-values :result (list op mac quotient root simple)) (list mac))) :rule-classes nil)

(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-product-held-accumulator
 (implies (unsigned-byte-p 64 acc)
    (equal (nth 4 (s260-pipeline-values :multiply-inputs (list 0 1 trained op a b c act coeff x y acc))) acc)) :rule-classes nil)
(fgl::def-fgl-thm s260-mac-value-after-accumulation
 (implies (and (member-equal age '(5 6)) (unsigned-byte-p 64 old))
   (equal (s260-pipeline-values :accumulate (list 1 age 1 op acc product old)) (list old))) :rule-classes nil)
(defund s260-product-register-paths ()
 (s260-child-paths '("core") '("activation" "coefficient" "mul_a" "mul_b" "accumulator" "product" "mac_value")))
(defund s260-product-regs (prior fixed)
 (s260-port-values (s260-product-register-paths) (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 1 fixed))))
(defthmd s260-product-carry-checked
 (let ((paths (s260-product-register-paths)) (table (s260-instrumented-ports)))
  (and (s260-high-regs-preserved-p paths table (car (s260-machine))) (s260-low-regs-ignore-rx-p paths table)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-product-register-paths) (:e s260-instrumented-ports) (:e s260-machine) (:e car)
   (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)) (theory 'minimal-theory)))))
(defthmd s260-multiplier-registers-cross-the-clock
 (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)) (paths (s260-product-register-paths)))
    (and (equal (s260-product-regs next fixed) (s260-port-values paths post))
         (implies (equal (car pins) 1) (equal (s260-port-values paths pre) (s260-product-regs prior fixed)))))
 :hints (("Goal" :use (s260-product-carry-checked
     (:instance s260-register-carry-denotes (paths (s260-product-register-paths)) (table (s260-instrumented-ports)) (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
              (before (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
     (:instance s260-registers-ignore-serial-denotes (paths (s260-product-register-paths)) (table (s260-instrumented-ports)) (before prior) (rx (cadr pins))))
   :in-theory (union-theories '(s260-product-regs s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-w10-inputs-at-evaluated-ports
 (let ((pre (svex-alist-eval (s260-instrumented-ports) env)))
   (equal (s260-port-values *s260-w10-product-inputs* pre) (list (s260-core-pin "coefficient" pre) (s260-core-pin "activation" pre))))
 :hints (("Goal" :in-theory (union-theories '(s260-port-values s260-core-pin s260-pin svex-env-lookup-of-svex-alist-eval
      (:e svar) (:e svex-lookup) (:e s260-instrumented-ports) endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
    (theory 'minimal-theory)))))
(defthmd s260-w10-primitive-receives-its-source-registers
 (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (equal (s260-port-values *s260-w10-product-inputs* pre) (list (s260-core-pin "coefficient" pre) (s260-core-pin "activation" pre))))
 :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-w10-inputs-at-evaluated-ports mv-nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-product-port-lists
 (and (equal (s260-port-values (s260-pipeline-inputs :multiply-inputs) sample) (list (s260-core-pin "issue" sample) (s260-core-pin "multiply" sample) (s260-core-pin "use_w10" sample) (s260-core-pin "op" sample) (s260-core-pin "arg0" sample) (s260-core-pin "arg1" sample) (s260-core-pin "arg2" sample) (s260-core-pin "activation" sample) (s260-core-pin "coefficient" sample) (s260-core-pin "mul_a" sample) (s260-core-pin "mul_b" sample) (s260-core-pin "accumulator" sample)))
   (equal (s260-port-values (s260-pipeline-outputs :multiply-inputs) sample) (list (s260-core-pin "activation" sample) (s260-core-pin "coefficient" sample) (s260-core-pin "mul_a" sample) (s260-core-pin "mul_b" sample) (s260-core-pin "accumulator" sample)))
   (equal (s260-port-values (s260-pipeline-inputs :product) sample) (list (s260-core-pin "live" sample) (s260-core-pin "age" sample) (s260-core-pin "multiply" sample) (s260-core-pin "use_w10" sample) (s260-core-pin "w10_product" sample) (s260-core-pin "mul_a" sample) (s260-core-pin "mul_b" sample) (s260-core-pin "product" sample)))
   (equal (s260-port-values (s260-pipeline-outputs :product) sample) (list (s260-core-pin "product" sample)))
   (equal (s260-port-values (s260-pipeline-inputs :accumulate) sample) (list (s260-core-pin "live" sample) (s260-core-pin "age" sample) (s260-core-pin "multiply" sample) (s260-core-pin "op" sample) (s260-core-pin "accumulator" sample) (s260-core-pin "product" sample) (s260-core-pin "mac_value" sample)))
   (equal (s260-port-values (s260-pipeline-outputs :accumulate) sample) (list (s260-core-pin "mac_value" sample)))
   (equal (s260-port-values (s260-pipeline-inputs :result) sample) (list (s260-core-pin "op" sample) (s260-core-pin "mac_value" sample) (s260-core-pin "quotient" sample) (s260-core-pin "root_value" sample) (s260-core-pin "simple_value" sample)))
   (equal (s260-port-values (s260-pipeline-outputs :result) sample) (list (s260-core-pin "result" sample)))
   (equal (s260-port-values (s260-product-register-paths) sample) (list (s260-core-pin "activation" sample) (s260-core-pin "coefficient" sample) (s260-core-pin "mul_a" sample) (s260-core-pin "mul_b" sample) (s260-core-pin "accumulator" sample) (s260-core-pin "product" sample) (s260-core-pin "mac_value" sample)))
   (equal (s260-port-values '(("core" . "w10_product")) sample) (list (s260-core-pin "w10_product" sample))))
 :hints (("Goal" :in-theory (enable s260-core-pin s260-pin s260-port-values s260-product-register-paths s260-pipeline-inputs s260-pipeline-outputs))))
(defthmd s260-product-datapath-on-source-edge
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (bitp rx)
   (and (equal (list (s260-core-pin "activation" post) (s260-core-pin "coefficient" post) (s260-core-pin "mul_a" post) (s260-core-pin "mul_b" post) (s260-core-pin "accumulator" post)) (s260-pipeline-values :multiply-inputs (list (s260-core-pin "issue" pre) (s260-core-pin "multiply" pre) (s260-core-pin "use_w10" pre) (s260-core-pin "op" pre) (s260-core-pin "arg0" pre) (s260-core-pin "arg1" pre) (s260-core-pin "arg2" pre) (s260-core-pin "activation" pre) (s260-core-pin "coefficient" pre) (s260-core-pin "mul_a" pre) (s260-core-pin "mul_b" pre) (s260-core-pin "accumulator" pre))))
   (equal (list (s260-core-pin "product" post)) (s260-pipeline-values :product (list (s260-core-pin "live" pre) (s260-core-pin "age" pre) (s260-core-pin "multiply" pre) (s260-core-pin "use_w10" pre) (s260-core-pin "w10_product" pre) (s260-core-pin "mul_a" pre) (s260-core-pin "mul_b" pre) (s260-core-pin "product" pre))))
   (equal (list (s260-core-pin "mac_value" post)) (s260-pipeline-values :accumulate (list (s260-core-pin "live" pre) (s260-core-pin "age" pre) (s260-core-pin "multiply" pre) (s260-core-pin "op" pre) (s260-core-pin "accumulator" pre) (s260-core-pin "product" pre) (s260-core-pin "mac_value" pre))))
   (equal (list (s260-core-pin "result" pre)) (s260-pipeline-values :result (list (s260-core-pin "op" pre) (s260-core-pin "mac_value" pre) (s260-core-pin "quotient" pre) (s260-core-pin "root_value" pre) (s260-core-pin "simple_value" pre)))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (g :multiply-inputs) (pins (list 1 rx)))
   (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (g :product) (pins (list 1 rx)))
   (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (g :accumulate) (pins (list 1 rx)))
   (:instance stories260k-rtl-fast-alu-multiplier-pipeline-and-result-mux-follow-the-source-equations (g :result) (pins (list 1 rx))))
   :in-theory (union-theories '(s260-product-port-lists s260-bit-pins-are-four-state (:e 4vec-p) (:e bitp) (:e eq) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-trained-lane-at-the-source-registers
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (integerp (s260-core-pin "coefficient" pre)) (integerp (s260-core-pin "activation" pre)))
    (equal (s260-core-pin "w10_product" pre) (loghead 26 (* (logext 10 (s260-core-pin "coefficient" pre)) (logext 16 (s260-core-pin "activation" pre)))))))
 :hints (("Goal" :use ((:instance s260-w10-primitive-receives-its-source-registers (pins (list 1 rx)))
      (:instance stories260k-rtl-trained-multiplier-returns-the-signed-w10-by-a16-product (pins (list 1 rx)) (weight (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (activation (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-product-register-lists-on-source-edge
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (and (equal (s260-product-regs prior fixed) (list (s260-core-pin "activation" pre) (s260-core-pin "coefficient" pre) (s260-core-pin "mul_a" pre) (s260-core-pin "mul_b" pre) (s260-core-pin "accumulator" pre) (s260-core-pin "product" pre) (s260-core-pin "mac_value" pre))) (equal (s260-product-regs next fixed) (list (s260-core-pin "activation" post) (s260-core-pin "coefficient" post) (s260-core-pin "mul_a" post) (s260-core-pin "mul_b" post) (s260-core-pin "accumulator" post) (s260-core-pin "product" post) (s260-core-pin "mac_value" post)))))
 :hints (("Goal" :use ((:instance s260-multiplier-registers-cross-the-clock (pins (list 1 rx))))
    :in-theory (union-theories '(s260-product-port-lists car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-product-project-7-fields
 (implies (equal words (list act coeff x y acc prod mac)) (and (equal (nth 0 words) act) (equal (nth 1 words) coeff) (equal (nth 2 words) x) (equal (nth 3 words) y) (equal (nth 4 words) acc) (equal (nth 5 words) prod) (equal (nth 6 words) mac)))
 :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-product-saved-fields
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (and (equal (nth 0 (s260-product-regs prior fixed)) (s260-core-pin "activation" pre))
    (equal (nth 1 (s260-product-regs prior fixed)) (s260-core-pin "coefficient" pre))
    (equal (nth 2 (s260-product-regs prior fixed)) (s260-core-pin "mul_a" pre))
    (equal (nth 3 (s260-product-regs prior fixed)) (s260-core-pin "mul_b" pre))
    (equal (nth 4 (s260-product-regs prior fixed)) (s260-core-pin "accumulator" pre))
    (equal (nth 5 (s260-product-regs prior fixed)) (s260-core-pin "product" pre))
    (equal (nth 6 (s260-product-regs prior fixed)) (s260-core-pin "mac_value" pre))
    (equal (nth 0 (s260-product-regs next fixed)) (s260-core-pin "activation" post))
    (equal (nth 1 (s260-product-regs next fixed)) (s260-core-pin "coefficient" post))
    (equal (nth 2 (s260-product-regs next fixed)) (s260-core-pin "mul_a" post))
    (equal (nth 3 (s260-product-regs next fixed)) (s260-core-pin "mul_b" post))
    (equal (nth 4 (s260-product-regs next fixed)) (s260-core-pin "accumulator" post))
    (equal (nth 5 (s260-product-regs next fixed)) (s260-core-pin "product" post))
    (equal (nth 6 (s260-product-regs next fixed)) (s260-core-pin "mac_value" post))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-register-lists-on-source-edge (:instance s260-product-project-7-fields (words (s260-product-regs prior fixed)) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (prod (s260-core-pin "product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (mac (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
       (:instance s260-product-project-7-fields (words (s260-product-regs (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed)) (act (s260-core-pin "activation" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (prod (s260-core-pin "product" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (mac (s260-core-pin "mac_value" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-general-product-on-the-source-edge
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "age" pre) 3) (equal (s260-core-pin "multiply" pre) 1) (equal (s260-core-pin "use_w10" pre) 0) (integerp (s260-core-pin "mul_a" pre)) (integerp (s260-core-pin "mul_b" pre))) (equal (s260-core-pin "product" post) (loghead 64 (* (logext 47 (s260-core-pin "mul_a" pre)) (logext 33 (s260-core-pin "mul_b" pre)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-general-product-with-arbitrary-inactive-inputs (narrow (s260-core-pin "w10_product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (old (s260-core-pin "product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-trained-product-on-the-source-edge
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "age" pre) 3) (equal (s260-core-pin "multiply" pre) 1) (equal (s260-core-pin "use_w10" pre) 1) (integerp (s260-core-pin "w10_product" pre))) (equal (s260-core-pin "product" post) (loghead 64 (logext 26 (s260-core-pin "w10_product" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-trained-product-with-arbitrary-inactive-inputs (narrow (s260-core-pin "w10_product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (old (s260-core-pin "product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-accumulator-holds-without-issue
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "issue" pre) 0) (equal (s260-core-pin "multiply" pre) 1) (unsigned-byte-p 64 (s260-core-pin "accumulator" pre))) (equal (s260-core-pin "accumulator" post) (s260-core-pin "accumulator" pre))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-product-held-accumulator (trained (s260-core-pin "use_w10" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-accumulates-on-age-four
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "age" pre) 4) (equal (s260-core-pin "multiply" pre) 1) (member-equal (s260-core-pin "op" pre) '(5 6 7)) (unsigned-byte-p 64 (s260-core-pin "accumulator" pre)) (unsigned-byte-p 64 (s260-core-pin "product" pre))) (equal (s260-core-pin "mac_value" post) (loghead 64 (if (equal (s260-core-pin "op" pre) 7) (- (s260-core-pin "accumulator" pre) (s260-core-pin "product" pre)) (+ (s260-core-pin "accumulator" pre) (s260-core-pin "product" pre)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-active-product-accumulation (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (product (s260-core-pin "product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (old (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-mac-value-holds-on-ages-five-and-six
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "live" pre) 1) (member-equal (s260-core-pin "age" pre) '(5 6)) (equal (s260-core-pin "multiply" pre) 1) (unsigned-byte-p 64 (s260-core-pin "mac_value" pre))) (equal (s260-core-pin "mac_value" post) (s260-core-pin "mac_value" pre))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-mac-value-after-accumulation (age (s260-core-pin "age" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (product (s260-core-pin "product" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (old (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-writes-back-the-selected-product
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal (s260-core-pin "op" pre) '(5 6 7)) (unsigned-byte-p 64 (s260-core-pin "mac_value" pre))) (equal (s260-core-pin "result" pre) (s260-core-pin "mac_value" pre))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-product-writeback-with-arbitrary-inactive-values (op (s260-core-pin "op" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (mac (s260-core-pin "mac_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (quotient (s260-core-pin "quotient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (root (s260-core-pin "root_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (simple (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-product-port-lists s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-issued-inputs-on-source-5-0
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "op" pre) 5) (equal (s260-core-pin "use_w10" pre) 0) (equal (s260-core-pin "issue" pre) 1) (equal (s260-core-pin "multiply" pre) 1)
       (unsigned-byte-p 64 (s260-core-pin "arg0" pre)) (unsigned-byte-p 64 (s260-core-pin "arg1" pre)) )
   (and (equal (s260-core-pin "accumulator" post) 0)
        (equal (s260-core-pin "mul_a" post) (loghead 47 (s260-core-pin "arg0" pre))) (equal (s260-core-pin "mul_b" post) (loghead 33 (s260-core-pin "arg1" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-active-operand-capture-5-0 (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '(s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-issued-inputs-on-source-6-0
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "op" pre) 6) (equal (s260-core-pin "use_w10" pre) 0) (equal (s260-core-pin "issue" pre) 1) (equal (s260-core-pin "multiply" pre) 1)
       (unsigned-byte-p 64 (s260-core-pin "arg0" pre)) (unsigned-byte-p 64 (s260-core-pin "arg1" pre)) (unsigned-byte-p 64 (s260-core-pin "arg2" pre)))
   (and (equal (s260-core-pin "accumulator" post) (s260-core-pin "arg0" pre))
        (equal (s260-core-pin "mul_a" post) (loghead 47 (s260-core-pin "arg1" pre))) (equal (s260-core-pin "mul_b" post) (loghead 33 (s260-core-pin "arg2" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-active-operand-capture-6-0 (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '(s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-issued-inputs-on-source-7-0
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "op" pre) 7) (equal (s260-core-pin "use_w10" pre) 0) (equal (s260-core-pin "issue" pre) 1) (equal (s260-core-pin "multiply" pre) 1)
       (unsigned-byte-p 64 (s260-core-pin "arg0" pre)) (unsigned-byte-p 64 (s260-core-pin "arg1" pre)) (unsigned-byte-p 64 (s260-core-pin "arg2" pre)))
   (and (equal (s260-core-pin "accumulator" post) (s260-core-pin "arg0" pre))
        (equal (s260-core-pin "mul_a" post) (loghead 47 (s260-core-pin "arg1" pre))) (equal (s260-core-pin "mul_b" post) (loghead 33 (s260-core-pin "arg2" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-active-operand-capture-7-0 (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '(s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-issued-inputs-on-source-6-1
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-core-pin "op" pre) 6) (equal (s260-core-pin "use_w10" pre) 1) (equal (s260-core-pin "issue" pre) 1) (equal (s260-core-pin "multiply" pre) 1)
       (unsigned-byte-p 64 (s260-core-pin "arg0" pre)) (unsigned-byte-p 64 (s260-core-pin "arg1" pre)) (unsigned-byte-p 64 (s260-core-pin "arg2" pre)))
   (and (equal (s260-core-pin "accumulator" post) (s260-core-pin "arg0" pre))
        (equal (s260-core-pin "activation" post) (loghead 16 (s260-core-pin "arg2" pre))) (equal (s260-core-pin "coefficient" post) (loghead 10 (s260-core-pin "arg1" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-datapath-on-source-edge (:instance s260-active-operand-capture-6-1 (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (act (s260-core-pin "activation" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (coeff (s260-core-pin "coefficient" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (x (s260-core-pin "mul_a" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (y (s260-core-pin "mul_b" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (acc (s260-core-pin "accumulator" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '(s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-product-legal (op trained a b c)
 (and (member-equal op '(5 6 7)) (bitp trained) (implies (equal trained 1) (equal op 6))
      (signed-byte-p 64 a) (signed-byte-p 64 b) (integerp c) (implies (not (equal op 5)) (signed-byte-p 64 c))
      (if (equal trained 1) (and (signed-byte-p 10 b) (signed-byte-p 16 c))
        (and (signed-byte-p 47 (if (equal op 5) a b)) (signed-byte-p 33 (if (equal op 5) b c))))))
(defund s260-product-term (op a b c) (if (equal op 5) (* a b) (* b c)))
(defund s260-product-exact-value (op a b c)
 (acl2::tp-value (nth op *s14-operation-order*) (list (list nil a) (list nil b) (list nil c))))
(defthmd s260-model-product-operation
 (implies (member-equal op '(5 6 7))
  (equal (s260-product-exact-value op a b c) (case op (5 (* a b)) (6 (+ a (* b c))) (otherwise (- a (* b c))))))
 :hints (("Goal" :cases ((equal op 5) (equal op 6) (equal op 7))
      :in-theory (enable s260-product-exact-value acl2::tp-value))))
(defthmd s260-product-bits-interpret-the-signed-operand
 (and (implies (signed-byte-p 47 x) (equal (logext 47 (loghead 47 x)) x))
      (implies (signed-byte-p 33 y) (equal (logext 33 (loghead 33 y)) y))
      (implies (signed-byte-p 10 b) (equal (logext 10 (loghead 10 b)) b))
      (implies (signed-byte-p 16 c) (equal (logext 16 (loghead 16 c)) c))
      (implies (signed-byte-p 26 w) (equal (logext 26 (loghead 26 w)) w))
      (implies (signed-byte-p 64 r) (equal (logext 64 (loghead 64 r)) r))
      (equal (loghead 47 (loghead 64 x)) (loghead 47 x)) (equal (loghead 33 (loghead 64 y)) (loghead 33 y))
      (equal (loghead 10 (loghead 64 b)) (loghead 10 b)) (equal (loghead 16 (loghead 64 c)) (loghead 16 c)))
 :hints (("Goal" :in-theory (enable bitops::loghead-of-loghead-2))))
(defthmd s260-narrow-product-fits-register
 (implies (and (signed-byte-p 10 b) (signed-byte-p 16 c)) (signed-byte-p 26 (* b c)))
 :hints (("Goal" :nonlinearp t :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-product-negation-at-word-width
 (implies (integerp p) (equal (loghead 64 (- (loghead 64 p))) (loghead 64 (- p))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance bitops::loghead-of-*-of-loghead-same (n 64) (x -1) (y p))
            (:instance bitops::loghead-of-*-of-loghead-same (n 64) (x -1) (y (loghead 64 p))))
   :in-theory (enable bitops::loghead-of-loghead-2))))
(defthmd s260-signed-accumulation-at-word-width
 (implies (and (integerp a) (integerp p))
   (and (equal (loghead 64 (+ (loghead 64 a) (loghead 64 p))) (loghead 64 (+ a p)))
        (equal (loghead 64 (- (loghead 64 a) (loghead 64 p))) (loghead 64 (- a p)))))
 :hints (("Goal" :do-not '(preprocess)
     :use ((:instance bitops::loghead-of-+-of-loghead-same (n 64) (x a) (y p))
           (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x a) (y (- p)))
           (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x (loghead 64 a)) (y (- (loghead 64 p))))
           s260-product-negation-at-word-width)
     :in-theory (union-theories '(ifix bitops::loghead-of-loghead-2 (:type-prescription acl2::loghead-type) (:e nfix) (:e <) (:e equal))
                                (theory 'minimal-theory)))))
(defthmd s260-product-stage-widths
 (implies (s260-product-legal op trained a b c)
  (b* ((x (if (equal op 5) a b)) (y (if (equal op 5) b c)) (term (s260-product-term op a b c)))
   (and (equal term (* x y)) (integerp term) (integerp a) (integerp b) (integerp c)
      (implies (equal trained 0) (and (equal (logext 47 (loghead 47 x)) x) (equal (logext 33 (loghead 33 y)) y)))
      (implies (equal trained 1) (and (equal (logext 10 (loghead 10 b)) b) (equal (logext 16 (loghead 16 c)) c)
              (equal (logext 26 (loghead 26 (* b c))) (* b c))))
      (equal (loghead 64 (if (equal op 7) (- (if (equal op 5) 0 (loghead 64 a)) (loghead 64 term))
                                         (+ (if (equal op 5) 0 (loghead 64 a)) (loghead 64 term))))
             (loghead 64 (s260-product-exact-value op a b c))))))
 :hints (("Goal" :cases ((equal op 5) (equal op 6) (equal trained 0))
    :use (s260-narrow-product-fits-register (:instance s260-signed-accumulation-at-word-width (p (* b c))))
    :in-theory (enable s260-product-term s260-product-legal s260-model-product-operation s260-product-bits-interpret-the-signed-operand))))

(defund s260-product-control (pre age op trained)
 (and (equal (s260-core-pin "op" pre) op) (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "multiply" pre) 1)
      (equal (s260-core-pin "use_w10" pre) trained) (equal (s260-core-pin "age" pre) age) (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))))
(defund s260-product-operands (pre op a b c)
 (and (equal (s260-core-pin "arg0" pre) (loghead 64 a)) (equal (s260-core-pin "arg1" pre) (loghead 64 b))
      (implies (not (equal op 5)) (equal (s260-core-pin "arg2" pre) (loghead 64 c)))))
; Track only registers needed on a later clock. Before issue and after retirement
; their old bits can be arbitrary four-state values.
(defund s260-product-stage (age regs op trained a b c)
 (case age
  (3 (and (equal (nth 4 regs) (if (equal op 5) 0 (loghead 64 a)))
          (if (equal trained 1) (and (equal (nth 0 regs) (loghead 16 c)) (equal (nth 1 regs) (loghead 10 b)))
            (and (equal (nth 2 regs) (loghead 47 (if (equal op 5) a b))) (equal (nth 3 regs) (loghead 33 (if (equal op 5) b c)))))))
  (4 (and (equal (nth 4 regs) (if (equal op 5) 0 (loghead 64 a))) (equal (nth 5 regs) (loghead 64 (s260-product-term op a b c)))))
  ((5 6 7) (equal (nth 6 regs) (loghead 64 (s260-product-exact-value op a b c))))
  (otherwise t)))
(defthmd s260-type-of-result-bus (unsigned-byte-p 64 (loghead 64 x)))
(defthm s260-active-product-domain-controls
 (implies (s260-product-legal op trained a b c)
  (and (member-equal op '(5 6 7)) (bitp trained) (implies (equal trained 1) (equal op 6))))
 :hints (("Goal" :in-theory (enable s260-product-legal))) :rule-classes nil)
(defthm s260-four-product-modes
 (implies (s260-product-legal op trained a b c)
    (or (and (equal trained 0) (equal op 5)) (and (equal trained 0) (equal op 6))
        (and (equal trained 0) (equal op 7)) (and (equal trained 1) (equal op 6))))
 :hints (("Goal" :in-theory (enable s260-product-legal bitp))) :rule-classes nil)
(defthmd s260-widths-of-issued-arguments
 (and (unsigned-byte-p 64 (loghead 64 a)) (unsigned-byte-p 64 (loghead 64 b)) (unsigned-byte-p 64 (loghead 64 c))
      (equal (loghead 47 (loghead 64 a)) (loghead 47 a)) (equal (loghead 47 (loghead 64 b)) (loghead 47 b))
      (equal (loghead 33 (loghead 64 b)) (loghead 33 b)) (equal (loghead 33 (loghead 64 c)) (loghead 33 c))
      (equal (loghead 10 (loghead 64 b)) (loghead 10 b)) (equal (loghead 16 (loghead 64 c)) (loghead 16 c)))
 :hints (("Goal" :in-theory (enable bitops::loghead-of-loghead-2))))
(defthmd s260-product-at-issue-clock
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-product-legal op trained a b c) (s260-product-control pre 2 op trained) (s260-product-operands pre op a b c))
     (s260-product-stage 3 (s260-product-regs next fixed) op trained a b c)))
 :hints (("Goal" :cases ((equal op 5) (equal op 6) (equal trained 1)) :do-not '(preprocess)
     :use (s260-widths-of-issued-arguments s260-four-product-modes s260-product-saved-fields s260-issued-inputs-on-source-5-0 s260-issued-inputs-on-source-6-0
                s260-issued-inputs-on-source-7-0 s260-issued-inputs-on-source-6-1)
     :in-theory (union-theories '(s260-product-stage s260-product-control s260-product-operands
         (:e equal) (:e loghead) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-multiplication-clock-forms-product
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-product-legal op trained a b c) (s260-product-control pre 3 op trained)
         (s260-product-stage 3 (s260-product-regs prior fixed) op trained a b c))
     (s260-product-stage 4 (s260-product-regs next fixed) op trained a b c)))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal trained 1) (equal op 5)) :use (s260-product-saved-fields s260-general-product-on-the-source-edge s260-trained-product-on-the-source-edge s260-source-accumulator-holds-without-issue s260-trained-lane-at-the-source-registers s260-product-stage-widths s260-four-product-modes)
  :in-theory (union-theories '(s260-product-control s260-product-stage s260-type-of-result-bus (:type-prescription acl2::loghead-type)
       (:e bitp) (:e member-equal) (:e unsigned-byte-p) (:e binary-+) (:e equal) (:e eql) (:e <) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-accumulation-clock-forms-reference-value
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-product-legal op trained a b c) (s260-product-control pre 4 op trained)
         (s260-product-stage 4 (s260-product-regs prior fixed) op trained a b c))
     (s260-product-stage 5 (s260-product-regs next fixed) op trained a b c)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-saved-fields s260-source-accumulates-on-age-four s260-active-product-domain-controls s260-product-stage-widths)
  :in-theory (union-theories '(s260-product-control s260-product-stage s260-type-of-result-bus (:type-prescription acl2::loghead-type)
       (:e bitp) (:e member-equal) (:e unsigned-byte-p) (:e binary-+) (:e equal) (:e eql) (:e <) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-product-final-stage-is-result
 (implies (member-equal age '(5 6 7))
   (equal (s260-product-stage age regs op trained a b c) (equal (nth 6 regs) (loghead 64 (s260-product-exact-value op a b c)))))
 :hints (("Goal" :in-theory (enable s260-product-stage))))
(defthmd s260-final-stage-reaches-mac-wire
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (member-equal age '(5 6 7)) (s260-product-stage age (s260-product-regs prior fixed) op trained a b c))
   (and (equal (s260-core-pin "mac_value" pre) (loghead 64 (s260-product-exact-value op a b c)))
        (unsigned-byte-p 64 (s260-core-pin "mac_value" pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-product-saved-fields
      (:instance s260-type-of-result-bus (x (s260-product-exact-value op a b c))))
     :in-theory (union-theories '(s260-product-final-stage-is-result) (theory 'minimal-theory)))))
(defthmd s260-product-holds-through-retirement
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (member-equal age '(5 6)) (s260-product-control pre age op trained)
         (s260-product-stage age (s260-product-regs prior fixed) op trained a b c))
     (s260-product-stage (1+ age) (s260-product-regs next fixed) op trained a b c)))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 5) (equal age 6)) :use (s260-final-stage-reaches-mac-wire s260-product-saved-fields s260-source-mac-value-holds-on-ages-five-and-six (:instance s260-type-of-result-bus (x (s260-product-exact-value op a b c))))
  :in-theory (union-theories '(s260-product-control s260-product-final-stage-is-result (:type-prescription acl2::loghead-type)
      member-equal endp atom (:e consp) (:e car) (:e cdr) (:e bitp) (:e member-equal) (:e unsigned-byte-p) (:e binary-+) (:e equal) (:e eql) (:e <) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-product-retirement-bus
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-product-legal op trained a b c) (s260-product-control pre 7 op trained)
      (s260-product-stage 7 (s260-product-regs prior fixed) op trained a b c))
    (equal (s260-core-pin "result" pre) (loghead 64 (s260-product-exact-value op a b c)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-final-stage-reaches-mac-wire (age 7)) s260-product-saved-fields s260-source-writes-back-the-selected-product s260-active-product-domain-controls (:instance s260-type-of-result-bus (x (s260-product-exact-value op a b c))))
  :in-theory (union-theories '(s260-product-control s260-type-of-result-bus (:type-prescription acl2::loghead-type)
       (:e bitp) (:e member-equal) (:e unsigned-byte-p) (:e binary-+) (:e equal) (:e eql) (:e <) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-product-stage-before-issue-and-after-store
 (and (s260-product-stage 0 regs op trained a b c) (s260-product-stage 1 regs op trained a b c)
      (s260-product-stage 2 regs op trained a b c) (s260-product-stage 8 regs op trained a b c))
 :hints (("Goal" :in-theory (enable s260-product-stage))))
(defthmd s260-product-stage-follows-the-source-clock
 (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (s260-product-legal op trained a b c) (s260-product-control pre age op trained)
            (implies (equal age 2) (s260-product-operands pre op a b c)) (s260-product-stage age (s260-product-regs prior fixed) op trained a b c))
    (and (s260-product-stage (1+ age) (s260-product-regs next fixed) op trained a b c)
         (implies (equal age 7) (equal (s260-core-pin "result" pre) (loghead 64 (s260-product-exact-value op a b c)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-eight-ages s260-product-at-issue-clock s260-multiplication-clock-forms-product
          s260-accumulation-clock-forms-reference-value s260-product-holds-through-retirement s260-product-retirement-bus)
    :in-theory (union-theories '(s260-product-stage-before-issue-and-after-store (:e equal) (:e member-equal) (:e binary-+) (:e eql)) (theory 'minimal-theory)))))
(defund s260-product-attempt-p (p prior fixed age op trained a b c)
 (b* (((mv & pre &) (s260-instrumented-rise prior p fixed)))
  (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s260-product-control pre age op trained)
       (implies (equal age 2) (s260-product-operands pre op a b c)))))
(defthmd s260-product-measured-edge-advances
 (b* (((mv next pre &) (s260-instrumented-rise prior p fixed)))
  (implies (and (unsigned-byte-p 3 age) (s260-product-legal op trained a b c) (s260-product-attempt-p p prior fixed age op trained a b c) (s260-product-stage age (s260-product-regs prior fixed) op trained a b c))
     (and (s260-product-stage (1+ age) (s260-product-regs next fixed) op trained a b c) (implies (equal age 7) (equal (s260-core-pin "result" pre) (loghead 64 (s260-product-exact-value op a b c)))))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-product-stage-follows-the-source-clock (rx (cadr p))))
    :in-theory (union-theories '(s260-product-attempt-p (:e bitp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-measured-product-slot-p (pins prior fixed age op trained a b c)
 (if (endp pins) t
   (b* ((p (car pins)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
    (and (s260-product-attempt-p p prior fixed age op trained a b c) (s260-measured-product-slot-p (cdr pins) next fixed (1+ (nfix age)) op trained a b c)))))
(defun s260-product-store-buses (pins prior fixed age)
 (if (endp pins) nil
    (b* ((p (car pins)) ((mv next pre &) (s260-instrumented-rise prior p fixed)) (rest (s260-product-store-buses (cdr pins) next fixed (1+ (nfix age)))))
      (if (equal age 7) (cons (s260-core-pin "result" pre) rest) rest))))
(defthm s260-product-prefix-bounds
 (implies (and (natp k) (natp age) (<= (+ age (1+ k)) 8))
    (and (unsigned-byte-p 3 age) (< age 8) (natp (1+ age)) (<= (+ (1+ age) k) 8)
       (implies (equal age 7) (equal k 0)) (equal (+ age (1+ k)) (+ (1+ age) k))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))) :rule-classes nil)
(defun s260-product-slot-induct (pins prior fixed age)
 (if (endp pins) (list prior age)
  (b* (((mv next & &) (s260-instrumented-rise prior (car pins) fixed)))
    (s260-product-slot-induct (cdr pins) next fixed (1+ age)))))
(defthmd s260-product-tail-is-empty
 (iff (equal (len xs) 0) (not (consp xs))) :hints (("Goal" :expand ((len xs)))))
(defthmd s260-product-slot-original-result
 (b* ((out (s260-product-store-buses pins prior fixed age)))
  (implies (and (natp age) (<= (+ age (len pins)) 8) (s260-product-legal op trained a b c) (s260-product-stage age (s260-product-regs prior fixed) op trained a b c)
             (s260-measured-product-slot-p pins prior fixed age op trained a b c))
    (equal out (if (and (consp pins) (equal (+ age (len pins)) 8)) (list (loghead 64 (s260-product-exact-value op a b c))) nil))))
 :hints (("Goal" :induct (s260-product-slot-induct pins prior fixed age)
       :in-theory (union-theories '(s260-product-slot-induct endp atom) (theory 'minimal-theory)))
    ("Subgoal *1/2" :cases ((equal age 7) (consp (cdr pins))) :use ((:instance s260-product-measured-edge-advances (p (car pins))) (:instance s260-product-prefix-bounds (k (len (cdr pins))))
                       (:instance s260-positive-copy-tail-length (xs (cdr pins))) (:instance s260-product-tail-is-empty (xs (cdr pins))))
        :expand ((len pins) (:free (phase) (s260-measured-product-slot-p pins prior fixed phase op trained a b c))
           (:free (phase) (s260-product-store-buses pins prior fixed phase))
           )
        :in-theory (union-theories '(s260-product-stage-before-issue-and-after-store nfix natp (:e unsigned-byte-p) (:e binary-+) (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
    ("Subgoal *1/1" :expand ((s260-product-store-buses pins prior fixed age)) :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
(defconst *s260-product-mode-pins* '(("core" . "live") ("core" . "op")))
(defconst *s260-product-work-pins* '(("core" . "issue") ("core" . "multiply") ("core" . "store")))
(defund s260-product-age-test (age k) (svex-call 'concat (list 1 (svex-call '== (list age k)) 0)))
(defund s260-product-work-rhs ()
 (let ((age (car (s260-copy-observables '(("core" . "age")) nil))))
   (list (s260-product-age-test age 2) 1 (s260-product-age-test age 7))))
(defund s260-product-work-formula (op)
 (svex-rewrite-top (s260-transfer-claim (s260-copy-observables *s260-product-mode-pins* nil) (list 1 op)
           (s260-copy-observables *s260-product-work-pins* nil) (s260-product-work-rhs))))
(local (make-event (s260-lrat-equality-event '*s260-product-work-proof-5* (s260-product-work-formula 5) -1)))
(local (defthmd s260-product-work-proof-5
 (equal (svex-eval (s260-product-work-formula 5) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-product-work-formula 5)) (b -1) (proof *s260-product-work-proof-5*)))
      :in-theory (union-theories '((:e s260-product-work-formula) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(local (make-event (s260-lrat-equality-event '*s260-product-work-proof-6* (s260-product-work-formula 6) -1)))
(local (defthmd s260-product-work-proof-6
 (equal (svex-eval (s260-product-work-formula 6) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-product-work-formula 6)) (b -1) (proof *s260-product-work-proof-6*)))
      :in-theory (union-theories '((:e s260-product-work-formula) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(local (make-event (s260-lrat-equality-event '*s260-product-work-proof-7* (s260-product-work-formula 7) -1)))
(local (defthmd s260-product-work-proof-7
 (equal (svex-eval (s260-product-work-formula 7) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-product-work-formula 7)) (b -1) (proof *s260-product-work-proof-7*)))
      :in-theory (union-theories '((:e s260-product-work-formula) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory))))))
(defthmd s260-product-mode-selects-issue-and-store
 (implies (member-equal op '(5 6 7)) (equal (svex-eval (s260-product-work-formula op) env) -1))
 :hints (("Goal" :use (s260-product-work-proof-5 s260-product-work-proof-6 s260-product-work-proof-7)
   :in-theory (union-theories '(member-equal endp atom (:e endp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-age-decoder-makes-one-bit
 (implies (and (unsigned-byte-p 3 age) (member-equal k '(2 7)))
   (equal (4vec-concat 1 (4vec-== age k) 0) (if (equal age k) 1 0)))
 :hints (("Goal" :use (s260-copy-eight-ages) :cases ((equal k 2) (equal k 7))
    :in-theory (union-theories '(member-equal endp atom (:e consp) (:e car) (:e cdr) (:e 4vec-==) (:e 4vec-concat) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-sampled-product-observables
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
  (implies (bitp rx)
    (and (equal (svexlist-eval (s260-copy-observables *s260-product-mode-pins* nil) lo) (list (s260-core-pin "live" pre) (s260-core-pin "op" pre)))
         (equal (svexlist-eval (s260-copy-observables *s260-product-work-pins* nil) lo) (list (s260-core-pin "issue" pre) (s260-core-pin "multiply" pre) (s260-core-pin "store" pre)))
         (equal (svex-eval (car (s260-copy-observables '(("core" . "age")) nil)) lo) (s260-core-pin "age" pre)))))
 :hints (("Goal" :use ((:instance s260-edge-contact-exprs-denote (low *s260-product-mode-pins*) (high nil))
         (:instance s260-edge-contact-exprs-denote (low *s260-product-work-pins*) (high nil))
         (:instance s260-edge-contact-exprs-denote (low '(("core" . "age"))) (high nil)))
    :in-theory (union-theories '(s260-copy-observables s260-core-pin s260-port-values s260-pin (:e s260-instrumented-ports) (:e s260-projected-paths-known-p)
         (:e s260-edge-contact-exprs) (:e s260-machine) (:e car) (:e cdr) svexlist-eval binary-append endp atom (:e consp) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-two-product-age-expressions
 (implies (and (unsigned-byte-p 3 age) (equal (svex-eval expr env) age))
  (equal (svexlist-eval (list (s260-product-age-test expr 2) 1 (s260-product-age-test expr 7)) env)
         (list (if (equal age 2) 1 0) 1 (if (equal age 7) 1 0))))
 :hints (("Goal" :in-theory (e/d (s260-product-age-test svexlist-eval svex-apply s260-age-decoder-makes-one-bit)
    (svex-eval 4vec-== 4vec-concat)))))
(defthmd s260-product-expected-work-denotes
 (b* ((lo (s260-driving-env prior 0 1 rx fixed)) ((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-core-pin "age" pre) age))
     (equal (svexlist-eval (s260-product-work-rhs) lo) (list (if (equal age 2) 1 0) 1 (if (equal age 7) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-product-observables
     (:instance s260-two-product-age-expressions (env (s260-driving-env prior 0 1 rx fixed)) (expr (car (s260-copy-observables '(("core" . "age")) nil)))))
  :in-theory (union-theories '(s260-product-work-rhs) (theory 'minimal-theory)))))
(defthmd s260-live-multiplier-decides-issue-and-store
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (member-equal op '(5 6 7)) (equal (s260-core-pin "live" pre) 1)
                (equal (s260-core-pin "op" pre) op) (equal (s260-core-pin "age" pre) age))
    (and (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0)) (equal (s260-core-pin "multiply" pre) 1) (equal (s260-core-pin "store" pre) (if (equal age 7) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-product-observables s260-product-expected-work-denotes
       (:instance s260-product-mode-selects-issue-and-store (env (s260-driving-env prior 0 1 rx fixed)))
       (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables *s260-product-mode-pins* nil)) (words (list 1 op))
              (xs (s260-copy-observables *s260-product-work-pins* nil)) (ys (s260-product-work-rhs)) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-product-work-formula svex-rewrite-top-correct integer-listp member-equal (:e integerp) (:e consp) (:e car) (:e cdr) (:e equal)
              cons-equal endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

; This is the slot-entry interface. The cursor and lane select are read from
; the RTL every edge. Only the issue edge has operand-value premises.
(defund s260-product-cursor-on-pin (p prior fixed age op trained a b c)
 (b* (((mv & pre &) (s260-instrumented-rise prior p fixed)))
   (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
        (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "op" pre) op) (equal (s260-core-pin "age" pre) age)
        (equal (s260-core-pin "use_w10" pre) trained)
        (implies (equal age 2) (s260-product-operands pre op a b c)))))
(defthmd s260-product-work-on-pin-with-age
 (b* (((mv & pre &) (s260-instrumented-rise prior p fixed)))
  (implies (and (unsigned-byte-p 3 age) (member-equal op '(5 6 7)) (s260-product-cursor-on-pin p prior fixed age op trained a b c))
    (and (s260-product-attempt-p p prior fixed age op trained a b c)
         (equal (s260-core-pin "store" pre) (if (equal age 7) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-pin-is-a-pair (:instance s260-live-multiplier-decides-issue-and-store (rx (cadr p))))
     :in-theory (union-theories '(s260-product-cursor-on-pin s260-product-attempt-p s260-product-control (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))
(defun s260-live-product-slot (pins prior fixed age op trained a b c)
 (if (endp pins) t
   (b* ((p (car pins)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
    (and (s260-product-cursor-on-pin p prior fixed age op trained a b c)
         (s260-live-product-slot (cdr pins) next fixed (1+ (nfix age)) op trained a b c)))))
; Collect the actual result bus on every asserted store strobe. Include an
; explicit marker for an unknown enable so such edges cannot pass silently.
(defun s260-enabled-result-words (pins prior fixed)
 (if (endp pins) nil
   (b* (((mv next pre &) (s260-instrumented-rise prior (car pins) fixed)) (tail (s260-enabled-result-words (cdr pins) next fixed)))
     (case (s260-core-pin "store" pre)
       (1 (cons (s260-core-pin "result" pre) tail)) (0 tail) (otherwise (cons :unknown-store-enable tail))))))
(defthmd s260-live-product-writes-on-its-last-clock
 (implies (and (natp age) (<= (+ age (len pins)) 8) (member-equal op '(5 6 7)) (s260-live-product-slot pins prior fixed age op trained a b c))
   (and (s260-measured-product-slot-p pins prior fixed age op trained a b c)
        (equal (s260-enabled-result-words pins prior fixed) (s260-product-store-buses pins prior fixed age))))
 :hints (("Goal" :induct (s260-product-slot-induct pins prior fixed age) :in-theory (union-theories '(s260-product-slot-induct endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-product-work-on-pin-with-age (p (car pins))) (:instance s260-product-prefix-bounds (k (len (cdr pins)))))
     :expand ((len pins) (:free (phase) (s260-live-product-slot pins prior fixed phase op trained a b c)) (:free (phase) (s260-measured-product-slot-p pins prior fixed phase op trained a b c))
          (s260-enabled-result-words pins prior fixed) (:free (phase) (s260-product-store-buses pins prior fixed phase)))
     :in-theory (union-theories '(nfix natp (:type-prescription len) (:e equal) (:e eql) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((s260-measured-product-slot-p pins prior fixed age op trained a b c) (s260-enabled-result-words pins prior fixed) (s260-product-store-buses pins prior fixed age))
     :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
(defthmd s260-enabled-product-prefix-has-reference-words
 (implies (and (<= (len pins) 8) (s260-product-legal op trained a b c) (s260-live-product-slot pins prior fixed 0 op trained a b c))
    (equal (s260-enabled-result-words pins prior fixed) (if (equal (len pins) 8) (list (loghead 64 (s260-product-exact-value op a b c))) nil)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-active-product-domain-controls
        (:instance s260-live-product-writes-on-its-last-clock (age 0)) (:instance s260-product-slot-original-result (age 0))
        (:instance s260-product-tail-is-empty (xs pins)))
    :in-theory (union-theories '(s260-product-stage-before-issue-and-after-store (:e equal) (:e natp) unicity-of-0 fix (:type-prescription len)
        endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-sole-product-word-is-the-signed-value
 (implies (and (equal out (list (loghead 64 value))) (signed-byte-p 64 value))
    (equal (logext 64 (car out)) value))
 :hints (("Goal" :in-theory (enable s260-product-bits-interpret-the-signed-operand))))
(defthm stories260k-rtl-each-live-product-slot-enables-exactly-one-writeback-of-the-computed-reference-word
 (b* ((out (s260-enabled-result-words pins prior fixed)) (answer (s260-product-exact-value op a b c)))
  (implies (and (<= (len pins) 8) (s260-product-legal op trained a b c) (s260-live-product-slot pins prior fixed 0 op trained a b c))
    (and (equal out (if (equal (len pins) 8) (list (loghead 64 answer)) nil))
         (implies (and (equal (len pins) 8) (signed-byte-p 64 answer)) (equal (logext 64 (car out)) answer)))))
 :hints (("Goal" :cases ((equal (len pins) 8)) :use (s260-enabled-product-prefix-has-reference-words
      (:instance s260-sole-product-word-is-the-signed-value (out (s260-enabled-result-words pins prior fixed)) (value (s260-product-exact-value op a b c))))
   :in-theory (theory 'minimal-theory))) :rule-classes nil)
