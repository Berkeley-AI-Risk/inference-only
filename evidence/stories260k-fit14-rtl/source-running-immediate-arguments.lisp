(in-package "SV")

(include-book "source-stored-operand-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-immediate-argument-position-p (pc index)
 (b* ((args (cddr (s260-address-instruction pc))) (arg (nth index args)))
  (and (natp index) (< index 4) (< index (len args)) (or (integerp arg) (eq arg 'acl2::i)))))
(defthmd s260-operand-environment-contains-the-real-loop-index
 (equal (svex-env-lookup "ii" (s260-operand-pin-env sample)) (s260-core-pin "ii" sample))
 :hints (("Goal" :in-theory (enable s260-operand-pin-env s260-operand-sources s260-core-pin s260-pin s260-operand-paths
                   s260-child-paths s260-port-values svex-env-lookup))))
(defthmd s260-ten-bit-loop-index-on-the-argument-bus
 (implies (unsigned-byte-p 10 i) (equal (4vec-sign-ext 11 (4vec-concat 10 i 0)) i))
 :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 2vec-p signed-byte-p) (logext)))))
(defthmd s260-immediate-argument-term-denotes
 (implies (and (or (integerp arg) (eq arg 'acl2::i)) (unsigned-byte-p 10 (s260-core-pin "ii" sample)))
   (equal (svex-eval (s14-operand-expression arg) (s260-operand-pin-env sample))
          (if (integerp arg) (loghead 64 arg) (s260-core-pin "ii" sample))))
 :hints (("Goal" :cases ((integerp arg))
  :in-theory (e/d (s14-operand-expression svex-eval svex-apply svexlist-eval s260-literal-word-evaluates s260-string-wire-denotes
            s260-operand-environment-contains-the-real-loop-index s260-ten-bit-loop-index-on-the-argument-bus)
      (s260-operand-pin-env svex-env-lookup s260-core-pin 4vec-sign-ext 4vec-concat loghead unsigned-byte-p)))))
(defthmd s260-immediate-argument-is-connected-to-its-selected-physical-bus
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))) (pc (s260-core-pin "pc" pre)) (i (s260-core-pin "ii" pre))
      (arg (s260-source-operand-template pc index)))
  (implies (and (bitp rx) (natp pc) (< pc 104) (unsigned-byte-p 10 i) (s260-immediate-argument-position-p pc index))
     (equal (nth index (s260-port-values (s260-operand-outputs) pre)) (if (integerp arg) (loghead 64 arg) i))))
 :hints (("Goal" :do-not '(preprocess) :use
    ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx)))
     (:instance s260-one-position-in-the-decoded-argument-buses (n 4) (args (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))) (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
     (:instance s260-immediate-argument-term-denotes (arg (nth index (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))) (sample (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(s260-address-instruction s260-immediate-argument-position-p s260-source-operand-template
             s260-core-pin s260-pin s260-bit-pins-are-four-state (:e natp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-literal-or-index-in-the-reference-argument-list
 (let ((arg (nth index args)))
  (implies (and (natp index) (< index (len args)) (atom arg))
   (equal (nth index (acl2::tp-args args env ram rom tape)) (list :immediate (acl2::tp-index arg env)))))
 :hints (("Goal" :induct (nth index args) :in-theory (e/d (acl2::tp-args nth len)
       (acl2::tp-read acl2::tp-address acl2::tp-index)))))
(defthmd s260-reference-transaction-keeps-its-literal-or-index-operand
 (b* ((args (cddr ins)) (tx (acl2::tp-transaction (list ins env) ram rom tape)) (arg (nth index args)))
  (implies (and (natp index) (< index (len args)) (atom arg))
    (equal (nth index (cadr tx)) (list :immediate (acl2::tp-index arg env)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-literal-or-index-in-the-reference-argument-list (args (cddr ins))))
   :in-theory (union-theories '(s260-same-position-in-an-extended-argument-list s260-operand-list-keeps-length acl2::tp-transaction
      eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-immediate-value-from-the-loop-coordinate
 (implies (and (natp i) (or (integerp arg) (eq arg 'acl2::i)))
    (equal (acl2::tp-index arg (s260-reference-index-env i j k ell pos)) (if (integerp arg) arg i)))
 :hints (("Goal" :in-theory (enable acl2::tp-index acl2::tp-get s260-reference-index-env))))
(defthmd s260-live-counter-fields-for-immediate-arguments
 (b* ((q (s260-saved-cursor prior fixed)) (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s14-progress-domain q))
   (and (equal (s260-core-pin "pc" pre) (nth 2 q)) (equal (s260-core-pin "ii" pre) (nth 4 q))
        (unsigned-byte-p 10 (nth 4 q)) (natp (nth 2 q)) (< (nth 2 q) 104))))
 :hints (("Goal" :use (s260-running-pre-pins-identify-their-program-point
          (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
          (:instance s260-saved-cursor-identifies-index (snap (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (:instance s260-carry-source-cursor (pins (list 1 rx))))
   :in-theory (union-theories '(s14-progress-domain s260-progress-vector-fields (:e 4vec-p) s260-bit-pins-are-four-state
       car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-an-immediate-value-carries-its-exact-64-bit-encoding
 (implies (unsigned-byte-p 10 i) (and (natp i) (equal (loghead 64 i) i)))
 :hints (("Goal" :in-theory (disable loghead))))
(defthm stories260k-rtl-each-literal-and-loop-index-argument-is-the-encoded-reference-operand-on-its-own-bus
 (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q)) (p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed)))
      (tx (acl2::m5d-inflight rom s)) (pair (nth index (cadr tx))) (bus (nth index (s260-port-values (s260-operand-outputs) pre))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-immediate-argument-position-p pc index))
    (and (equal (car pair) :immediate) (equal bus (loghead 64 (cadr pair))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-live-counter-fields-for-immediate-arguments
     s260-immediate-argument-is-connected-to-its-selected-physical-bus
     stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
     (:instance s260-an-immediate-value-carries-its-exact-64-bit-encoding (i (nth 4 (s260-saved-cursor prior fixed))))
     (:instance s260-reference-transaction-keeps-its-literal-or-index-operand (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))
          (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed)) (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed)) (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed)))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
   :in-theory (union-theories '(s260-immediate-argument-position-p s260-source-operand-template
    s260-site-transaction-for-cursor s260-model-transaction-at-source-site s260-core-matches-running-model s260-immediate-value-from-the-loop-coordinate
      atom (:e consp) eq eql car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
