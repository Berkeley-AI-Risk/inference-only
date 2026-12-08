(in-package "SV")

(include-book "source-copy-slot" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-serial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-rom-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

; PC 1 executes 64 eight-clock embedding slots. Work from the actual pre/post
; contacts, including the select input and old data on clocks without a write.
(defconst *s260-embed-inputs* '(("core" . "token_q") ("core" . "token_operand") ("core" . "ii") ("core" . "weight_q") ("core" . "simple_value")))
(defconst *s260-embed-uses* '(("core" . "token_fetch") ("core" . "weight_read") ("core" . "issue") ("core" . "store") ("core" . "x_re") ("core" . "x_we") ("core" . "x_wa")
                             ("core" . "arg0") ("core" . "arg1") ("core" . "result")))
(defconst *s260-embed-updates* '(("core" . "token_q") ("core" . "token_operand") ("core" . "simple_value")))
(defund s260-embed-sign-extend (expr) (svex-call 'concat (list 64 (svex-call 'signx (list 10 expr)) 0)))
(defund s260-embed-expected-wires (age inputs)
 (b* (((list token operand i coeff result) inputs))
   (list (if (eql age 0) 1 0) (if (eql age 1) 1 0) (if (eql age 2) 1 0) (if (eql age 7) 1 0)
        0 (if (eql age 7) 1 0) (svex-call 'concat (list 6 i 0))
        (s260-embed-sign-extend operand) i result token (if (eql age 0) token operand)
        (if (eql age 2) (s260-embed-sign-extend coeff) result))))
(defund s260-embed-transfer-formula (age)
 (svex-rewrite-top (s260-transfer-claim (s260-copy-observables *s260-copy-control-ports* nil) (list 1 0 1 age 0)
        (s260-copy-observables *s260-embed-uses* *s260-embed-updates*) (s260-embed-expected-wires age (s260-copy-observables *s260-embed-inputs* nil)))))
; Each slot age has a separately generated and ACL2-checked LRAT certificate.
(defun s260-embed-age-events (n)
 (if (zp n) nil
   (b* ((i (1- n)) (cert (acl2::packn-pos (list '*s260-embed-proof- i '*) 's260-embed-age-events))
        (thm (acl2::packn-pos (list 's260-embed-age- i '-evaluates) 's260-embed-age-events)))
     (list* `(local (make-event (s260-lrat-equality-event ',cert (s260-embed-transfer-formula ,i) -1)))
            `(local (defthmd ,thm (equal (svex-eval (s260-embed-transfer-formula ,i) env) -1)
               :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-embed-transfer-formula ,i)) (b -1) (proof ,cert)))
                   :in-theory (union-theories '((:e s260-embed-transfer-formula) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp))
                                (theory 'minimal-theory))))))
             (s260-embed-age-events i)))))
(make-event (cons 'progn (s260-embed-age-events 8)))
(defthmd s260-embed-equality-under-its-age
 (implies (unsigned-byte-p 3 age) (equal (svex-eval (s260-embed-transfer-formula age) env) -1))
 :hints (("Goal" :use (s260-copy-eight-ages s260-embed-age-0-evaluates s260-embed-age-1-evaluates s260-embed-age-2-evaluates s260-embed-age-3-evaluates s260-embed-age-4-evaluates s260-embed-age-5-evaluates s260-embed-age-6-evaluates s260-embed-age-7-evaluates) :in-theory (theory 'minimal-theory))))

(defund s260-embed-bus (x) (4vec-concat 64 (4vec-sign-ext 10 x) 0))
(defund s260-embed-values (age inputs)
 (b* (((list token operand i coeff result) inputs))
   (list (if (eql age 0) 1 0) (if (eql age 1) 1 0) (if (eql age 2) 1 0) (if (eql age 7) 1 0)
        0 (if (eql age 7) 1 0) (4vec-concat 6 i 0) (s260-embed-bus operand) i result token
        (if (eql age 0) token operand) (if (eql age 2) (s260-embed-bus coeff) result))))
(defthmd s260-embed-expected-wires-denote
 (implies (equal (len xs) 5)
   (equal (svexlist-eval (s260-embed-expected-wires age xs) env) (s260-embed-values age (svexlist-eval xs env))))
 :hints (("Goal" :cases ((eql age 0) (eql age 1) (eql age 2) (eql age 7))
   :expand ((len xs) (svexlist-eval xs env) (len (cdr xs)) (svexlist-eval (cdr xs) env) (len (cdr (cdr xs))) (svexlist-eval (cdr (cdr xs)) env) (len (cdr (cdr (cdr xs)))) (svexlist-eval (cdr (cdr (cdr xs))) env) (len (cdr (cdr (cdr (cdr xs))))) (svexlist-eval (cdr (cdr (cdr (cdr xs)))) env))
   :in-theory (e/d (s260-embed-sign-extend s260-embed-bus s260-embed-expected-wires s260-embed-values svex-apply svexlist-eval)
                    (svex-eval 4vec-concat 4vec-sign-ext)) :do-not-induct t)))
(defthmd s260-embed-contacts-checked
 (and (s260-projected-paths-known-p *s260-copy-control-ports* (s260-instrumented-ports))
   (s260-projected-paths-known-p *s260-embed-inputs* (s260-instrumented-ports))
   (s260-projected-paths-known-p *s260-embed-uses* (s260-instrumented-ports))
   (s260-projected-paths-known-p *s260-embed-updates* (s260-instrumented-ports)) (s260-projected-paths-known-p nil (s260-instrumented-ports))
      (equal (len (s260-copy-observables *s260-embed-inputs* nil)) 5))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e len) (:e s260-copy-observables)) (theory 'minimal-theory)))))
(defthmd s260-embed-sampled-contacts
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
  (implies (bitp rx) (and
    (equal (svexlist-eval (s260-copy-observables *s260-embed-inputs* nil) lo) (s260-port-values *s260-embed-inputs* pre))
    (equal (svexlist-eval (s260-copy-observables *s260-embed-uses* *s260-embed-updates*) lo)
        (append (s260-port-values *s260-embed-uses* pre) (s260-port-values *s260-embed-updates* post))))))
 :hints (("Goal" :use (s260-embed-contacts-checked (:instance s260-edge-contact-exprs-denote (low *s260-embed-inputs*) (high nil))
         (:instance s260-edge-contact-exprs-denote (low *s260-embed-uses*) (high *s260-embed-updates*)))
       :in-theory (union-theories '(s260-copy-observables s260-port-values binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embed-guard-words (implies (unsigned-byte-p 3 age) (integer-listp (list 1 0 1 age 0))))
(defthm stories260k-rtl-embedding-slots-select-the-token-index-and-trained-weight-at-their-issue-and-store-clocks
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)))
    (equal (append (s260-port-values *s260-embed-uses* pre) (s260-port-values *s260-embed-updates* post))
           (s260-embed-values age (s260-port-values *s260-embed-inputs* pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embed-contacts-checked s260-embed-sampled-contacts s260-copy-contact-exprs-aligned s260-embed-guard-words
       (:instance s260-embed-equality-under-its-age (env (s260-driving-env prior 0 1 rx fixed)))
       (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables *s260-copy-control-ports* nil)) (words (list 1 0 1 age 0))
            (xs (s260-copy-observables *s260-embed-uses* *s260-embed-updates*))
            (ys (s260-embed-expected-wires age (s260-copy-observables *s260-embed-inputs* nil))) (env (s260-driving-env prior 0 1 rx fixed))))
     :in-theory (union-theories '(s260-embed-transfer-formula svex-rewrite-top-correct s260-embed-expected-wires-denote) (theory 'minimal-theory)))) :rule-classes nil)

; Prove the weight address with token and coordinate symbolic. The numeric
; corollary below restricts them to the trained 512 by 64 embedding table.
(defconst *s260-embed-address-inputs* '(("core" . "token_operand") ("core" . "ii")))
(defund s260-embed-addr-expression (token i)
 (svex-call 'concat (list 18 (svex-call '+ (list (svex-call 'concat (list 6 0 token)) i)) 0)))
(defund s260-embed-addr-form ()
 (let ((inputs (s260-copy-observables *s260-embed-address-inputs* nil)))
  (svex-rewrite-top (s260-transfer-claim (s260-copy-observables '(("core" . "pc")) nil) '(1)
     (s260-copy-observables '(("core" . "weight_addr")) nil) (list (s260-embed-addr-expression (car inputs) (cadr inputs)))))))
(local (make-event (s260-lrat-equality-event '*s260-embed-addr-proof* (s260-embed-addr-form) -1)))
(defthmd s260-embed-address-checked
 (equal (svex-eval (s260-embed-addr-form) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-embed-addr-form)) (b -1) (proof *s260-embed-addr-proof*)))
    :in-theory (union-theories '((:e s260-embed-addr-form) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory)))))
(defthmd s260-embed-address-denotes
 (equal (svex-eval (s260-embed-addr-expression token i) env) (4vec-concat 18 (4vec-plus (4vec-concat 6 0 (svex-eval token env)) (svex-eval i env)) 0))
 :hints (("Goal" :in-theory (e/d (s260-embed-addr-expression svex-apply) (svex-eval svexlist-eval 4vec-plus 4vec-concat)))))
(defthmd s260-embed-address-on-numbers
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
    (equal (4vec-concat 18 (4vec-plus (4vec-concat 6 0 token) i) 0) (+ (* 64 token) i)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-plus 4vec->upper 4vec->lower 4vec 2vec 2vec->val 2vec-p
       unsigned-byte-p integer-range-p logapp ash))))

(defthmd s260-embed-address-paths-checked
 (and (s260-projected-paths-known-p '(("core" . "pc")) (s260-instrumented-ports))
      (s260-projected-paths-known-p '(("core" . "weight_addr")) (s260-instrumented-ports))
      (s260-projected-paths-known-p *s260-embed-address-inputs* (s260-instrumented-ports))
      (s260-projected-paths-known-p nil (s260-instrumented-ports)) (equal (len (s260-copy-observables *s260-embed-address-inputs* nil)) 2))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e s260-copy-observables) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-embed-address-samples
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (lo (s260-driving-env prior 0 1 rx fixed)))
   (implies (bitp rx)
     (and (equal (svexlist-eval (s260-copy-observables *s260-embed-address-inputs* nil) lo) (list (s260-core-pin "token_operand" pre) (s260-core-pin "ii" pre)))
          (equal (svexlist-eval (s260-copy-observables '(("core" . "pc")) nil) lo) (list (s260-core-pin "pc" pre)))
          (equal (svexlist-eval (s260-copy-observables '(("core" . "weight_addr")) nil) lo) (list (s260-core-pin "weight_addr" pre))))))
 :hints (("Goal" :use (s260-embed-address-paths-checked
     (:instance s260-edge-contact-exprs-denote (low *s260-embed-address-inputs*) (high nil))
     (:instance s260-edge-contact-exprs-denote (low '(("core" . "pc"))) (high nil))
     (:instance s260-edge-contact-exprs-denote (low '(("core" . "weight_addr"))) (high nil)))
    :in-theory (union-theories '(s260-copy-observables s260-core-pin s260-port-values s260-pin binary-append endp atom (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-two-wire-operands-denote
 (implies (and (equal (len xs) 2) (equal (svexlist-eval xs env) (list a b)))
   (and (equal (svex-eval (car xs) env) a) (equal (svex-eval (cadr xs) env) b)))
 :hints (("Goal" :expand ((len xs) (len (cdr xs)) (svexlist-eval xs env) (svexlist-eval (cdr xs) env))
   :in-theory (e/d (cons-equal) (svex-eval svexlist-eval len)))))
(defthmd s260-physical-embedding-address
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (token (s260-core-pin "token_operand" pre)) (i (s260-core-pin "ii" pre)))
  (implies (and (bitp rx) (equal (s260-core-pin "pc" pre) 1) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
    (equal (s260-core-pin "weight_addr" pre) (+ (* 64 token) i))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embed-address-paths-checked s260-embed-address-samples
       (:instance s260-embed-address-checked (env (s260-driving-env prior 0 1 rx fixed)))
       (:instance s260-two-wire-operands-denote (xs (s260-copy-observables *s260-embed-address-inputs* nil)) (env (s260-driving-env prior 0 1 rx fixed)) (a (s260-core-pin "token_operand" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "ii" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
       (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables '(("core" . "pc")) nil)) (words '(1))
            (xs (s260-copy-observables '(("core" . "weight_addr")) nil)) (ys (list (s260-embed-addr-expression (car (s260-copy-observables *s260-embed-address-inputs* nil)) (cadr (s260-copy-observables *s260-embed-address-inputs* nil))))) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-embed-addr-form svex-rewrite-top-correct s260-embed-address-denotes s260-embed-address-on-numbers
       svexlist-eval (:e integer-listp) endp atom (:e consp) (:e car) (:e cdr) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

; The independent model selects the trained coefficient by its logical tuple.
(defund s260-embedding-coefficient (token i)
 (acl2::tp-read (list :rom :emb 0 token i) nil (s260-trained-tensors) nil))
(defthmd s260-embedding-index-bounds
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
       (and (natp (+ (* 64 token) i)) (< (+ (* 64 token) i) 32768) (< (+ (* 64 token) i) 260032)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))))
(defthmd s260-first-embedding-addresses
 (implies (and (natp a) (< a 32768))
   (equal (s260-address-from-pins :weights a)
          (list :rom :emb (floor a 32768) (mod (floor a 64) 512) (mod a 64))))
 :hints (("Goal" :expand ((s260-probe-weight-address a *s14-table-geometry*))
  :in-theory (union-theories '(s260-address-from-pins nfix natp max (:e nfix) (:e binary-*) (:e max) (:e <) (:e eql) (:e eq)
    (:e endp) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-embedding-coordinate-division
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
   (and (equal (floor (+ (* 64 token) i) 32768) 0) (equal (mod (floor (+ (* 64 token) i) 64) 512) token) (equal (mod (+ (* 64 token) i) 64) i)))
 :rule-classes nil)
(defthmd s260-embedding-rom-word
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
   (and (equal (nth (+ (* 64 token) i) (s260-trained-rom-words :weights)) (s260-embedding-coefficient token i))
        (signed-byte-p 10 (s260-embedding-coefficient token i))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embedding-index-bounds s260-embedding-coordinate-division
      (:instance s260-first-embedding-addresses (a (+ (* 64 token) i)))
      (:instance s260-weight-image-at-logical-address (a (+ (* 64 token) i)))
      (:instance s260-all-rom-observer-addresses-select-the-model (bank :weights) (i (+ (* 64 token) i))))
   :in-theory (union-theories '(s260-embedding-coefficient s260-model-at-bus-address (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-embedding-rom-after-a-read
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
 (implies (and (bitp rx) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i) (equal (s260-core-pin "pc" pre) 1)
        (equal (s260-core-pin "token_operand" pre) token) (equal (s260-core-pin "ii" pre) i) (equal (s260-core-pin "weight_read" pre) 1))
     (equal (s260-core-pin "weight_q" post) (loghead 10 (s260-embedding-coefficient token i)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embedding-index-bounds s260-embedding-rom-word
      (:instance s260-physical-embedding-address (fixed (s260-source-configuration)))
      (:instance stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address (pins (list 1 rx))))
   :in-theory (union-theories '(s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-configured-weight-holds
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
  (implies (and (bitp rx) (equal (s260-core-pin "weight_read" pre) 0))
     (equal (s260-core-pin "weight_q" post) (4vec-zero-ext 10 (s260-core-pin "weight_q" pre)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address (pins (list 1 rx))))
  :in-theory (union-theories '(s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embed-register-carry-checked
 (let ((table (s260-instrumented-ports)))
  (and (s260-high-regs-preserved-p *s260-embed-inputs* table (car (s260-machine))) (s260-low-regs-ignore-rx-p *s260-embed-inputs* table)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-machine) (:e car) (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)) (theory 'minimal-theory)))))
(defund s260-embed-registers (prior fixed)
 (s260-port-values *s260-embed-inputs* (svex-alist-eval (s260-instrumented-ports) (s260-driving-env prior 0 1 1 fixed))))
(defthmd s260-embed-registers-on-each-rise
 (b* (((mv next pre post) (s260-instrumented-rise prior pins fixed)))
  (and (equal (s260-embed-registers next fixed) (s260-port-values *s260-embed-inputs* post))
       (implies (equal (car pins) 1) (equal (s260-port-values *s260-embed-inputs* pre) (s260-embed-registers prior fixed)))))
 :hints (("Goal" :use (s260-embed-register-carry-checked
     (:instance s260-register-carry-denotes (paths *s260-embed-inputs*) (table (s260-instrumented-ports)) (next (car (s260-machine))) (rx (cadr pins)) (rst (car pins))
              (before (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
     (:instance s260-registers-ignore-serial-denotes (paths *s260-embed-inputs*) (table (s260-instrumented-ports)) (before prior) (rx (cadr pins))))
   :in-theory (union-theories '(s260-embed-registers s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embed-port-groups
 (and (equal (s260-port-values *s260-embed-inputs* sample) (list (s260-core-pin "token_q" sample) (s260-core-pin "token_operand" sample) (s260-core-pin "ii" sample) (s260-core-pin "weight_q" sample) (s260-core-pin "simple_value" sample)))
      (equal (s260-port-values *s260-embed-uses* sample) (list (s260-core-pin "token_fetch" sample) (s260-core-pin "weight_read" sample) (s260-core-pin "issue" sample) (s260-core-pin "store" sample) (s260-core-pin "x_re" sample) (s260-core-pin "x_we" sample) (s260-core-pin "x_wa" sample) (s260-core-pin "arg0" sample) (s260-core-pin "arg1" sample) (s260-core-pin "result" sample)))
      (equal (s260-port-values *s260-embed-updates* sample) (list (s260-core-pin "token_q" sample) (s260-core-pin "token_operand" sample) (s260-core-pin "simple_value" sample)))
      (equal (s260-port-values (s260-array-port-paths "x") sample) (list (s260-core-pin "x_q" sample) (s260-core-pin "x_re" sample) (s260-core-pin "x_ra" sample) (s260-core-pin "x_we" sample) (s260-core-pin "x_wa" sample) (s260-core-pin "result" sample))))
 :hints (("Goal" :in-theory (enable s260-core-pin s260-pin s260-port-values s260-array-port-paths s260-child-paths))))
(defund s260-x-word (probe prior)
 (s260-memory-word 16 64 probe (svex-env-lookup (s260-array-memory-key "x") prior)))
(defthmd s260-embedding-x-write
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx)) ((mv next pre &) (s260-instrumented-rise prior p fixed)) (we (s260-core-pin "x_we" pre)) (wa (s260-core-pin "x_wa" pre)))
  (implies (and (unsigned-byte-p 6 probe) (bitp we) (equal (s260-core-pin "x_re" pre) 0) (implies (eql we 1) (unsigned-byte-p 6 wa)))
      (equal (s260-x-word probe next)
        (if (and (eql we 1) (equal probe wa)) (4vec-zero-ext 16 (s260-core-pin "result" pre)) (s260-x-word probe prior)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-scratch-reads-the-old-word-and-writes-only-the-selected-word
      (row '("x" 16 64 6)) (pins (list 1 rx)) (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-x-word s260-embed-port-groups s260-same-service-state s260-same-command-contact
      (:e s260-original-name-p) s260-core-pin unsigned-byte-p integer-range-p natp (:e expt) (:e member-equal) (:e bitp)
      (:e equal) (:e eql) eql (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embed-five-fields
  (implies (equal x (list a b c d e))
      (and (equal (nth 0 x) a) (equal (nth 1 x) b) (equal (nth 2 x) c) (equal (nth 3 x) d) (equal (nth 4 x) e)))
  :hints (("Goal" :in-theory (enable nth))))
(defthmd s260-embed-register-fields
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (old (s260-embed-registers prior fixed)) (new (s260-embed-registers next fixed)))
    (and (equal (nth 0 old) (s260-core-pin "token_q" pre))
         (equal (nth 1 old) (s260-core-pin "token_operand" pre))
         (equal (nth 2 old) (s260-core-pin "ii" pre))
         (equal (nth 3 old) (s260-core-pin "weight_q" pre))
         (equal (nth 4 old) (s260-core-pin "simple_value" pre))
         (equal (nth 0 new) (s260-core-pin "token_q" post))
         (equal (nth 1 new) (s260-core-pin "token_operand" post))
         (equal (nth 2 new) (s260-core-pin "ii" post))
         (equal (nth 3 new) (s260-core-pin "weight_q" post))
         (equal (nth 4 new) (s260-core-pin "simple_value" post))))
 :hints (("Goal" :use ((:instance s260-embed-registers-on-each-rise (pins (list 1 rx)))
   (:instance s260-embed-five-fields (x (s260-embed-registers prior fixed)) (a (s260-core-pin "token_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "token_operand" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "ii" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (d (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (e (s260-core-pin "simple_value" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   (:instance s260-embed-five-fields (x (s260-embed-registers (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed)) (a (s260-core-pin "token_q" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "token_operand" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (c (s260-core-pin "ii" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (d (s260-core-pin "weight_q" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))) (e (s260-core-pin "simple_value" (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '(s260-embed-port-groups car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-gates-and-registers
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)))
    (and (equal (s260-core-pin "weight_read" pre) (if (eql age 1) 1 0)) (equal (s260-core-pin "x_re" pre) 0)
         (equal (s260-core-pin "x_we" pre) (if (eql age 7) 1 0)) (equal (s260-core-pin "x_wa" pre) (4vec-concat 6 (s260-core-pin "ii" pre) 0))
         (equal (s260-core-pin "result" pre) (s260-core-pin "simple_value" pre))
         (equal (s260-core-pin "token_q" post) (s260-core-pin "token_q" pre))
         (equal (s260-core-pin "token_operand" post) (if (eql age 0) (s260-core-pin "token_q" pre) (s260-core-pin "token_operand" pre)))
         (equal (s260-core-pin "simple_value" post) (if (eql age 2) (s260-embed-bus (s260-core-pin "weight_q" pre)) (s260-core-pin "simple_value" pre))))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-embedding-slots-select-the-token-index-and-trained-weight-at-their-issue-and-store-clocks)
      :in-theory (union-theories '(s260-embed-port-groups s260-embed-values binary-append cons-equal endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm s260-embedding-numeric-widths
 (and (implies (unsigned-byte-p 6 i) (equal (4vec-concat 6 i 0) i))
      (implies (signed-byte-p 10 w) (and (equal (4vec-zero-ext 10 (loghead 10 w)) (loghead 10 w))
              (equal (s260-embed-bus (loghead 10 w)) (loghead 64 w)) (equal (4vec-zero-ext 16 (loghead 64 w)) (loghead 16 w)))))
 :hints (("Goal" :in-theory (enable s260-embed-bus 4vec-zero-ext 4vec-sign-ext 4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))) :rule-classes nil)
; Track one arbitrary scratch address. Delay its numerical obligation until
; its slot has fetched the token and read the weight from the configured image.
(defund s260-embed-stage (age regs token i probe)
 (let ((w (s260-embedding-coefficient token i)))
   (and (equal (nth 0 regs) token)
     (implies (equal i probe)
       (and (implies (< 0 age) (equal (nth 1 regs) token))
            (implies (< 1 age) (equal (nth 3 regs) (loghead 10 w)))
            (implies (< 2 age) (equal (nth 4 regs) (loghead 64 w))))))))
(defthmd s260-embedding-sampled-words
 (b* ((fixed (s260-source-configuration)) ((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)) (w (s260-embedding-coefficient token i)))
  (implies (s260-embed-stage age (s260-embed-registers prior fixed) token i probe)
    (and (equal (s260-core-pin "token_q" pre) token)
        (implies (and (equal i probe) (< 0 age)) (equal (s260-core-pin "token_operand" pre) token))
        (implies (and (equal i probe) (< 1 age)) (equal (s260-core-pin "weight_q" pre) (loghead 10 w)))
        (implies (and (equal i probe) (< 2 age)) (equal (s260-core-pin "simple_value" pre) (loghead 64 w))))))
 :hints (("Goal" :use ((:instance s260-embed-register-fields (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-embed-stage) (theory 'minimal-theory)))))

(defthmd s260-embedding-coefficient-and-store-words
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
   (b* ((w (s260-embedding-coefficient token i)))
    (and (equal (4vec-concat 6 i 0) i) (equal (4vec-zero-ext 10 (loghead 10 w)) (loghead 10 w))
         (equal (s260-embed-bus (loghead 10 w)) (loghead 64 w)) (equal (4vec-zero-ext 16 (loghead 64 w)) (loghead 16 w)))))
 :hints (("Goal" :use (s260-embedding-rom-word (:instance s260-embedding-numeric-widths (w (s260-embedding-coefficient token i))))
      :in-theory (theory 'minimal-theory))))
(defthmd s260-embedding-cell-update
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i) (unsigned-byte-p 6 probe)
             (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
             (s260-embed-stage age (s260-embed-registers prior fixed) token i probe))
     (equal (s260-x-word probe next)
        (if (and (eql age 7) (equal probe i)) (loghead 16 (s260-embedding-coefficient token i)) (s260-x-word probe prior)))))
 :hints (("Goal" :cases ((equal probe i) (equal age 7)) :do-not '(preprocess)
    :use (s260-embedding-coefficient-and-store-words s260-embedding-x-write s260-embedding-sampled-words
      (:instance s260-embedding-gates-and-registers (fixed (s260-source-configuration))))
    :in-theory (union-theories '(eql (:e equal) (:e bitp) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-embeddings-follow-the-registered-data
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i) (unsigned-byte-p 6 probe)
             (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
             (s260-embed-stage age (s260-embed-registers prior fixed) token i probe))
     (and (s260-embed-stage (1+ age) (s260-embed-registers next fixed) token i probe)
          (s260-embed-stage 0 (s260-embed-registers next fixed) token next-i probe))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-eight-ages s260-embedding-coefficient-and-store-words
    s260-embedding-sampled-words s260-embedding-rom-after-a-read s260-configured-weight-holds
    (:instance s260-embedding-gates-and-registers (fixed (s260-source-configuration))) (:instance s260-embed-register-fields (fixed (s260-source-configuration))))
   :in-theory (union-theories '(s260-copy-pin-lists cons-equal s260-embed-stage (:e equal) (:e eql) (:e <) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-embedding-index (tick) (1- (ash (nfix tick) -3)))
(fgl::def-fgl-thm s260-embedding-clock-coordinates
 (implies (and (unsigned-byte-p 10 tick) (<= 8 tick) (< tick 520))
   (b* ((i (s260-embedding-index tick)) (age (loghead 3 tick)))
    (and (unsigned-byte-p 6 i) (unsigned-byte-p 3 age)
         (equal (s260-opening-cursor tick limit) (list 1 0 1 age i 0 0 0 0 limit))
         (equal (s260-embedding-index (1+ tick)) (if (equal age 7) (1+ i) i))
         (equal (loghead 3 (1+ tick)) (if (equal age 7) 0 (1+ age))))))
 :rule-classes nil)
(defthmd s260-saved-cursor-identifies-index
 (let ((q (s260-port-values (s260-cursor-outputs t) snap)))
    (equal (nth 4 q) (s260-core-pin "ii" snap)))
 :hints (("Goal" :in-theory (enable s260-cursor-outputs s260-core-pin s260-pin s260-port-values nth))))
(defthmd s260-embedding-cursor-layout
 (implies (and (unsigned-byte-p 10 tick) (<= 8 tick) (< tick 520))
     (equal (s260-opening-cursor tick limit) (list 1 0 1 (loghead 3 tick) (s260-embedding-index tick) 0 0 0 0 limit)))
 :hints (("Goal" :use (s260-embedding-clock-coordinates) :in-theory (theory 'minimal-theory))))
(defthmd s260-embedding-input-indices
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)))
    (and (equal (s260-port-values *s260-copy-control-ports* pre) (list (car q) (cadr q) (caddr q) (cadddr q) (s260-pin "clear" pre)))
         (equal (s260-core-pin "ii" pre) (nth 4 q))))
 :hints (("Goal" :use ((:instance s260-copy-control-is-the-cursor-prefix (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (:instance s260-saved-cursor-identifies-index (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:instance s260-busy-alias-on-the-low-phase (pins (list 1 rx)))
     (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx))))
   :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-pins-from-cursor
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (i (s260-embedding-index tick)) (age (loghead 3 tick)))
  (implies (and (unsigned-byte-p 10 tick) (<= 8 tick) (< tick 520) (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
                (equal (s260-pin "clear" pre) 0))
    (and (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i))))
 :hints (("Goal" :use (s260-embedding-input-indices)
     :in-theory (union-theories '(s260-embedding-cursor-layout s260-run-nth-cons (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
; After each store, every completed coordinate keeps its value on subsequent
; slots. Quantification over probe covers all 64 addresses at clock 520.
(defund s260-embedding-prefix (tick limit token probe prior)
 (b* ((fixed (s260-source-configuration)) (i (s260-embedding-index tick)) (age (loghead 3 tick)))
    (and (equal (s260-saved-cursor prior fixed) (s260-opening-cursor tick limit))
         (s260-embed-stage age (s260-embed-registers prior fixed) token i probe)
         (implies (< probe i) (equal (s260-x-word probe prior) (loghead 16 (s260-embedding-coefficient token probe)))))))
(defthmd s260-embedding-written-prefix-index
 (implies (and (integerp probe) (integerp i) (< probe (1+ i))) (or (< probe i) (equal probe i))))
(defthmd s260-embedding-clock-width
 (implies (unsigned-byte-p 10 tick) (unsigned-byte-p 11 tick))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-embedding-prefix-ticks
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 10 tick) (<= 8 tick) (< tick 520) (unsigned-byte-p 7 limit)
             (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe) (s260-embedding-prefix tick limit token probe prior)
             (equal (s260-pin "clear" pre) 0))
      (s260-embedding-prefix (1+ tick) limit token probe next)))
 :hints (("Goal" :cases ((equal (loghead 3 tick) 7) (equal probe (s260-embedding-index tick))) :do-not '(preprocess)
    :use (s260-embedding-clock-coordinates s260-embedding-clock-width (:instance s260-embedding-pins-from-cursor (fixed (s260-source-configuration)))
        (:instance s260-one-opening-clock-from-the-source (fixed (s260-source-configuration)))
        (:instance s260-embedding-written-prefix-index (i (s260-embedding-index tick)))
        (:instance s260-embeddings-follow-the-registered-data (age (loghead 3 tick)) (i (s260-embedding-index tick)) (next-i (s260-embedding-index (1+ tick))))
        (:instance s260-embedding-cell-update (age (loghead 3 tick)) (i (s260-embedding-index tick))))
    :in-theory (union-theories '(s260-embedding-prefix s260-same-service-state s260-same-command-contact (:e s260-original-name-p)
      unsigned-byte-p integer-range-p (:e expt) (:e <) (:e eql) eql car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embedding-step-on-input
 (b* ((fixed (s260-source-configuration)) ((mv next pre &) (s260-service-rise prior p fixed)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (unsigned-byte-p 10 tick) (<= 8 tick) (< tick 520)
       (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe)
       (s260-embedding-prefix tick limit token probe prior) (equal (s260-pin "clear" pre) 0))
     (s260-embedding-prefix (1+ tick) limit token probe next)))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-embedding-prefix-ticks (rx (cadr p))))
   :in-theory (union-theories '(s260-same-service-state s260-same-command-contact (:e s260-original-name-p) (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-embedding-count-bounds
 (implies (and (natp tick) (<= 8 tick) (natp k) (<= (+ tick (1+ k)) 520))
   (and (natp (1+ tick)) (<= 8 (1+ tick)) (unsigned-byte-p 10 tick) (< tick 520)
        (equal (+ (1+ tick) k) (+ tick (1+ k)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp))))
(defthmd s260-complete-embedding-prefix
 (b* ((fixed (s260-source-configuration)) (after (s260-state-after-pins pins prior fixed)))
  (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
        (natp tick) (<= 8 tick) (<= (+ tick (len pins)) 520) (unsigned-byte-p 7 limit) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe)
        (s260-embedding-prefix tick limit token probe prior))
    (s260-embedding-prefix (+ tick (len pins)) limit token probe after)))
 :hints (("Goal" :induct (s260-opening-induct pins prior (s260-source-configuration) tick)
     :in-theory (union-theories '(s260-opening-induct s260-state-after-pins s260-released-before-clear-p acl2::tp-pins-p s260-same-service-state len endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s260-embedding-step-on-input (p (car pins))) (:instance s260-embedding-count-bounds (k (len (cdr pins)))))
     :expand ((acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior (s260-source-configuration)) (len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(s260-same-service-state nfix natp (:type-prescription len) endp atom car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior (s260-source-configuration)))
     :in-theory (union-theories '(endp atom natp unicity-of-0 commutativity-of-+ fix) (theory 'minimal-theory)))))
(defthmd s260-released-inputs-and-bits-append
 (implies (and (acl2::tp-pins-p a) (acl2::tp-pins-p b) (s260-released-inputs-p a) (s260-released-inputs-p b))
    (and (acl2::tp-pins-p (append a b)) (s260-released-inputs-p (append a b))))
 :hints (("Goal" :induct (len a) :in-theory (enable acl2::tp-pins-p s260-released-inputs-p))))
(defthmd s260-no-clear-append-suffix
 (implies (s260-released-before-clear-p (append a b) prior fixed)
    (s260-released-before-clear-p b (s260-state-after-pins a prior fixed) fixed))
 :hints (("Goal" :induct (s260-state-after-pins a prior fixed)
      :expand ((s260-state-after-pins a prior fixed) (append a b)
          (:free (p tail) (s260-released-before-clear-p (cons p tail) prior fixed)))
     :in-theory (union-theories '(s260-state-after-pins s260-same-service-state endp atom car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-copy-and-embedding-share-token-register
 (equal (nth 0 (s260-embed-registers prior fixed)) (caddr (s260-copy-registers prior fixed)))
 :hints (("Goal" :in-theory (union-theories '(s260-copy-registers s260-embed-registers s260-copy-pin-lists s260-embed-port-groups
     nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embed-enters-at-the-copy-boundary
 (b* ((after (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (unsigned-byte-p 6 probe))
     (s260-embedding-prefix 8 (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) probe after)))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-valid-first-clock-plus-tail (tail seven))
       (:instance stories260k-rtl-first-copy-instruction-stores-the-first-appended-token-in-the-core (tail seven))
       (:instance stories260k-rtl-first-1048-compute-clocks-follow-the-reference-schedule-for-arbitrary-rx (segment (cons (list 1 fetch-rx) seven))))
     :expand ((s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))
     :in-theory (union-theories '(s260-embedding-prefix s260-embed-stage s260-copy-and-embedding-share-token-register
        (:e s260-embedding-index) (:e loghead) (:e <) (:e binary-+) (:e equal) unsigned-byte-p integer-range-p (:e expt)
        endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-eight-clocks-plus-embedding-inputs
 (implies (and (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (<= (len pins) 512))
  (and (acl2::tp-pins-p (append (cons (list 1 fetch-rx) seven) pins)) (s260-released-inputs-p (append (cons (list 1 fetch-rx) seven) pins)) (<= (len (append (cons (list 1 fetch-rx) seven) pins)) 520)))
 :hints (("Goal" :use ((:instance s260-valid-first-clock-plus-tail (tail seven))
     (:instance s260-released-inputs-and-bits-append (a (cons (list 1 fetch-rx) seven)) (b pins)))
   :in-theory (union-theories '(acl2::len-of-append (:type-prescription len)) (theory 'minimal-theory)))))
(defthmd s260-reachable-embedding-window
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx) (bitp fetch-rx) (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (<= (len pins) 512) (unsigned-byte-p 6 probe))
   (s260-embedding-prefix (+ 8 (len pins)) (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) probe (s260-state-after-pins pins (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-receiver-lead-after-first-launch s260-first-command-token-fits s260-eight-clocks-plus-embedding-inputs
        s260-embed-enters-at-the-copy-boundary
       (:instance s260-enough-time-before-next-byte (pins (append (cons (list 1 fetch-rx) seven) pins)) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
       (:instance s260-no-clear-append-suffix (a (cons (list 1 fetch-rx) seven)) (b pins) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)))
       (:instance s260-complete-embedding-prefix (tick 8) (prior (s260-state-after-pins (cons (list 1 fetch-rx) seven) (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (limit (1- (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
    :in-theory (union-theories '((:e natp) (:e <) (:type-prescription len)) (theory 'minimal-theory)))))
(defthmd s260-embedding-length-width (implies (and (natp clocks) (<= clocks 512)) (unsigned-byte-p 10 clocks))
 :hints (("Goal" :in-theory (enable unsigned-byte-p natp integer-range-p))))
(fgl::def-fgl-thm s260-embedding-completed-coordinate
 (implies (and (unsigned-byte-p 10 clocks) (<= clocks 512) (unsigned-byte-p 6 probe) (<= (* 8 (1+ probe)) clocks))
   (< probe (s260-embedding-index (+ 8 clocks)))) :rule-classes nil)
(defthm stories260k-rtl-the-first-step-stores-each-completed-embedding-coordinate-in-physical-scratch-memory
 (b* ((fixed (s260-source-configuration))
      (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (token (car (acl2::tp-get :tape ref)))
      (initial (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise initial (list 1 rx) fixed))
      (after-copy (s260-state-after-pins (cons (list 1 fetch-rx) seven) launched fixed))
      (after (s260-state-after-pins pins after-copy fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                 (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (bitp fetch-rx)
                 (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (<= (len pins) 512) (unsigned-byte-p 6 probe)
                 (<= (* 8 (1+ probe)) (len pins)))
       (equal (s260-x-word probe after)
              (loghead 16 (acl2::tp-read (list :rom :emb 0 token probe) nil (s260-trained-tensors) nil)))))
 :hints (("Goal" :use (s260-reachable-embedding-window (:instance s260-embedding-length-width (clocks (len pins))) (:instance s260-embedding-completed-coordinate (clocks (len pins))))
    :in-theory (union-theories '(s260-embedding-prefix s260-embedding-coefficient (:type-prescription len) natp) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-embedding-signed-word
 (implies (signed-byte-p 10 w) (equal (s260-pin-word (loghead 16 w) 16 t) w))
 :hints (("Goal" :use ((:instance s260-interpret-signed-word (w 16) (v w))) :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-last-embedding-store-bound
 (implies (unsigned-byte-p 6 probe) (<= (* 8 (1+ probe)) 512)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthm stories260k-rtl-all-64-physical-embedding-words-equal-the-trained-vector-at-clock-520
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (token (car (acl2::tp-get :tape ref)))
      (initial (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise initial (list 1 rx) fixed))
      (after-copy (s260-state-after-pins (cons (list 1 fetch-rx) seven) launched fixed))
      (after (s260-state-after-pins pins after-copy fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
            (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (bitp fetch-rx)
            (acl2::tp-pins-p seven) (s260-released-inputs-p seven) (equal (len seven) 7) (acl2::tp-pins-p pins) (s260-released-inputs-p pins) (equal (len pins) 512) (unsigned-byte-p 6 probe))
      (equal (s260-pin-word (s260-x-word probe after) 16 t)
             (acl2::tp-read (list :rom :emb 0 token probe) nil (s260-trained-tensors) nil))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-the-first-step-stores-each-completed-embedding-coordinate-in-physical-scratch-memory
       s260-first-command-token-fits s260-last-embedding-store-bound (:instance s260-embedding-rom-word (token (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (i probe))
       (:instance s260-embedding-signed-word (w (s260-embedding-coefficient (car (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) probe))))
    :in-theory (union-theories '(s260-embedding-coefficient (:e <)) (theory 'minimal-theory)))) :rule-classes nil)
