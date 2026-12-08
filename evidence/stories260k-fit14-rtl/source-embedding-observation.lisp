(in-package "SV")

(include-book "source-embedding-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-first-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reference-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-slow-engines" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (value-triple (acl2::tshell-ensure)))

(defund s260-embedding-token-enables ()
 (s260-scalar-fetch-ports 10 "token_operand_bit"))
; Check the enable for every unrelated physical port and compare each of the ten
; token-register bit enables with the sampled token fetch.
(defund s260-embedding-quiet-paths ()
 (cons "respond" (cons '("core" . "multiply")
   (set-difference-equal (s260-cancel-pre-paths)
      (append '(("core" . "issue") ("core" . "store") ("core" . "token_fetch") ("core" . "weight_read") ("core" . "x_we"))
              (s260-embedding-token-enables))))))
(defund s260-embedding-extra-paths ()
 (append (s260-embedding-quiet-paths) (s260-embedding-token-enables) '(("core" . "op"))))
(defund s260-embedding-extra-values (fetch)
 (append (repeat (len (s260-embedding-quiet-paths)) 0) (repeat 10 fetch) '(1 0 0)))
(defund s260-embedding-extra-form ()
 (let ((token-fetch (car (s260-copy-observables '(("core" . "token_fetch")) nil))))
  (svex-rewrite-top (s260-transfer-claim (s260-copy-observables (s260-copy-quiet-controls) nil) '(1 0 1 0 0 0)
      (s260-copy-observables (s260-embedding-extra-paths) (s260-parked-engines)) (s260-embedding-extra-values token-fetch)))))
(local (make-event (s260-lrat-equality-event '*s260-embedding-extra-proof* (s260-embedding-extra-form) -1)))
(defthmd s260-embedding-extra-form-checked
 (equal (svex-eval (s260-embedding-extra-form) env) -1)
 :hints (("Goal" :use ((:instance s260-lrat-svex-equality (a (s260-embedding-extra-form)) (b -1) (proof *s260-embedding-extra-proof*)))
     :in-theory (union-theories '((:e s260-embedding-extra-form) (:e s260-checked-equality-p) s260-literal-word-evaluates (:e integerp)) (theory 'minimal-theory)))))

(defthmd s260-embedding-extra-paths-checked
 (and (s260-projected-paths-known-p (s260-embedding-extra-paths) (s260-instrumented-ports))
      (s260-projected-paths-known-p '(("core" . "token_fetch")) (s260-instrumented-ports))
      (equal (len (s260-embedding-token-enables)) 10) (equal (len (s260-copy-observables '(("core" . "token_fetch")) nil)) 1))
 :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p) (:e s260-copy-observables)
     (:e s260-embedding-extra-paths) (:e s260-embedding-token-enables) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-embedding-extra-samples
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (lo (s260-driving-env prior 0 1 rx fixed)))
  (implies (bitp rx)
   (and (equal (svex-eval (car (s260-copy-observables '(("core" . "token_fetch")) nil)) lo) (s260-core-pin "token_fetch" pre))
        (equal (svexlist-eval (s260-copy-observables (s260-embedding-extra-paths) (s260-parked-engines)) lo)
               (append (s260-port-values (s260-embedding-extra-paths) pre) (s260-port-values (s260-parked-engines) post))))))
 :hints (("Goal" :use (s260-embedding-extra-paths-checked s260-copy-quiet-port-tables
       (:instance s260-edge-contact-exprs-denote (low (s260-embedding-extra-paths)) (high (s260-parked-engines)))
       (:instance s260-edge-contact-exprs-denote (low '(("core" . "token_fetch"))) (high nil))
       (:instance s260-first-eval-of-length-one (xs (s260-copy-observables '(("core" . "token_fetch")) nil)) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-copy-observables s260-core-pin s260-port-values s260-pin binary-append endp atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-evaluate-repeated-contact
 (equal (svexlist-eval (repeat n x) env) (repeat n (svex-eval x env)))
 :hints (("Goal" :induct (repeat n x) :expand ((repeat n x) (repeat n (svex-eval x env)))
      :in-theory (union-theories '(repeat svexlist-eval endp atom (:e consp) (:e svexlist-eval) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-evaluate-same-contact-ten-times
 (equal (svexlist-eval (repeat 10 x) env) (repeat 10 (svex-eval x env)))
 :hints (("Goal" :use ((:instance s260-evaluate-repeated-contact (n 10))) :in-theory (theory 'minimal-theory))))
(defthmd s260-evaluate-embedding-extra
 (equal (svexlist-eval (s260-embedding-extra-values fetch) env) (s260-embedding-extra-values (svex-eval fetch env)))
 :hints (("Goal" :in-theory (union-theories '(s260-embedding-extra-values svexlist-eval-of-append s260-evaluate-same-contact-ten-times
      s260-evaluate-list-of-integers (:e integer-listp) (:e s260-embedding-quiet-paths) (:e len) (:e repeat)) (theory 'minimal-theory)))))
(defthmd s260-embedding-observed-enables
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (equal (s260-port-values (s260-copy-quiet-controls) pre) '(1 0 1 0 0 0)))
    (equal (append (s260-port-values (s260-embedding-extra-paths) pre) (s260-port-values (s260-parked-engines) post))
       (s260-embedding-extra-values (s260-core-pin "token_fetch" pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embedding-extra-samples s260-copy-quiet-sampled-expressions
      (:instance s260-embedding-extra-form-checked (env (s260-driving-env prior 0 1 rx fixed)))
      (:instance s260-transfer-claim-denotes (contacts (s260-copy-observables (s260-copy-quiet-controls) nil)) (words '(1 0 1 0 0 0))
        (xs (s260-copy-observables (s260-embedding-extra-paths) (s260-parked-engines))) (ys (s260-embedding-extra-values (car (s260-copy-observables '(("core" . "token_fetch")) nil)))) (env (s260-driving-env prior 0 1 rx fixed))))
    :in-theory (union-theories '(s260-embedding-extra-form svex-rewrite-top-correct s260-evaluate-embedding-extra (:e integer-listp)) (theory 'minimal-theory)))))

(defthm s260-split-port-groups
 (implies (and (true-listp a) (true-listp b) (equal (len a) (len b)) (equal (append a tail) (append b rest)))
     (and (equal a b) (equal tail rest)))
 :hints (("Goal" :use ((:instance s260-original-sample-prefix (x a) (y tail)) (:instance s260-original-sample-prefix (x b) (y rest))
     (:instance s260-address-drop-prefix (xs a) (ys tail)) (:instance s260-address-drop-prefix (xs b) (ys rest)))
   :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthmd s260-port-words-shape (and (true-listp (s260-port-values paths sample)) (equal (len (s260-port-values paths sample)) (len paths)))
 :hints (("Goal" :induct (len paths) :in-theory (enable s260-port-values))))
(defthmd s260-repeated-words-shape (and (true-listp (repeat n x)) (equal (len (repeat n x)) (nfix n)))
 :hints (("Goal" :induct (repeat n x) :in-theory (enable repeat nfix))))
(defthmd s260-embedding-named-fields
 (and (equal (s260-port-values '(("core" . "op")) pre) (list (s260-core-pin "op" pre)))
     (equal (s260-port-values (s260-embedding-extra-paths) pre)
        (append (s260-port-values (s260-embedding-quiet-paths) pre) (s260-port-values (s260-embedding-token-enables) pre) (list (s260-core-pin "op" pre)))))
 :hints (("Goal" :in-theory (union-theories '(s260-embedding-extra-paths s260-port-values-append s260-port-values s260-core-pin s260-pin endp atom (:e consp)
     (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-extra-bits
 (implies (equal (append (s260-port-values (s260-embedding-extra-paths) pre) (s260-port-values (s260-parked-engines) post))
                (s260-embedding-extra-values fetch))
     (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre)
          (equal (s260-port-values (s260-embedding-token-enables) pre) (repeat 10 fetch))
          (equal (s260-core-pin "op" pre) 1) (equal (s260-port-values (s260-parked-engines) post) '(0 0))))
 :hints (("Goal" :do-not '(preprocess) :use (
  (:instance s260-zero-words-imply-quiet (paths (s260-embedding-quiet-paths)) (sample pre))
  (:instance s260-embedding-extra-paths-checked)
  (:instance s260-split-port-groups (a (s260-port-values (s260-embedding-quiet-paths) pre)) (b (repeat (len (s260-embedding-quiet-paths)) 0))
    (tail (append (s260-port-values (s260-embedding-token-enables) pre) (cons (s260-core-pin "op" pre) (s260-port-values (s260-parked-engines) post))))
    (rest (append (repeat 10 fetch) '(1 0 0))))
  (:instance s260-split-port-groups (a (s260-port-values (s260-embedding-token-enables) pre)) (b (repeat 10 fetch))
    (tail (cons (s260-core-pin "op" pre) (s260-port-values (s260-parked-engines) post))) (rest '(1 0 0))))
    :in-theory (union-theories '(s260-embedding-named-fields s260-embedding-extra-values s260-port-words-shape s260-repeated-words-shape
        acl2::associativity-of-append binary-append nfix natp (:type-prescription len) (:e consp) (:e nfix) cons-equal endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-embedding-quiet-path-p (path) (member-equal path (s260-embedding-quiet-paths)))
(defund s260-embedding-quiet-paths-p (paths) (subsetp-equal paths (s260-embedding-quiet-paths)))
(defthmd s260-embedding-quiet-pin
 (implies (and (s260-embedding-quiet-path-p path) (s260-zero-pins-p (s260-embedding-quiet-paths) pre)) (equal (s260-pin path pre) 0))
 :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-embedding-quiet-paths)) (sample pre))) :in-theory (enable s260-embedding-quiet-path-p))))
(defthmd s260-embedding-quiet-pins
 (implies (and (s260-embedding-quiet-paths-p paths) (s260-zero-pins-p (s260-embedding-quiet-paths) pre)) (equal (s260-port-values paths pre) (repeat (len paths) 0)))
 :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-embedding-quiet-paths)))) :in-theory (enable s260-embedding-quiet-paths-p))))
(deftheory s260-embedding-observer-theory
 (union-theories '(s260-embedding-quiet-pin s260-embedding-quiet-pins (:e s260-embedding-quiet-path-p) (:e s260-embedding-quiet-paths-p)) (theory 's260-observer-low-theory)))
(defthmd s260-embedding-cache-rows
 (implies (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
   (equal (s260-kv-half-row bank unit half writep pre post) nil))
 :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
          :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-embedding-observer-theory)))))
(defthmd s260-ten-token-bits-agree
 (implies (bitp en) (equal (s260-common-enable (repeat 10 en)) en))
 :hints (("Goal" :cases ((equal en 1)) :in-theory (union-theories '(bitp (:e s260-common-enable) (:e repeat)) (theory 'minimal-theory)))))
(defthmd s260-embedding-local-bank-rows
 (implies (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (equal (s260-core-pin "pc" pre) 1)
          (bitp (s260-core-pin "store" pre)) (bitp (s260-core-pin "x_we" pre)) (bitp en)
          (equal (s260-port-values (s260-embedding-token-enables) pre) (repeat 10 en)))
   (and (equal (s260-local-bank-rows *s14-model-banks* nil pre post)
           (if (eql en 1) (list (list :token '(:token) (s260-pin-word (s260-core-pin "token_operand" post) 10 t))) nil))
        (equal (s260-local-bank-rows *s14-model-banks* t pre post)
           (if (eql (s260-core-pin "x_we" pre) 1)
             (list (list :x (s260-address-from-pins :x (s260-core-pin "x_wa" pre)) (s260-pin-word (s260-core-pin "result" pre) 16 t))) nil))))
 :hints (("Goal" :cases ((eql (s260-core-pin "store" pre) 1) (eql (s260-core-pin "x_we" pre) 1) (eql en 1))
     :in-theory (union-theories '(s260-local-bank-rows (:e s260-scalar-write-gate) (:e nth) bitp (:e natp) binary-append
              (:e s260-embedding-token-enables)) (theory 's260-embedding-observer-theory)) :do-not-induct t)))
(defthmd s260-embedding-rom-and-tape-rows
 (implies (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (bitp (s260-core-pin "weight_read" pre)))
    (and (not (s260-tape-row t pre post)) (not (s260-tape-row nil pre post))
         (equal (s260-rom-rows pre post)
          (if (eql (s260-core-pin "weight_read" pre) 1) (list (list :weights (s260-address-from-pins :weights (s260-core-pin "weight_addr" pre))
                     (s260-pin-word (s260-core-pin "weight_q" post) 10 t))) nil))))
 :hints (("Goal" :cases ((equal (s260-core-pin "weight_read" pre) 1)) :in-theory (union-theories '(s260-rom-rows s260-tape-row bitp binary-append) (theory 's260-embedding-observer-theory)))))
(defthmd s260-embedding-engine-class
 (implies (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
               (equal (s260-core-pin "op" pre) 1) (bitp (s260-core-pin "issue" pre)))
    (equal (s260-issued-computation pre post) (if (eql (s260-core-pin "issue" pre) 1) '(:fast) nil)))
 :hints (("Goal" :cases ((eql (s260-core-pin "issue" pre) 1)) :use (s260-parked-engine-end-signals)
   :in-theory (union-theories '(s260-issued-computation s260-engine-launch bitp (:e eq) (:e natp) (:e nth) (:e member-equal))
      (theory 's260-embedding-observer-theory)))))
(defthmd s260-embedding-physical-target
 (equal (s260-source-issue-target 1 pre) (s260-address-from-pins :x (s260-core-pin "x_wa" pre)))
 :hints (("Goal" :in-theory (union-theories '(s260-source-issue-target s260-observed-destinations (:e natp) (:e <) (:e nth) (:e consp)
        (:e assoc-equal) (:e member-equal) (:e eq) (:e eql) (:e equal) (:e car) (:e cdr) (:e endp) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-embedding-address (token i) (list :rom :emb 0 token i))
; The physical observer sees two reads on different clocks. Its recorded issue
; must pair the saved addresses with the token, immediate index, and coefficient.
(defund s260-embedding-fetch-rows (age token i w)
 (cond ((eql age 0) (list (list :token '(:token) token))) ((eql age 1) (list (list :weights (s260-embedding-address token i) w))) (t nil)))
(defund s260-embedding-store-rows (age i w) (if (eql age 7) (list (list :x (list :x i) w)) nil))
(defund s260-embedding-args (token i w) (list (list '(:token) token) (list :immediate i) (list (s260-embedding-address token i) w)))
(defund s260-embedding-effects (age owner token i w)
 (case age (0 (list (list :read owner '(:token) token))) (1 (list (list :read owner (s260-embedding-address token i) w)))
       (2 (list (list :issue owner :embed (s260-embedding-args token i w) (list :x i)))) (7 (list (list :write owner (list :x i) w))) (otherwise nil)))
(defund s260-embedding-kept-reads (age token i w)
 (cond ((eql age 0) nil) ((eql age 1) (s260-embedding-fetch-rows 0 token i w))
       (t (append (s260-embedding-fetch-rows 0 token i w) (s260-embedding-fetch-rows 1 token i w)))))
(defthmd s260-reorder-embedding-fetches
 (equal (s260-reorder-source-reads '(:token :immediate :weights) (s260-embedding-fetch-rows age token i w)) (s260-embedding-fetch-rows age token i w))
 :hints (("Goal" :cases ((eql age 0) (eql age 1)) :in-theory (enable s260-embedding-fetch-rows s260-reorder-source-reads))))
(defthmd s260-embedding-issued-arguments
 (implies (and (equal (s260-pin-word (s260-core-pin "arg0" pre) 64 t) token) (equal (s260-pin-word (s260-core-pin "arg1" pre) 64 t) i)
               (equal (s260-pin-word (s260-core-pin "weight_q" pre) 10 t) w))
    (equal (s260-observed-args '(:token :immediate :weights) (s260-embedding-kept-reads 2 token i w)
           (take 2 (s260-port-values (s260-operand-outputs) pre)) :embed pre) (s260-embedding-args token i w)))
 :hints (("Goal" :in-theory (union-theories '(s260-observed-args s260-embedding-kept-reads s260-embedding-fetch-rows s260-embedding-args
     s260-core-pin s260-pin s260-port-values (:e s260-operand-outputs) take binary-append assoc-equal (:e eq) (:e eql) (:e equal)
     (:e endp) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-embedding-store-word-okp (age i w pre)
 (and (equal (s260-address-from-pins :x (s260-core-pin "x_wa" pre)) (list :x i))
      (implies (eql age 7) (equal (s260-pin-word (s260-core-pin "result" pre) 16 t) w))))
(defund s260-embedding-fetch-words-okp (age token i w pre post)
 (and (implies (eql age 0) (equal (s260-pin-word (s260-core-pin "token_operand" post) 10 t) token))
      (implies (eql age 1) (and (equal (s260-address-from-pins :weights (s260-core-pin "weight_addr" pre)) (s260-embedding-address token i))
                      (equal (s260-pin-word (s260-core-pin "weight_q" post) 10 t) w)))
      (implies (eql age 2) (and (equal (s260-pin-word (s260-core-pin "arg0" pre) 64 t) token)
                 (equal (s260-pin-word (s260-core-pin "arg1" pre) 64 t) i) (equal (s260-pin-word (s260-core-pin "weight_q" pre) 10 t) w)))))
(defthmd s260-embedding-physical-rows
 (implies (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (equal (s260-core-pin "pc" pre) 1)
         (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0)) (equal (s260-core-pin "x_we" pre) (if (eql age 7) 1 0))
         (equal (s260-core-pin "weight_read" pre) (if (eql age 1) 1 0))
         (equal (s260-port-values (s260-embedding-token-enables) pre) (repeat 10 (if (eql age 0) 1 0)))
         (s260-embedding-store-word-okp age i w pre) (s260-embedding-fetch-words-okp age token i w pre post))
    (and (equal (s260-source-access-rows nil pre post) (s260-embedding-fetch-rows age token i w))
         (equal (s260-source-access-rows t pre post) (s260-embedding-store-rows age i w)) (not (s260-tape-row t pre post))))
 :hints (("Goal" :cases ((eql age 0) (eql age 1) (eql age 7)) :do-not '(preprocess)
   :use ((:instance s260-embedding-local-bank-rows (en (if (eql age 0) 1 0))) s260-embedding-rom-and-tape-rows)
   :in-theory (union-theories '(s260-source-access-rows s260-embedding-cache-rows s260-embedding-store-word-okp s260-embedding-fetch-words-okp
     s260-embedding-fetch-rows s260-embedding-store-rows (:e bitp) (:e booleanp) (:e member-equal) (:e eql) (:e equal) binary-append
     (:e binary-append) endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-observer-with-embedding-events
 (implies (and (unsigned-byte-p 3 age) (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "busy" pre) 1)
        (equal (s260-pin "done" pre) 0) (equal (s260-core-pin "pc" pre) 1) (equal (s260-core-pin "op" pre) 1) (equal (s260-core-pin "age" pre) age)
        (equal (s260-source-access-rows nil pre post) (s260-embedding-fetch-rows age token i w))
        (equal (s260-source-access-rows t pre post) (s260-embedding-store-rows age i w)) (not (s260-tape-row t pre post))
        (equal (s260-issued-computation pre post) (if (eql age 2) '(:fast) nil))
        (equal (s260-source-issue-target 1 pre) (list :x i))
        (implies (eql age 2) (equal (s260-observed-args '(:token :immediate :weights) prior
                  (take 2 (s260-port-values (s260-operand-outputs) pre)) :embed pre) (s260-embedding-args token i w)))
        (implies (not (eql age 0)) (equal prior (s260-embedding-kept-reads age token i w))))
     (equal (s260-observe-source-edge pre post edge (list owner prior))
            (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (s260-embedding-effects age owner token i w))
                  (list owner (s260-embedding-kept-reads (1+ age) token i w)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-copy-eight-ages)
     :in-theory (union-theories '(s260-observe-source-edge s260-embedding-effects s260-embedding-kept-reads s260-embedding-fetch-rows s260-embedding-store-rows
        s260-issue-events s260-effect-rows s260-reorder-source-reads assoc-equal remove1-equal
        len take (:e s260-effect-rows) (:e s260-issue-events) (:e remove1-equal) (:e len) (:e unary--) (:e natp) (:e nth) (:e s260-operation-arity)
        (:e member-equal) (:e bitp) (:e not) (:e eq) (:e zp) (:e eql) (:e equal) (:e binary-+) (:e binary-append)
        (:e car) (:e cdr) (:e consp) binary-append endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embed-observer-record
 (implies (and (unsigned-byte-p 3 age) (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
        (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0) (equal (s260-pin "busy" pre) 1)
        (equal (s260-core-pin "pc" pre) 1) (equal (s260-core-pin "op" pre) 1) (equal (s260-core-pin "age" pre) age)
        (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0)) (equal (s260-core-pin "x_we" pre) (if (eql age 7) 1 0))
        (equal (s260-core-pin "issue" pre) (if (eql age 2) 1 0)) (equal (s260-core-pin "weight_read" pre) (if (eql age 1) 1 0))
        (equal (s260-port-values (s260-embedding-token-enables) pre) (repeat 10 (if (eql age 0) 1 0)))
        (s260-embedding-store-word-okp age i w pre) (s260-embedding-fetch-words-okp age token i w pre post)
        (implies (not (eql age 0)) (equal prior (s260-embedding-kept-reads age token i w))))
     (equal (s260-observe-source-edge pre post edge (list owner prior))
            (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (s260-embedding-effects age owner token i w))
                  (list owner (s260-embedding-kept-reads (1+ age) token i w)))))
 :hints (("Goal" :cases ((eql age 2)) :do-not '(preprocess)
   :use (s260-embedding-physical-rows s260-embedding-engine-class s260-embedding-issued-arguments
         s260-observer-with-embedding-events (:instance s260-embedding-quiet-pin (path "done")))
   :in-theory (union-theories '(s260-embedding-physical-target s260-embedding-store-word-okp s260-embedding-fetch-words-okp
       (:e bitp) (:e eql) (:e equal) (:e s260-embedding-quiet-path-p) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-embedding-gates-and-arguments
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)))
   (and (equal (s260-core-pin "token_fetch" pre) (if (eql age 0) 1 0))
        (equal (s260-core-pin "issue" pre) (if (eql age 2) 1 0)) (equal (s260-core-pin "store" pre) (if (eql age 7) 1 0))
        (equal (s260-core-pin "arg0" pre) (s260-embed-bus (s260-core-pin "token_operand" pre))) (equal (s260-core-pin "arg1" pre) (s260-core-pin "ii" pre)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-embedding-slots-select-the-token-index-and-trained-weight-at-their-issue-and-store-clocks)
      :in-theory (union-theories '(s260-embed-port-groups s260-embed-values binary-append cons-equal endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-embedding-word-interpretations
 (and (implies (unsigned-byte-p 9 token) (and (equal (s260-embed-bus token) token) (equal (s260-pin-word token 10 t) token) (equal (s260-pin-word token 64 t) token)))
      (implies (unsigned-byte-p 6 i) (and (equal (s260-pin-word i 64 t) i) (equal (s260-address-from-pins :x i) (list :x i))))
      (implies (signed-byte-p 10 w) (and (equal (s260-pin-word (loghead 10 w) 10 t) w) (equal (s260-pin-word (loghead 64 w) 16 t) w))))
 :hints (("Goal" :in-theory (enable s260-embed-bus s260-address-from-pins s260-pin-word 4vec-concat 4vec-sign-ext
      4vec-part-select 4vec-rsh 4vec-zero-ext 4vec->upper 4vec->lower 4vec 2vec 2vec-p 2vec->val))))
(defthmd s260-embedding-address-tuple
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
      (equal (s260-address-from-pins :weights (+ (* 64 token) i)) (s260-embedding-address token i)))
 :hints (("Goal" :use (s260-embedding-index-bounds s260-embedding-coordinate-division (:instance s260-first-embedding-addresses (a (+ (* 64 token) i))))
     :in-theory (union-theories '(s260-embedding-address) (theory 'minimal-theory)))))
(defthmd s260-embed-first-fetch-and-issue-buses
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (w (s260-embedding-coefficient token i)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
        (s260-embed-stage age (s260-embed-registers prior fixed) token i i))
    (and (implies (equal age 0) (equal (s260-core-pin "token_operand" post) token))
         (implies (equal age 2) (and (equal (s260-core-pin "arg0" pre) (s260-embed-bus token))
                (equal (s260-core-pin "arg1" pre) i) (equal (s260-core-pin "weight_q" pre) (loghead 10 w))))
         (equal (s260-core-pin "x_wa" pre) (4vec-concat 6 i 0))
         (implies (equal age 7) (equal (s260-core-pin "result" pre) (loghead 64 w))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 0) (equal age 2) (equal age 7))
     :use ((:instance s260-embedding-sampled-words (probe i)) (:instance s260-embedding-gates-and-registers (fixed (s260-source-configuration)))
           (:instance s260-embedding-gates-and-arguments (fixed (s260-source-configuration))))
  :in-theory (union-theories '((:e <) (:e eql) eql (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-embedding-weight-row-on-age-one
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (w (s260-embedding-coefficient token i)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
        (s260-embed-stage age (s260-embed-registers prior fixed) token i i) (equal age 1))
    (and (equal (s260-address-from-pins :weights (s260-core-pin "weight_addr" pre)) (s260-embedding-address token i))
         (equal (s260-core-pin "weight_q" post) (loghead 10 w)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-embedding-sampled-words (probe i))
       (:instance s260-embedding-gates-and-registers (fixed (s260-source-configuration)))
       (:instance s260-physical-embedding-address (fixed (s260-source-configuration))) s260-embedding-rom-after-a-read s260-embedding-address-tuple)
    :in-theory (union-theories '(s260-copy-pin-lists cons-equal (:e eql) (:e equal) (:e <) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-observed-embedding-word-widths
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
 (let ((w (s260-embedding-coefficient token i))) (and (equal (s260-embed-bus token) token) (equal (s260-pin-word token 10 t) token) (equal (s260-pin-word token 64 t) token)
    (equal (s260-pin-word i 64 t) i) (equal (s260-address-from-pins :x (4vec-concat 6 i 0)) (list :x i))
    (equal (s260-pin-word (loghead 10 w) 10 t) w) (equal (s260-pin-word (loghead 64 w) 16 t) w))))
 :hints (("Goal" :use (s260-embedding-rom-word s260-embedding-coefficient-and-store-words (:instance s260-embedding-word-interpretations (w (s260-embedding-coefficient token i))))
        :in-theory (theory 'minimal-theory))))
; Connect the numerical scratch and ROM proof to the signed words reported by
; the source observer. The remaining hypotheses here describe the current slot.
(defthmd s260-embedding-words-at-observer
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)) (w (s260-embedding-coefficient token i)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
        (s260-embed-stage age (s260-embed-registers prior fixed) token i i)) (and (s260-embedding-fetch-words-okp age token i w pre post) (s260-embedding-store-word-okp age i w pre))))
 :hints (("Goal" :cases ((equal age 0) (equal age 1) (equal age 2) (equal age 7)) :do-not '(preprocess)
   :use (s260-observed-embedding-word-widths s260-embedding-weight-row-on-age-one s260-embed-first-fetch-and-issue-buses)
   :in-theory (union-theories '(s260-embedding-store-word-okp s260-embedding-fetch-words-okp eql (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-embedding-edge-guard
 (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0))
                (equal (s260-port-values (s260-parked-engines) pre) '(0 0)))
   (and (s260-zero-pins-p (s260-embedding-quiet-paths) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0))
          (equal (s260-core-pin "op" pre) 1) (equal (s260-pin "respond" pre) 0)
          (equal (s260-port-values (s260-embedding-token-enables) pre) (repeat 10 (if (eql age 0) 1 0))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embedding-observed-enables s260-embedding-gates-and-arguments
      (:instance s260-embedding-extra-bits (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))
           (fetch (s260-core-pin "token_fetch" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
      (:instance s260-embedding-quiet-pin (path "respond") (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(s260-copy-guard-values s260-copy-pin-lists (:e s260-embedding-quiet-path-p) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-embedding-instruction-observes-the-token-tensor-issue-and-write-on-their-own-clocks
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (w (s260-embedding-coefficient token i)))
  (implies (and (bitp rx) (unsigned-byte-p 3 age) (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
        (equal (s260-port-values *s260-copy-control-ports* pre) (list 1 0 1 age 0)) (equal (s260-core-pin "ii" pre) i)
        (equal (s260-port-values (s260-parked-engines) pre) '(0 0)) (s260-embed-stage age (s260-embed-registers prior fixed) token i i)
        (implies (not (eql age 0)) (equal previous (s260-embedding-kept-reads age token i w))))
     (equal (s260-observe-source-edge pre post edge (list owner previous))
            (list (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) (s260-embedding-effects age owner token i w))
                  (list owner (s260-embedding-kept-reads (1+ age) token i w))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-embedding-words-at-observer (:instance s260-embedding-edge-guard (fixed (s260-source-configuration)))
       (:instance s260-parked-released-reset-pin (fixed (s260-source-configuration))) (:instance s260-embedding-gates-and-registers (fixed (s260-source-configuration)))
       (:instance s260-embedding-gates-and-arguments (fixed (s260-source-configuration))) (:instance s260-embed-observer-record (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))) (prior previous) (w (s260-embedding-coefficient token i))))
    :in-theory (union-theories '(s260-copy-pin-lists cons-equal car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
