(in-package "SV")
(include-book "source-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reset-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s260-reset-observer-paths () (append '("rst_n" "clear" "done") *s260-work-enable-paths*))
(defund s260-reset-observer-after () '("uart_tx" ("core" "root" . "busy_q") ("core" "divider" . "busy_q")))
(defun s260-exact-integer-ports-p (paths table bindings words)
  (and (s260-projected-paths-known-p paths table) (integer-listp words)
       (equal (s260-specialize-expressions (s260-port-rhses paths table) bindings) words)))
(defthmd s260-literal-word-evaluates
  (implies (integerp x) (equal (svex-eval x env) x))
  :hints (("Goal" :expand ((svex-eval x env)) :in-theory (enable svex-kind svex-quote->val 4vec-fix))))
(defthmd s260-evaluate-list-of-integers
  (implies (integer-listp words) (equal (svexlist-eval words env) words))
  :hints (("Goal" :induct (len words) :in-theory (enable svexlist-eval s260-literal-word-evaluates))))
(defthmd s260-exact-integer-ports-denote
  (implies (and (s260-exact-integer-ports-p paths table bindings words) (s260-binding-agrees-p bindings env))
    (equal (s260-port-values paths (svex-alist-eval table env)) words))
  :hints (("Goal" :use (s260-projected-expressions-denote
                 (:instance s260-specialized-expressions-denote (xs (s260-port-rhses paths table))))
           :in-theory (union-theories '(s260-exact-integer-ports-p s260-evaluate-list-of-integers) (theory 'minimal-theory)))))
(defund s260-reset-zero-list () (repeat (len (s260-reset-observer-paths)) 0))
(defthmd s260-measured-observer-register-reset
  (and (s260-exact-integer-ports-p (s260-reset-observer-paths) (s260-instrumented-ports) *s260-reset-low-pins* (s260-reset-zero-list))
       (s260-exact-integer-ports-p (s260-reset-observer-after) (s260-instrumented-ports) *s260-register-reset-context* '(1 0 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exact-integer-ports-p) (:e s260-reset-observer-paths) (:e s260-reset-observer-after)
                 (:e s260-instrumented-ports) (:e s260-reset-zero-list)) (theory 'minimal-theory)))))
(defthmd s260-observer-reset-fields
  (let ((edge (s260-instrumented-rise prior (list 0 rx) fixed)))
    (and (equal (s260-port-values (s260-reset-observer-paths) (mv-nth 1 edge)) (s260-reset-zero-list))
         (equal (s260-port-values (s260-reset-observer-after) (mv-nth 2 edge)) '(1 0 0))))
  :hints (("Goal" :use (s260-measured-observer-register-reset s260-low-driving-agrees
                 s260-low-reset-clock s260-low-registers-reset-pin
                 (:instance s260-extended-high-agrees (prior (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed))))
                 (:instance s260-exact-integer-ports-denote (table (s260-instrumented-ports)) (paths (s260-reset-observer-paths))
                     (bindings *s260-reset-low-pins*) (words (s260-reset-zero-list)) (env (s260-driving-env prior 0 0 rx fixed)))
                 (:instance s260-exact-integer-ports-denote (table (s260-instrumented-ports)) (paths (s260-reset-observer-after))
                     (bindings *s260-register-reset-context*) (words '(1 0 0))
                     (env (s260-driving-env (mv-nth 0 (s260-service-half-clock prior 0 0 rx fixed)) 1 0 rx fixed))))
           :in-theory (union-theories '(s260-half-from-driving-env s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defun s260-zero-pins-p (paths sample)
  (if (endp paths) t (and (equal (s260-pin (car paths) sample) 0) (s260-zero-pins-p (cdr paths) sample))))
(defthmd s260-pin-in-quiet-set
  (implies (and (s260-zero-pins-p paths sample) (member-equal path paths)) (equal (s260-pin path sample) 0))
  :hints (("Goal" :induct (len paths) :in-theory (enable s260-zero-pins-p))))
(defthmd s260-lookup-zero-pin
  (implies (and (s260-zero-pins-p (s260-reset-observer-paths) pre) (member-equal path (s260-reset-observer-paths)))
           (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-reset-observer-paths)) (sample pre))))))

(defund s260-quiet-before-p (pre) (s260-zero-pins-p (cdr (s260-reset-observer-paths)) pre))
(defund s260-reset-bit-p (path) (if (member-equal path (cdr (s260-reset-observer-paths))) t nil))
(defund s260-reset-bits-p (paths) (subsetp-equal paths (cdr (s260-reset-observer-paths))))
(defthmd s260-zero-words-imply-quiet
  (implies (equal (s260-port-values paths sample) (repeat (len paths) 0))
           (s260-zero-pins-p paths sample))
  :hints (("Goal" :induct (len paths) :in-theory (enable s260-zero-pins-p s260-port-values s260-pin repeat))))
(defthmd s260-reset-bit-low
  (implies (and (s260-reset-bit-p path) (s260-quiet-before-p pre)) (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (cdr (s260-reset-observer-paths))) (sample pre))) :in-theory (enable s260-reset-bit-p s260-quiet-before-p))))
(defthmd s260-zero-sublist
  (implies (and (subsetp-equal paths all) (s260-zero-pins-p all pre))
    (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :induct (len paths) :in-theory (e/d (s260-port-values repeat s260-pin) (s260-zero-pins-p)))
          ("Subgoal *1/1" :use ((:instance s260-pin-in-quiet-set (paths all) (sample pre) (path (car paths)))))))
(defthmd s260-quiet-group-of-ports
  (implies (and (s260-reset-bits-p paths) (s260-quiet-before-p pre))
    (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all (cdr (s260-reset-observer-paths)))))
           :in-theory (enable s260-reset-bits-p s260-quiet-before-p))))
(defthmd s260-observer-post-values
  (implies (equal (s260-port-values (s260-reset-observer-after) post) '(1 0 0))
    (and (equal (s260-pin "uart_tx" post) 1)
         (equal (s260-pin '("core" "root" . "busy_q") post) 0)
         (equal (s260-pin '("core" "divider" . "busy_q") post) 0)))
  :hints (("Goal" :in-theory (enable s260-pin s260-reset-observer-after s260-port-values))))
(defthmd s260-observer-reset-path-head
  (and (consp (s260-reset-observer-paths)) (equal (car (s260-reset-observer-paths)) "rst_n"))
  :hints (("Goal" :in-theory (union-theories '((:e s260-reset-observer-paths) (:e consp) (:e car)) (theory 'minimal-theory)))))
(defthmd s260-reset-quiet-prefix
  (implies (s260-zero-pins-p (s260-reset-observer-paths) pre)
    (and (s260-zero-pins-p (cdr (s260-reset-observer-paths)) pre) (equal (s260-pin "rst_n" pre) 0)))
  :hints (("Goal" :expand ((s260-zero-pins-p (s260-reset-observer-paths) pre))
           :use ((:instance s260-observer-reset-path-head))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
(defthmd s260-quiet-reset-state
  (let ((edge (s260-instrumented-rise prior (list 0 rx) fixed)))
    (and (s260-quiet-before-p (mv-nth 1 edge))
         (equal (s260-pin "rst_n" (mv-nth 1 edge)) 0)
         (equal (s260-pin "uart_tx" (mv-nth 2 edge)) 1)
         (equal (s260-pin '("core" "root" . "busy_q") (mv-nth 2 edge)) 0)
         (equal (s260-pin '("core" "divider" . "busy_q") (mv-nth 2 edge)) 0)))
  :hints (("Goal" :use (s260-observer-reset-fields
            (:instance s260-zero-words-imply-quiet (paths (s260-reset-observer-paths))
                  (sample (mv-nth 1 (s260-instrumented-rise prior (list 0 rx) fixed))))
            (:instance s260-observer-post-values (post (mv-nth 2 (s260-instrumented-rise prior (list 0 rx) fixed)))))
           :in-theory (union-theories '(s260-quiet-before-p s260-reset-zero-list s260-reset-quiet-prefix) (theory 'minimal-theory)))))
(deftheory s260-observer-low-theory
  (union-theories '(s260-reset-bit-low s260-quiet-group-of-ports (:e s260-reset-bit-p) (:e s260-reset-bits-p)
     s260-core-pin (:e s260-bank-plane-ports) (:e s260-scalar-fetch-ports) (:e s260-common-enable) (:e repeat) (:e len)
     (:e take) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e endp) (:e eq) (:e eql) (:e atom) (:e equal)
     (:e assoc-equal) (:e binary-append) (:e binary-+) (:e string-append) (:e coerce) car-cons cdr-cons s260-observed-lane
     s260-scalar-write-gate endp atom) (theory 'minimal-theory)))
(defthmd s260-quiet-scalar-store
  (equal (s260-scalar-write-gate bank pc 0) 0)
  :hints (("Goal" :in-theory (enable s260-scalar-write-gate))))
(defthmd s260-all-local-rows-quiet-on-reset
  (implies (s260-quiet-before-p pre)
           (and (not (s260-local-bank-rows *s14-model-banks* t pre post))
                (not (s260-local-bank-rows *s14-model-banks* nil pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth)) (theory 's260-observer-low-theory))
           :do-not-induct t)))

(defthmd s260-all-cache-rows-quiet-on-reset
  (implies (and (s260-quiet-before-p pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
           :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-observer-low-theory)))))
(defthmd s260-tape-quiet-on-reset
  (implies (s260-quiet-before-p pre) (not (s260-tape-row writep pre post)))
  :hints (("Goal" :cases (writep) :in-theory (union-theories '(s260-tape-row) (theory 's260-observer-low-theory)))))
(defthmd s260-rom-quiet-on-reset
  (implies (s260-quiet-before-p pre) (not (s260-rom-rows pre post)))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-rows) (theory 's260-observer-low-theory)))))
(defthmd s260-reset-has-no-memory-effects
  (implies (and (s260-quiet-before-p pre) (booleanp writep)) (not (s260-source-access-rows writep pre post)))
  :hints (("Goal" :cases (writep) :use (s260-all-local-rows-quiet-on-reset)
           :in-theory (union-theories '(s260-source-access-rows s260-all-cache-rows-quiet-on-reset
                          s260-tape-quiet-on-reset s260-rom-quiet-on-reset booleanp (:e binary-append) (:e booleanp) (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory)))))
(defthmd s260-reset-has-no-arithmetic-issue
  (implies (and (s260-quiet-before-p pre) (equal (s260-pin '("core" "root" . "busy_q") post) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0))
           (equal (s260-issued-computation pre post) nil))
  :hints (("Goal" :in-theory (union-theories '(s260-issued-computation s260-engine-launch) (theory 's260-observer-low-theory)))))
(defthmd s260-reorder-empty
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles))))
(defthmd s260-observer-quiet-record
  (implies (and (s260-quiet-before-p pre) (equal (s260-pin "rst_n" pre) 0) (equal (s260-pin "uart_tx" post) 1)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0))
    (equal (s260-observe-source-edge pre post edge ghost) (list '(((:uart-tx . 1)) ((:reset))) nil)))
  :hints (("Goal" :in-theory (union-theories '(s260-observe-source-edge s260-reset-has-no-memory-effects
                 s260-tape-quiet-on-reset s260-reset-has-no-arithmetic-issue s260-reorder-empty (:e s260-effect-rows)
                 (:e s260-issue-events) s260-effect-rows s260-issue-events (:e len) (:e unary--) (:e s260-pin-word) (:e booleanp))
                                              (theory 's260-observer-low-theory)))))
(defthm stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
  (let ((sample (s260-instrumented-rise prior (list 0 rx) fixed)))
    (equal (s260-observe-source-edge (mv-nth 1 sample) (mv-nth 2 sample) edge ghost)
           (list '(((:uart-tx . 1)) ((:reset))) nil)))
  :hints (("Goal" :use (s260-quiet-reset-state (:instance s260-observer-quiet-record
                     (pre (mv-nth 1 (s260-instrumented-rise prior (list 0 rx) fixed)))
                     (post (mv-nth 2 (s260-instrumented-rise prior (list 0 rx) fixed)))))
           :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthmd s260-first-observed-reset
  (equal (car (s260-observed-trace (cons (list 0 rx) rest) prior fixed edge ghost)) '(((:uart-tx . 1)) ((:reset))))
  :hints (("Goal" :use (stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner)
           :expand ((s260-observed-trace (cons (list 0 rx) rest) prior fixed edge ghost))
           :in-theory (union-theories '(mv-nth (:e zp) car-cons cdr-cons endp atom (:e consp)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset
  (equal (car (s260-observed-from-reset history powerup)) '(((:uart-tx . 1)) ((:reset))))
  :hints (("Goal" :in-theory (union-theories '(s260-observed-from-reset s260-first-observed-reset) (theory 'minimal-theory))))
  :rule-classes nil)
