(in-package "SV")

(include-book "source-idle-invariant" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-command-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-memory" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Actual delayed state keys in the compiled service. All other state may be X.
(defund s260-parked-bits () '(((:var "busy" . 1) . 0) ((:var ("core" "divider" . "busy_q") . 1) . 0) ((:var ("core" "root" . "busy_q") . 1) . 0)))
(defund s260-parked-inputs () (cons '("clk" . 0) (cons '("rst_n" . 1) (s260-parked-bits))))
; The first work enable belongs to the service tape write port used by APPEND.
; The theorem below checks its identity and the count of the remaining enables.
(defund s260-parked-work () (append '("busy" "done" ("core" "divider" . "busy_q") ("core" "root" . "busy_q")) (cdr *s260-work-enable-paths*)))

; The next core busy bit can depend on START. Both iterative engines stay idle.
(defund s260-parked-next-exprs (bits next bindings)
  (s260-specialize-expressions (s260-raised-expressions (s260-key-rhses (strip-cars bits) next) next) bindings))
(defund s260-parked-gates (table bindings)
  (s260-specialize-expressions (s260-port-rhses '("clear" "start") table) bindings))
(defund s260-parked-transition (gates)
  (list (svex-call '?* (list (car gates) 0 (svex-call '?* (list (cadr gates) 1 0)))) 0 0))
(defund s260-parked-check (bits next table bindings)
  (and (s260-key-list-known (strip-cars bits) next) (s260-projected-paths-known-p '("clear" "start") table)
       (s260-four-state-list-equal-p (s260-parked-next-exprs bits next bindings)
         (s260-parked-transition (s260-parked-gates table bindings)))))
(defthmd s260-parked-logic-checked
  (and (s260-parked-check (s260-parked-bits) (car (s260-machine)) (s260-instrumented-ports) (s260-parked-inputs))
       (s260-next-bits-okp (s260-parked-bits) *s260-reset-low-pins* (car (s260-machine)))
       (s260-internal-keys-p (s260-parked-bits))
       (s260-exact-integer-ports-p (s260-parked-work) (s260-instrumented-ports) (s260-parked-inputs) (repeat (len (s260-parked-work)) 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-parked-check) (:e s260-parked-bits) (:e s260-machine) (:e car)
      (:e s260-instrumented-ports) (:e s260-parked-inputs) (:e s260-next-bits-okp) (:e s260-internal-keys-p)
      (:e s260-exact-integer-ports-p) (:e s260-parked-work) (:e repeat) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-parked-after-reset
  (implies (4vec-p rx)
    (s260-binding-agrees-p (s260-parked-bits) (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed))))
  :hints (("Goal" :use (s260-parked-logic-checked s260-low-driving-agrees
            (:instance s260-next-bits-follow (bits (s260-parked-bits)) (next (car (s260-machine))) (rst 0) (bindings *s260-reset-low-pins*)))
    :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-parked-sample-bindings
  (implies (s260-binding-agrees-p (s260-parked-bits) prior)
           (s260-binding-agrees-p (s260-parked-inputs) (s260-driving-env prior 0 1 rx fixed)))
  :hints (("Goal" :use (s260-parked-logic-checked
                (:instance s260-internal-bindings-see-prior (bits (s260-parked-bits)) (level 0) (rst 1)))
           :expand ((:free (bits env) (s260-binding-agrees-p (cons '("clk" . 0) bits) env))
                    (:free (bits env) (s260-binding-agrees-p (cons '("rst_n" . 1) bits) env)))
           :in-theory (e/d (s260-parked-inputs s260-driving-env svex-env-lookup) (s260-parked-bits s260-internal-keys-p s260-binding-agrees-p)))))
(defthmd s260-parked-gates-observed
  (implies (and (s260-binding-agrees-p bindings env) (s260-projected-paths-known-p '("clear" "start") table))
      (equal (svexlist-eval (s260-parked-gates table bindings) env) (s260-port-values '("clear" "start") (svex-alist-eval table env))))
  :hints (("Goal" :in-theory (union-theories '(s260-parked-gates s260-specialized-expressions-denote s260-projected-expressions-denote) (theory 'minimal-theory)))))
(defthmd s260-parked-transition-value
  (implies (and (consp gates) (consp (cdr gates)))
    (equal (svexlist-eval (s260-parked-transition gates) env)
           (list (4vec-?* (car (svexlist-eval gates env)) 0 (4vec-?* (cadr (svexlist-eval gates env)) 1 0)) 0 0)))
  :hints (("Goal" :expand ((svexlist-eval gates env) (svexlist-eval (cdr gates) env))
             :in-theory (union-theories '(s260-parked-transition s260-evaluate-array-?* svexlist-eval-of-cons svexlist-eval-nil
                s260-literal-word-evaluates (:e integerp) (:e svex-eval) car-cons cdr-cons endp atom) (theory 'minimal-theory)))))

(defthmd s260-parked-equation-denotes
  (implies (and (s260-parked-check bits next table bindings)
                (consp (cdr (s260-parked-gates table bindings)))
                (consp (s260-parked-gates table bindings))
                (s260-binding-agrees-p bindings (s260-driving-env prior 0 rst rx fixed)) (4vec-p rst) (4vec-p rx))
    (let* ((lo (s260-driving-env prior 0 rst rx fixed)) (hi (s260-driving-env (svex-alist-eval next lo) 1 rst rx fixed))
           (p (s260-port-values '("clear" "start") (svex-alist-eval table lo))))
      (equal (s260-key-values (strip-cars bits) (svex-alist-eval next hi))
             (list (4vec-?* (car p) 0 (4vec-?* (cadr p) 1 0)) 0 0))))
  :hints (("Goal" :use ((:instance s260-four-state-list-equal-denotes (xs (s260-parked-next-exprs bits next bindings))
                       (ys (s260-parked-transition (s260-parked-gates table bindings))) (env (s260-driving-env prior 0 rst rx fixed))))
        :in-theory (union-theories '(s260-parked-check s260-parked-next-exprs s260-parked-transition-value
                   s260-raised-expressions-denote s260-specialized-expressions-denote s260-parked-gates-observed s260-key-rhses-denote)
                   (theory 'minimal-theory)))))
(defthmd s260-parked-actual-gates
  (let ((g (s260-parked-gates (s260-instrumented-ports) (s260-parked-inputs)))) (and (consp g) (consp (cdr g))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-parked-gates) (:e s260-parked-inputs) (:e s260-instrumented-ports)
                     (:e consp) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-gates-are-sampled
  (equal (s260-port-values '("clear" "start") snap) (list (s260-pin "clear" snap) (s260-pin "start" snap)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))
(defthmd s260-parked-controls-after-rise
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (4vec-p rx) (s260-binding-agrees-p (s260-parked-bits) prior))
        (equal (s260-key-values (strip-cars (s260-parked-bits)) next)
             (list (4vec-?* (s260-pin "clear" pre) 0 (4vec-?* (s260-pin "start" pre) 1 0)) 0 0))))
  :hints (("Goal" :use (s260-parked-logic-checked s260-parked-sample-bindings s260-parked-actual-gates
                      (:instance s260-parked-equation-denotes (bits (s260-parked-bits)) (next (car (s260-machine)))
                            (table (s260-instrumented-ports)) (bindings (s260-parked-inputs)) (rst 1)))
                :in-theory (union-theories '(s260-gates-are-sampled s260-instrumented-rise mv-nth (:e 4vec-p) (:e zp)
                                  car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-parked-bits-when-zero
  (implies (equal (s260-key-values (strip-cars (s260-parked-bits)) env) '(0 0 0))
    (s260-binding-agrees-p (s260-parked-bits) env))
  :hints (("Goal" :in-theory (union-theories '(s260-key-values s260-binding-agrees-p (:e s260-parked-bits) (:e strip-cars)
       (:e car) (:e cdr) (:e svar-p) (:e consp) (:e endp) endp atom cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cancel-of-zero-busy
  (equal (4vec-?* clear 0 0) 0)
  :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 3vec-fix))))
(defthmd s260-parked-closed-without-start
  (b* (((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
      (implies (and (4vec-p rx) (s260-binding-agrees-p (s260-parked-bits) prior)
                    (equal (s260-pin "start" pre) 0))
               (s260-binding-agrees-p (s260-parked-bits) next)))
  :hints (("Goal" :use (s260-parked-controls-after-rise (:instance s260-parked-bits-when-zero
                 (env (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))))
        :in-theory (union-theories '(s260-cancel-of-zero-busy (:e 4vec-?*)) (theory 'minimal-theory)))))
(defthmd s260-parked-work-is-silent
 (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (s260-binding-agrees-p (s260-parked-bits) prior) (s260-zero-pins-p (s260-parked-work) pre)))
 :hints (("Goal" :use (s260-parked-logic-checked s260-parked-sample-bindings
         (:instance s260-exact-integer-ports-denote (paths (s260-parked-work)) (table (s260-instrumented-ports))
              (bindings (s260-parked-inputs)) (words (repeat (len (s260-parked-work)) 0)) (env (s260-driving-env prior 0 1 rx fixed)))
         (:instance s260-zero-words-imply-quiet (paths (s260-parked-work)) (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
         :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-tape-row-is-list
 (true-listp (s260-tape-row writep pre post))
 :hints (("Goal" :in-theory (enable s260-tape-row s260-observed-lane))))
(defthmd s260-append-null-of-list
 (implies (true-listp x) (equal (append x nil) x))
 :hints (("Goal" :induct (len x))))

(defund s260-parked-engines () '(("core" "root" . "busy_q") ("core" "divider" . "busy_q")))
(defthmd s260-parked-after-engines-checked
  (and (s260-projected-paths-known-p (s260-parked-engines) (s260-instrumented-ports))
       (equal (s260-specialize-expressions (s260-raised-expressions (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports))
                    (car (s260-machine))) (s260-parked-inputs)) '(0 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-parked-engines) (:e s260-parked-inputs) (:e s260-instrumented-ports)
        (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e s260-port-rhses) (:e s260-raised-expressions)
        (:e s260-specialize-expressions)) (theory 'minimal-theory)))))
(defthmd s260-parked-engines-after-clock
  (implies (and (4vec-p rx) (s260-binding-agrees-p (s260-parked-bits) prior))
    (equal (s260-port-values (s260-parked-engines) (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))) '(0 0)))
  :hints (("Goal" :use (s260-parked-sample-bindings s260-parked-after-engines-checked
            (:instance s260-specialized-expressions-denote (bindings (s260-parked-inputs))
              (xs (s260-raised-expressions (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports)) (car (s260-machine))))
              (env (s260-driving-env prior 0 1 rx fixed)))
            (:instance s260-raised-expressions-denote (xs (s260-port-rhses (s260-parked-engines) (s260-instrumented-ports))) (next (car (s260-machine))) (rst 1))
            (:instance s260-projected-expressions-denote (paths (s260-parked-engines)) (table (s260-instrumented-ports))
              (env (s260-driving-env (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 1 rx fixed)) 1 1 rx fixed))))
    :in-theory (union-theories '(s260-instrumented-rise s260-evaluate-list-of-integers (:e integer-listp)
                                 mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-parked-work-port-p (path) (member-equal path (s260-parked-work)))
(defund s260-parked-work-ports-p (paths) (subsetp-equal paths (s260-parked-work)))
(defthmd s260-parked-work-port-zero
  (implies (and (s260-parked-work-port-p path) (s260-zero-pins-p (s260-parked-work) pre)) (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths (s260-parked-work)) (sample pre)))
          :in-theory (enable s260-parked-work-port-p))))
(defthmd s260-parked-work-ports-zero
  (implies (and (s260-parked-work-ports-p paths) (s260-zero-pins-p (s260-parked-work) pre))
            (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all (s260-parked-work)))) :in-theory (enable s260-parked-work-ports-p))))
(deftheory s260-parked-observer-theory
  (union-theories '(s260-parked-work-port-zero s260-parked-work-ports-zero (:e s260-parked-work-port-p) (:e s260-parked-work-ports-p))
      (theory 's260-observer-low-theory)))
(defthmd s260-parked-local-rows
  (implies (s260-zero-pins-p (s260-parked-work) pre)
        (and (not (s260-local-bank-rows *s14-model-banks* t pre post)) (not (s260-local-bank-rows *s14-model-banks* nil pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth)) (theory 's260-parked-observer-theory))
           :do-not-induct t)))
(defthmd s260-parked-cache-rows
  (implies (and (s260-zero-pins-p (s260-parked-work) pre) (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
           :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal) (theory 's260-parked-observer-theory)))))
(defthmd s260-parked-rom-and-tape-reads
  (implies (s260-zero-pins-p (s260-parked-work) pre)
       (and (not (s260-rom-rows pre post)) (not (s260-tape-row nil pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row) (theory 's260-parked-observer-theory)))))
(defthmd s260-parked-only-tape-can-write
  (implies (s260-zero-pins-p (s260-parked-work) pre)
      (and (not (s260-source-access-rows nil pre post)) (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post))))
  :hints (("Goal" :use (s260-parked-local-rows s260-parked-rom-and-tape-reads)
           :in-theory (union-theories '(s260-source-access-rows s260-parked-cache-rows booleanp (:e binary-append) (:e booleanp)
                      (:e bitp) (:e member-equal) s260-append-null-of-list s260-tape-row-is-list binary-append endp atom) (theory 'minimal-theory)))))
(defthmd s260-parked-engine-end-signals
 (implies (equal (s260-port-values (s260-parked-engines) post) '(0 0))
      (and (equal (s260-pin '("core" "root" . "busy_q") post) 0) (equal (s260-pin '("core" "divider" . "busy_q") post) 0)))
 :hints (("Goal" :in-theory (enable s260-pin s260-parked-engines s260-port-values))))
(defthmd s260-parked-no-issue
  (implies (and (s260-zero-pins-p (s260-parked-work) pre) (equal (s260-port-values (s260-parked-engines) post) '(0 0)))
           (equal (s260-issued-computation pre post) nil))
  :hints (("Goal" :use (s260-parked-engine-end-signals)
                  :in-theory (union-theories '(s260-issued-computation s260-engine-launch) (theory 's260-parked-observer-theory)))))

(defthmd s260-parked-observer-record
  (implies (and (s260-zero-pins-p (s260-parked-work) pre)
                (equal (s260-port-values (s260-parked-engines) post) '(0 0))
                (equal (s260-pin "rst_n" pre) 1) (bitp (s260-pin "clear" pre)))
     (equal (mv-nth 0 (s260-observe-source-edge pre post edge ghost))
            (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil)))
                  (append (if (equal (s260-pin "clear" pre) 1) (list (list :invalidate edge)) nil)
                          (s260-effect-rows :write edge (s260-tape-row t pre post))))))
  :hints (("Goal" :use (s260-parked-only-tape-can-write s260-parked-no-issue)
           :cases ((equal (s260-pin "clear" pre) 1))
           :in-theory (union-theories '(s260-observe-source-edge bitp s260-reorder-empty
                 (:e s260-issue-events) (:e s260-effect-rows) take (:e take) (:e len) (:e unary--)
                 mv-nth (:e zp) car-cons cdr-cons acl2::inverse-of-+ (:type-prescription len)
                 binary-append s260-effect-rows s260-issue-events) (theory 's260-parked-observer-theory)))))

(defthm s260-parked-work-list-excludes-only-tape-write
  (and (equal (car *s260-work-enable-paths*) '("tape_ram" . "CEA"))
       (equal (len (cdr *s260-work-enable-paths*)) 570)
       (not (member-equal '("tape_ram" . "CEA") (s260-parked-work))))
  :rule-classes nil :hints (("Goal" :in-theory (union-theories '((:e s260-parked-work) (:e car) (:e cdr) (:e len) (:e member-equal)) (theory 'minimal-theory)))))
(defthmd s260-parked-released-reset-pin
  (implies (bitp rx) (equal (s260-pin "rst_n" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) 1))
  :hints (("Goal" :use ((:instance s260-actual-front-external-inputs (pins (list 1 rx)))
                 (:instance s260-front-control-indices (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-pin-in-both-machine-samples (path "rst_n") (pins (list 1 rx))))
           :in-theory (union-theories '((:e svar) (:e svex-lookup) (:e s260-machine) (:e bitp) (:e car) (:e cdr)
                       car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-before-start-only-clear-and-tape-write-can-produce-effects
 (b* (((mv next pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
   (implies (and (bitp rx) (s260-binding-agrees-p (s260-parked-bits) prior))
     (and (s260-zero-pins-p (s260-parked-work) pre)
          (not (s260-issued-computation pre post))
          (not (s260-source-access-rows nil pre post))
          (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post))
          (implies (equal (s260-pin "start" pre) 0) (s260-binding-agrees-p (s260-parked-bits) next))
          (implies (bitp (s260-pin "clear" pre))
               (equal (mv-nth 0 (s260-observe-source-edge pre post edge ghost))
                      (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil)))
                            (append (if (equal (s260-pin "clear" pre) 1) (list (list :invalidate edge)) nil)
                                    (s260-effect-rows :write edge (s260-tape-row t pre post)))))))))
 :hints (("Goal" :use (s260-parked-work-is-silent s260-parked-engines-after-clock s260-parked-closed-without-start
           s260-parked-released-reset-pin
           (:instance s260-parked-only-tape-can-write (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
              (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
           (:instance s260-parked-no-issue (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
              (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
           (:instance s260-parked-observer-record (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
              (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
        :in-theory (union-theories '(s260-bit-pins-are-four-state) (theory 'minimal-theory))))
 :rule-classes nil)
