(in-package "SV")

(include-book "source-running-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-command-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defconst *s260-fault-input-names* '("op" "issue" "store" "div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault" "exp_valid" "exp_fault" "exp_range"))
(defund s260-fault-input-paths () (s260-child-paths '("core") *s260-fault-input-names*))
(defund s260-fault-output-paths () '(("core" . "bad_issue") ("core" . "bad_result")))
(defund s260-source-fault-equations () (list (s14-node "bad_issue" 1 nil) (s14-node "bad_result" 1 nil)))
(defun s260-opcode-only-bindings (codes)
 (if (endp codes) nil (cons (list (cons "op" (car codes))) (s260-opcode-only-bindings (cdr codes)))))
(defun s260-slow-ok-bindings (op ready valid fault)
 (let ((k (cons "op" op)) (good (list (cons valid 1) (cons fault 0))))
    (list (list k '("issue" . 0) '("store" . 0)) (cons k (cons '("issue" . 0) good))
          (list k (cons ready 1) '("store" . 0)) (cons k (cons (cons ready 1) good)))))
(defund s260-nonfaulting-patterns ()
 (append (s260-opcode-only-bindings '(0 1 3 4 5 6 7 8 10 12 13 14))
         '((("issue" . 0) ("store" . 0)) (("op" . 2) ("issue" . 0)) (("op" . 2) ("exp_valid" . 1) ("exp_fault" . 0) ("exp_range" . 0)))
         (s260-slow-ok-bindings 9 "div_ready" "div_valid" "div_fault")
         (s260-slow-ok-bindings 11 "root_ready" "root_valid" "root_fault")))
(defun s260-checked-fault-patterns (patterns)
 (if (endp patterns) t
   (and (equal (s260-specialize-expressions (s260-source-fault-equations) (car patterns)) '(0 0))
        (s260-checked-fault-patterns (cdr patterns)))))
(defun s260-some-bindings-agree (patterns env)
 (and (consp patterns) (or (s260-binding-agrees-p (car patterns) env) (s260-some-bindings-agree (cdr patterns) env))))

(defthmd s260-certified-fault-patterns-on-source
 (and (s260-checked-fault-patterns (s260-nonfaulting-patterns))
      (s260-projected-circuit-okp (s260-fault-output-paths) (s260-fault-input-paths) *s260-fault-input-names*
                 (s260-source-fault-equations) (cadr (s260-machine)) '(("clk" . 0))))
 :hints (("Goal" :in-theory (union-theories '((:e s260-checked-fault-patterns) (:e s260-nonfaulting-patterns)
          (:e s260-projected-circuit-okp) (:e s260-fault-output-paths) (:e s260-fault-input-paths)
          (:e s260-source-fault-equations) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-matched-pattern-precludes-faults
 (implies (and (s260-checked-fault-patterns patterns) (s260-some-bindings-agree patterns env))
          (equal (svexlist-eval (s260-source-fault-equations) env) '(0 0)))
 :hints (("Goal" :induct (len patterns)
    :in-theory (union-theories '(s260-checked-fault-patterns s260-some-bindings-agree (:induction len) endp atom) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use ((:instance s260-specialized-expressions-denote (xs (s260-source-fault-equations)) (bindings (car patterns))))
      :expand ((s260-checked-fault-patterns patterns) (s260-some-bindings-agree patterns env))
      :in-theory (union-theories '(s260-evaluate-list-of-integers (:e integer-listp) endp atom) (theory 'minimal-theory)))))
(defund s260-required-unit-ready-p (pre)
  (b* ((op (s260-core-pin "op" pre)) (issue (s260-core-pin "issue" pre)) (store (s260-core-pin "store" pre)))
    (or (and (eql issue 0) (eql store 0))
        (member-equal op '(0 1 3 4 5 6 7 8 10 12 13 14))
        (case op
          (2 (or (eql issue 0) (and (eql (s260-core-pin "exp_valid" pre) 1) (eql (s260-core-pin "exp_fault" pre) 0)
                                     (eql (s260-core-pin "exp_range" pre) 0))))
          (9 (and (or (eql issue 0) (eql (s260-core-pin "div_ready" pre) 1))
                  (or (eql store 0) (and (eql (s260-core-pin "div_valid" pre) 1) (eql (s260-core-pin "div_fault" pre) 0)))))
          (11 (and (or (eql issue 0) (eql (s260-core-pin "root_ready" pre) 1))
                  (or (eql store 0) (and (eql (s260-core-pin "root_valid" pre) 1) (eql (s260-core-pin "root_fault" pre) 0)))))))))
(defthmd s260-unit-ready-matches-a-certified-pattern
 (implies (s260-required-unit-ready-p pre)
    (s260-some-bindings-agree (s260-nonfaulting-patterns)
      (pairlis$ *s260-fault-input-names* (s260-port-values (s260-fault-input-paths) pre))))
 :hints (("Goal" :do-not-induct t :in-theory (enable s260-required-unit-ready-p s260-core-pin s260-pin s260-some-bindings-agree
          s260-binding-agrees-p s260-port-values svex-env-lookup member-equal))))
(defthmd s260-fault-pin-values
 (equal (s260-port-values (s260-fault-output-paths) pre) (list (s260-core-pin "bad_issue" pre) (s260-core-pin "bad_result" pre)))
 :hints (("Goal" :in-theory (enable s260-core-pin s260-pin s260-port-values))))
(defthm stories260k-rtl-arithmetic-faults-are-excluded-by-the-selected-units-own-handshake
 (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
   (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (s260-required-unit-ready-p pre))
      (and (equal (s260-core-pin "bad_issue" pre) 0) (equal (s260-core-pin "bad_result" pre) 0))))
 :hints (("Goal" :use (s260-certified-fault-patterns-on-source
         (:instance s260-unit-ready-matches-a-certified-pattern (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
         (:instance s260-matched-pattern-precludes-faults (patterns (s260-nonfaulting-patterns))
                    (env (pairlis$ *s260-fault-input-names* (s260-port-values (s260-fault-input-paths) (mv-nth 1 (s260-service-rise prior pins fixed))))))
         (:instance s260-clocked-combinational-ports (outputs (s260-fault-output-paths)) (inputs (s260-fault-input-paths))
                     (locals *s260-fault-input-names*) (exprs (s260-source-fault-equations))))
     :in-theory (union-theories '(s260-fault-pin-values cons-equal (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-reset-and-cancel-are-service-wires
 (let ((pre (svex-alist-eval (cadr (s260-machine)) env)))
   (and (equal (s260-core-pin "rst_n" pre) (s260-pin "rst_n" pre))
        (equal (s260-core-pin "cancel" pre) (s260-pin "clear" pre))))
 :hints (("Goal" :in-theory (union-theories '(s260-core-pin s260-pin svex-env-lookup-of-svex-alist-eval (:e svar) (:e svex-lookup)
                (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-running-reset-and-cancel-contacts
 (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
   (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (and (equal (s260-core-pin "rst_n" pre) (car pins)) (equal (s260-core-pin "cancel" pre) (s260-pin "clear" pre)))))
 :hints (("Goal" :use (s260-rst-pin-follows-input)
   :in-theory (union-theories '(s260-service-rise s260-half-from-driving-env s260-reset-and-cancel-are-service-wires
                mv-nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-selected-unit-suffices-for-program-progress
 (let ((pre (mv-nth 1 (s260-service-rise prior pins fixed))))
   (implies (and (equal (car pins) 1) (bitp (cadr pins)) (equal (s260-pin "clear" pre) 0) (s260-required-unit-ready-p pre))
            (s260-compute-edge-permitted-p pre)))
 :hints (("Goal" :use (s260-running-reset-and-cancel-contacts
       stories260k-rtl-arithmetic-faults-are-excluded-by-the-selected-units-own-handshake)
    :in-theory (union-theories '(s260-compute-edge-permitted-p s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p)) (theory 'minimal-theory)))))
(defun s260-unit-compute-segment-p (history prior fixed)
 (if (endp history) t
   (b* ((p (car history)) ((mv next pre &) (s260-service-rise prior p fixed)))
    (and (equal (car p) 1) (bitp (cadr p)) (equal (s260-pin "clear" pre) 0) (s260-required-unit-ready-p pre)
         (or (endp (cdr history)) (not (equal (s260-core-pin "done" pre) 1)))
         (s260-unit-compute-segment-p (cdr history) next fixed)))))
(defthmd s260-unit-segment-suffices-for-schedule
 (implies (s260-unit-compute-segment-p history prior fixed) (s260-compute-segment-p history prior fixed))
 :hints (("Goal" :induct (s260-unit-compute-segment-p history prior fixed)
    :in-theory (union-theories '(s260-unit-compute-segment-p s260-compute-segment-p s260-selected-unit-suffices-for-program-progress
       endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-each-running-clock-follows-the-schedule-with-only-the-selected-engine-conditions
 (let ((initial (acl2::m5d-logical-cursor (s260-saved-cursor prior fixed)))
       (final (acl2::m5d-logical-cursor (s260-saved-cursor (s260-state-after-pins history prior fixed) fixed))))
  (implies (and (s14-progress-domain (s260-saved-cursor prior fixed)) (s260-unit-compute-segment-p history prior fixed))
     (and (equal final (s260-program-after-clocks (len history) initial))
          (equal (acl2::m5d-clock-budget final) (- (acl2::m5d-clock-budget initial) (len history))))))
 :hints (("Goal" :use (s260-unit-segment-suffices-for-schedule stories260k-rtl-uninterrupted-compute-prefix-follows-the-reference-schedule)
    :in-theory (theory 'minimal-theory))) :rule-classes nil)
