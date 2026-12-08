(in-package "SV")

(include-book "source-first-step-commit-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; Check the monitored enables at every covered interior age.

; Exclude the fetch, issue and retirement ages for both slot lengths.
(defund s260-quiet-running-clock-age-p (age)
  (and (natp age) (< 2 age) (< age 127) (not (equal age 7))))

(defund s260-busy-core-at-age (age)
  (list (cons '(:var "busy" . 1) 1) (cons '(:var ("core" . "age") . 1) age)))

(defund s260-mid-slot-work-is-disabled (age)
  (s260-exact-integer-ports-p *s260-work-enable-paths* (s260-instrumented-ports)
    (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age))
    (repeat (len *s260-work-enable-paths*) 0)))

(defun s260-mid-slot-ages-checked (n)
  (if (zp n) t
    (and (or (not (s260-quiet-running-clock-age-p (1- n))) (s260-mid-slot-work-is-disabled (1- n)))
         (s260-mid-slot-ages-checked (1- n)))))

(defthmd s260-index-in-checked-quiet-clock-ages
  (implies (and (s260-mid-slot-ages-checked n) (natp age) (s260-quiet-running-clock-age-p age) (< age (nfix n)))
           (s260-mid-slot-work-is-disabled age))
  :hints (("Goal" :induct (s260-mid-slot-ages-checked n)
           :in-theory (union-theories '(s260-mid-slot-ages-checked natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal age (1- n)))
           :in-theory (union-theories '(s260-mid-slot-ages-checked natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-all-middle-ages-disable-the-full-observer-port-list
  (implies (s260-quiet-running-clock-age-p age)
           (s260-mid-slot-work-is-disabled age))
  :hints (("Goal" :use ((:instance s260-index-in-checked-quiet-clock-ages (n 127)))
           :in-theory (union-theories '(s260-quiet-running-clock-age-p (:e nfix) (:e s260-mid-slot-ages-checked))
                                      (theory 'minimal-theory)))))

; Read busy and age from the compiled source state and the actual rising-edge sample.

(defconst *s260-busy-age-keys* '((:var "busy" . 1) (:var ("core" . "age") . 1)))
(defconst *s260-busy-age-ports* '("busy" ("core" . "age")))

(defthmd s260-busy-and-age-key-successors-crop-to-their-declared-widths
  (b* ((next (car (s260-machine))) (xs (s260-key-rhses *s260-busy-age-keys* next)))
    (and (s260-key-list-known *s260-busy-age-keys* next)
         (equal xs (list (list 'concat 1 (nth 2 (car xs)) 0)
                         (list 'concat 7 (nth 2 (cadr xs)) 0)))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-key-list-known) (:e s260-key-rhses)
                          (:e s260-machine) (:e car) (:e cdr) (:e equal) (:e nth))
                                      (theory 'minimal-theory)))))

(defthmd s260-cropping-the-same-four-state-width-twice-is-idempotent
  (implies (natp width) (equal (4vec-concat width (4vec-concat width word 0) 0)
                            (4vec-concat width word 0)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec
                                    2vec-p 2vec->val logapp))))

(defthmd s260-evaluating-the-busy-and-age-successor-widths
  (equal (svexlist-eval (list (list 'concat 1 busy 0) (list 'concat 7 age 0)) env)
         (list (4vec-concat 1 (svex-eval busy env) 0)
               (4vec-concat 7 (svex-eval age env) 0)))
  :hints (("Goal" :expand ((:free (x env) (svex-eval (list 'concat 1 x 0) env))
                             (:free (x env) (svex-eval (list 'concat 7 x 0) env)))
           :in-theory (e/d (svexlist-eval svex-apply svex-kind svex-call->fn svex-call->args
                            s260-literal-word-evaluates)
                           (4vec-concat svex-eval)))))

(defund s260-busy-age-state-is-cropped (prior)
  (b* (((list busy age) (s260-key-values *s260-busy-age-keys* prior)))
    (and (equal (4vec-concat 1 busy 0) busy)
         (equal (4vec-concat 7 age 0) age))))

(defthmd s260-each-successor-state-crops-the-saved-busy-and-age
  (s260-busy-age-state-is-cropped (svex-alist-eval (car (s260-machine)) env))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-busy-and-age-key-successors-crop-to-their-declared-widths
                 (:instance s260-key-rhses-denote (keys *s260-busy-age-keys*) (eqs (car (s260-machine)))))
           :in-theory (union-theories '(s260-busy-age-state-is-cropped
                         s260-evaluating-the-busy-and-age-successor-widths
                         s260-cropping-the-same-four-state-width-twice-is-idempotent
                         (:e natp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-busy-age-ports-are-the-two-saved-key-slices
  (b* ((table (s260-instrumented-ports)) (bindings '(("clk" . 0) ("rst_n" . 1))))
    (and (s260-projected-paths-known-p *s260-busy-age-ports* table)
         (s260-internal-keys-p (s260-busy-core-at-age 0))
         (equal (s260-specialize-expressions (s260-port-rhses *s260-busy-age-ports* table) bindings)
                '((concat 1 (:var "busy" . 1) 0) (concat 7 (:var ("core" . "age") . 1) 0)))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p)
                         (:e s260-specialize-expressions) (:e s260-port-rhses) (:e s260-busy-core-at-age)
                         (:e s260-internal-keys-p) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-the-busy-age-slice-expressions-sample-the-key-widths
  (b* (((list busy age) (s260-key-values *s260-busy-age-keys* env)))
    (equal (svexlist-eval '((concat 1 (:var "busy" . 1) 0) (concat 7 (:var ("core" . "age") . 1) 0)) env)
           (list (4vec-concat 1 busy 0) (4vec-concat 7 age 0))))
  :hints (("Goal" :in-theory (e/d (s260-key-values svexlist-eval svex-eval svex-apply)
                                  (4vec-concat svex-env-lookup)))))

(defthmd s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (lo (s260-driving-env prior 0 1 rx fixed)))
    (implies (s260-busy-age-state-is-cropped lo)
             (equal (s260-port-values *s260-busy-age-ports* pre)
                    (s260-key-values *s260-busy-age-keys* lo))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-busy-age-ports-are-the-two-saved-key-slices
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-port-rhses *s260-busy-age-ports* (s260-instrumented-ports)))
                   (bindings '(("clk" . 0) ("rst_n" . 1))) (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-projected-expressions-denote (table (s260-instrumented-ports))
                   (paths *s260-busy-age-ports*) (env (s260-driving-env prior 0 1 rx fixed))))
           :in-theory (union-theories '(s260-instrumented-rise s260-busy-age-state-is-cropped
                         s260-the-busy-age-slice-expressions-sample-the-key-widths s260-key-values endp atom
                         mv-nth (:e zp) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-busy-age-sample-values-supply-the-interior-clock-bindings
  (implies (and (natp age) (equal (s260-key-values *s260-busy-age-keys* env) (list 1 age)))
           (s260-binding-agrees-p (s260-busy-core-at-age age) env))
  :hints (("Goal" :in-theory (union-theories '(s260-busy-core-at-age s260-key-values s260-binding-agrees-p natp
                          (:e svar-p) (:e consp) endp atom cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-middle-clock-of-a-busy-core-disables-all-observed-work
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (lo (s260-driving-env prior 0 1 rx fixed)))
    (implies (and (s260-busy-age-state-is-cropped lo)
                  (s260-quiet-running-clock-age-p age)
                  (equal (s260-port-values *s260-busy-age-ports* pre) (list 1 age)))
             (s260-zero-pins-p *s260-work-enable-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
                 s260-all-middle-ages-disable-the-full-observer-port-list
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-the-busy-age-sample-values-supply-the-interior-clock-bindings
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-exact-integer-ports-denote (paths *s260-work-enable-paths*)
                   (table (s260-instrumented-ports))
                   (bindings (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age)))
                   (words (repeat (len *s260-work-enable-paths*) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zero-words-imply-quiet
                   (paths *s260-work-enable-paths*) (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise s260-mid-slot-work-is-disabled
                         s260-quiet-running-clock-age-p s260-identity-bindings-append (:e true-listp)
                         mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Relate the reference clock and the measured source clock at an interior age.

(defthmd s260-the-reference-has-no-effects-on-an-interior-clock
  (b* (((mv & effects commit) (acl2::tp-engine rom s)) (age (acl2::tp-get :age s)))
    (implies (and (acl2::m5d-engine-valid rom s)
                  (natp age) (< 2 age) (not (equal age (1- (acl2::tp-slot (car (acl2::m5d-inflight rom s)))))))
             (and (not effects) (not commit))))
  :hints (("Goal" :do-not '(preprocess) :do-not-induct t
           :in-theory (union-theories '(acl2::m5d-engine-valid acl2::tp-engine acl2::m5d-inflight
                         nfix natp zp eql mv-nth (:e binary-+) (:e zp) (:e equal) (:e consp) (:e eql)
                         (:e car) (:e cdr) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-instrumented-edge-crops-the-saved-busy-and-age
  (s260-busy-age-state-is-cropped (mv-nth 0 (s260-instrumented-rise prior pins fixed)))
  :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-each-successor-state-crops-the-saved-busy-and-age
                         mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
  (equal (s260-key-values *s260-busy-age-keys* (s260-driving-env prior 0 1 rx fixed))
         (s260-key-values *s260-busy-age-keys* prior))
  :hints (("Goal" :use (s260-released-busy-age-ports-are-the-two-saved-key-slices
                       (:instance s260-internal-key-sees-prior (key '(:var "busy" . 1)) (level 0) (rst 1))
                       (:instance s260-internal-key-sees-prior (key '(:var ("core" . "age") . 1)) (level 0) (rst 1)))
           :in-theory (union-theories '(s260-key-values s260-internal-keys-p s260-busy-core-at-age member-equal
                         (:e consp) (:e svar-p) (:e equal) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-observed-age-is-the-fourth-cursor-field
  (equal (s260-port-values *s260-busy-age-ports* pre)
         (list (s260-pin "busy" pre) (nth 3 (s260-port-values (s260-cursor-outputs t) pre))))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-cursor-outputs nth))))

(defthmd s260-middle-clock-samples-the-live-reference-age
  (b* ((p (list 1 rx)) ((mv & pre &) (s260-instrumented-rise prior p fixed)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (equal (s260-port-values *s260-busy-age-ports* pre)
                    (list 1 (acl2::tp-get :age s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-samples-the-saved-busy-and-sending-bits
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-observed-age-is-the-fourth-cursor-field
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx)))
                 (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
                 (:instance s260-measured-counters-identify-the-model-instruction (q (s260-saved-cursor prior fixed))))
           :expand ((nth 0 (s260-saved-cursor prior fixed)))
           :in-theory (union-theories '(s260-core-matches-running-model
                         (:e s260-cursor-outputs) (:e s260-projected-paths-known-p)
                         (:e s260-machine) (:e equal) (:e car) (:e cdr) car-cons cdr-cons
                         s260-run-nth-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-cycle-has-no-effects-on-an-interior-running-clock
  (b* (((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       (age (acl2::tp-get :age s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) (natp age) (< 2 age)
                  (not (equal age (1- (acl2::tp-slot (car (acl2::m5d-inflight rom s)))))))
             (and (not effects) (not commit) (not (acl2::tp-get :tx next)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 s260-reference-engine-commutes-with-serial-fields s260-reference-enqueues-no-bytes-before-commit
                 (:instance s260-the-reference-has-no-effects-on-an-interior-clock (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field
                         acl2::tp-slot member-equal (:e eq) (:e equal) (:e binary-+) (:e unary--) endp atom)
                                      (theory 'minimal-theory)))))

; Exclude a spurious arithmetic launch when the request is disabled.

(defthmd s260-the-quiet-unit-has-a-busy-equation-and-it-is-zero
  (implies (member-eq engine '(:root :divider))
           (and (consp (cdr (s260-arithmetic-eqs engine)))
                (equal (s260-specialize-expressions (list (cadr (s260-arithmetic-eqs engine)))
                                                   '(("busy_q" . 0) ("request_valid_i" . 0))) '(0))))
  :hints (("Goal" :cases ((eq engine :root))
           :in-theory (union-theories '(member-equal endp atom eq (:e consp) (:e equal) car-cons cdr-cons
                         (:e s260-arithmetic-eqs) (:e car) (:e cdr) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory)))))

(defthmd s260-quiet-unit-busy-inputs-bind-the-engine-evaluation
  (implies (and (member-eq engine '(:root :divider)) (equal (car regs) 0))
           (s260-binding-agrees-p '(("busy_q" . 0) ("request_valid_i" . 0))
                                  (s260-engine-edge-env engine regs rst cut 0 x d consume)))
  :hints (("Goal" :cases ((eq engine :root))
           :in-theory (enable s260-engine-edge-env s260-arithmetic-input-names svex-env-lookup
                              s260-binding-agrees-p))))

(defthmd s260-nonempty-svexlist-evaluation-starts-with-the-first-expression
  (implies (consp xs)
           (equal (car (svexlist-eval xs env)) (svex-eval (car xs) env)))
  :hints (("Goal" :expand ((svexlist-eval xs env))
           :in-theory (union-theories '(endp atom car-cons) (theory 'minimal-theory)))))

(defthmd s260-one-clock-without-a-request-keeps-an-idle-engine-stopped
  (implies (and (member-eq engine '(:root :divider)) (equal (car regs) 0))
           (equal (cadr (s260-engine-edge engine regs rst cut 0 x d consume)) 0))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-quiet-unit-has-a-busy-equation-and-it-is-zero s260-quiet-unit-busy-inputs-bind-the-engine-evaluation
                 (:instance s260-specialized-expressions-denote
                   (xs (list (cadr (s260-arithmetic-eqs engine))))
                   (bindings '(("busy_q" . 0) ("request_valid_i" . 0)))
                   (env (s260-engine-edge-env engine regs rst cut 0 x d consume))))
           :in-theory (union-theories '(s260-cdr-of-engine-edge s260-nonempty-svexlist-evaluation-starts-with-the-first-expression
                         svexlist-eval-of-cons svexlist-eval-nil s260-literal-word-evaluates
                         (:e consp) (:e equal) (:e integerp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-engine-cannot-launch-on-a-released-clock-without-its-request
  (b* ((pins (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (path (append (s260-arithmetic-prefix engine) "busy_q")))
    (implies (and (member-eq engine '(:root :divider)) (bitp rx)
                  (bitp (car (s260-saved-engine engine prior fixed)))
                  (equal (s260-engine-pin engine "request_valid_i" pre) 0))
             (not (s260-engine-launch path engine pre post))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-live-unit-busy-on-each-side
                 (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx)))
                 (:instance s260-saved-unit-on-source-edge (pins (list 1 rx)))
                 (:instance s260-one-clock-without-a-request-keeps-an-idle-engine-stopped
                   (regs (s260-saved-engine engine prior fixed)) (rst 1)
                   (cut (s260-engine-pin engine "cancel_i" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (x (s260-unit-x engine (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (d (s260-engine-pin engine "request_denominator_i" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                   (consume (s260-engine-pin engine "response_ready_i" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-engine-pin s260-engine-launch bitp eql
                         (:e bitp) (:e eql) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-clock-with-disabled-work-cannot-issue-or-launch
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (s260-zero-pins-p (s260-cancel-pre-paths) pre)
                  (bitp (car (s260-saved-engine :root prior fixed)))
                  (bitp (car (s260-saved-engine :divider prior fixed))))
             (not (s260-issued-computation pre post))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request (engine :root))
                 (:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request (engine :divider)))
           :in-theory (union-theories '(s260-issued-computation s260-engine-pin
                         (:e s260-arithmetic-prefix) (:e member-equal))
                                      (theory 's260-no-work-theory)))))

; Derive the observer record from the measured source and admit it under V2.

(defthmd s260-released-no-work-clock-has-no-program-effects
  (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
       ((mv record next-ghost) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (bitp rx) (s260-zero-pins-p (s260-cancel-pre-paths) pre)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "busy" pre) 1) (not (equal (s260-core-pin "age" pre) 0))
                  (bitp (car (s260-saved-engine :root prior fixed)))
                  (bitp (car (s260-saved-engine :divider prior fixed))))
             (and (equal record (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil))) nil))
                  (equal next-ghost (list (car ghost) (append (cadr ghost) nil))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-clock-with-disabled-work-cannot-issue-or-launch)
           :in-theory (union-theories '(s260-observe-source-edge s260-disabled-memory-ports-have-no-rows
                         s260-disabled-tape-and-rom-have-no-rows s260-reorder-empty
                         (:e s260-effect-rows) (:e s260-issue-events) s260-effect-rows s260-issue-events
                         (:e len) (:e unary--) (:e booleanp) mv-nth (:e zp) (:e binary-+) (:e take) binary-append)
                                      (theory 's260-no-work-theory)))))

(defthmd s260-age-and-busy-are-the-two-observed-fields
  (equal (s260-port-values *s260-busy-age-ports* pre)
         (list (s260-pin "busy" pre) (s260-core-pin "age" pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin))))

(defthmd s260-observer-pin-list-remains-quiet-after-adding-a-zero-pin
  (implies (and (equal (s260-pin path pre) 0) (s260-zero-pins-p paths pre))
           (s260-zero-pins-p (cons path paths) pre))
  :hints (("Goal" :expand ((s260-zero-pins-p (cons path paths) pre))
           :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-quiet-work-and-done-are-the-observer-disable-condition
  (implies (and (s260-zero-pins-p *s260-work-enable-paths* pre) (equal (s260-pin "done" pre) 0))
           (s260-zero-pins-p (s260-cancel-pre-paths) pre))
  :hints (("Goal" :use ((:instance s260-observer-pin-list-remains-quiet-after-adding-a-zero-pin
                          (path "done") (paths *s260-work-enable-paths*)))
           :in-theory (union-theories '(s260-cancel-pre-paths) (theory 'minimal-theory)))))

; Establish the required state properties on the reached first-STEP prefix.

(defthmd s260-cropped-busy-and-age-are-preserved-through-any-following-pins
  (implies (s260-busy-age-state-is-cropped prior)
           (s260-busy-age-state-is-cropped (s260-state-after-pins pins prior fixed)))
  :hints (("Goal" :induct (s260-state-after-pins pins prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-every-instrumented-edge-crops-the-saved-busy-and-age
                         endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-origin-and-every-later-prefix-have-cropped-busy-and-age
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (s260-busy-age-state-is-cropped
             (s260-state-after-pins segment launched (s260-source-configuration))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-every-instrumented-edge-crops-the-saved-busy-and-age
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-cropped-busy-and-age-are-preserved-through-any-following-pins
                   (prior launched) (pins segment) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory)))))

(defund s260-engine-busy-ports-are-binary (prior fixed)
  (and (bitp (car (s260-saved-engine :root prior fixed)))
       (bitp (car (s260-saved-engine :divider prior fixed)))))

(defthmd s260-a-typed-slot-state-has-a-binary-engine-busy-bit
  (implies (and (s260-typed-idle-unit engine cold) (member-eq engine '(:root :divider)))
           (bitp (car (s260-slot-registers-at-age engine age x d cold))))
  :hints (("Goal" :cases ((eq engine :root)) :do-not-induct t
           :in-theory (e/d (s260-slot-registers-at-age s14-div-slot-state s14-root-slot-state
                            s14-div-work s14-root-work s14-div-answer s14-root-answer
                            s260-typed-idle-arithmetic-has-zero-busy)
                           (s14-div-digits s14-root-digits s260-typed-idle-unit)))))

(defthmd s260-unit-following-an-iterative-transaction-has-a-binary-busy
  (implies (s260-unit-follows-transaction prior fixed tx age cold)
           (bitp (car (s260-saved-engine (s260-transaction-engine tx) prior fixed))))
  :hints (("Goal" :use ((:instance s260-a-typed-slot-state-has-a-binary-engine-busy-bit
                         (engine (s260-transaction-engine tx)) (x (s260-transaction-request-value tx))
                         (d (s260-transaction-request-denominator tx))))
           :in-theory (union-theories '(s260-unit-follows-transaction s260-transaction-engine
                         member-equal (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm s260-each-reached-instruction-prefix-keeps-both-engine-busy-bits-binary
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (prior (s260-state-after-pins segment launched fixed))
      (s (s260-reference-after-pins segment origin rom running)) (edge (+ origin (len segment))) (tx (acl2::m5d-inflight rom s))
      (size (acl2::tp-slot (car tx))) (n (len slot)) (after (s260-state-after-pins slot prior fixed))
     )
  (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
      (s260-matching-running-prefix-p segment launched fixed origin rom running) (s260-core-matches-running-model prior fixed s rom)
      (s260-idle-arithmetic-units-p prior fixed) (equal (acl2::tp-get :age s) 0) (<= n size)
      (acl2::tp-pins-p slot) (s260-compute-segment-p slot prior fixed) (s260-model-without-cancel slot edge rom s))
   (s260-engine-busy-ports-are-binary after fixed)))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq (car (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running))) :div) (eq (car (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running))) :isqrt))
    :use ((:instance s260-aligned-engine-has-a-plan (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom (s260-trained-tensors)))
          (:instance s260-current-instruction-begins-in-its-control-position (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (rom (s260-trained-tensors)))
          (:instance s260-each-permitted-segment-is-released-and-has-no-clear (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed (s260-source-configuration)))
          s260-iterative-slot-operations-at-the-origin
          (:instance s260-unit-following-an-iterative-transaction-has-a-binary-busy
            (age (len slot))
            (prior (s260-state-after-pins slot (s260-state-after-pins segment launched (s260-source-configuration)) (s260-source-configuration)))
            (fixed (s260-source-configuration))
            (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
            (cold (s260-saved-engine
                    (s260-transaction-engine (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                    (s260-state-after-pins segment launched (s260-source-configuration)) (s260-source-configuration))))
          (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration))) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len segment))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running))) (age 0) (engine :root))
          (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration))) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len segment))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment origin (s260-trained-tensors) running))) (age 0) (engine :divider)))
    :in-theory (union-theories '(s260-engine-busy-ports-are-binary s260-idle-arithmetic-units-p s260-slot-control-position s260-engine-operation s260-transaction-engine
        s260-offset-zero-at-any-slot-length s260-typed-idle-arithmetic-has-zero-busy acl2::tp-slot member-equal eq eql endp atom
        (:e equal) (:e bitp) (:e natp) (:e car) (:e cdr) (:e consp) (:e member-equal)) (theory 'minimal-theory)))) :rule-classes nil)

(defthm s260-within-the-final-slot-both-engine-busy-bits-are-binary
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (all (append segment following))
     (here (s260-state-after-pins segment launched fixed)) (s (s260-reference-after-pins segment origin rom running))
     (n (s260-next-instruction-size segment origin rom running))
     (end (s260-state-after-pins all launched fixed)))
  (implies (and (s260-first-run-origin-p history rx powerup launched running origin) (true-listp segment)
                   (s260-matching-running-prefix-p all launched fixed origin rom running) (s260-ready-slot-entry here fixed rom s) (<= (len following) n))
           (s260-engine-busy-ports-are-binary end fixed)))
 :hints (("Goal" :do-not '(preprocess)
   :use (s260-first-run-origin-is-a-ready-slot-entry
      (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix (a segment) (b following)
                                 (prior launched) (fixed (s260-source-configuration)) (edge origin) (rom (s260-trained-tensors)) (s running))
      (:instance s260-each-reached-instruction-prefix-keeps-both-engine-busy-bits-binary (slot following)))
   :in-theory (union-theories '(s260-ready-slot-entry s260-state-after-two-pin-segments
                          s260-matching-running-prefix-p s260-next-instruction-size
                          (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)
(defthm s260-binary-engine-busy-induction-on-the-entire-first-run
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (all (append segment following))
     (here (s260-state-after-pins segment launched fixed)) (s (s260-reference-after-pins segment origin rom running))
      (end (s260-state-after-pins all launched fixed)))
  (implies (and (s260-first-run-origin-p history rx powerup launched running origin) (true-listp segment)
                   (s260-matching-running-prefix-p all launched fixed origin rom running) (s260-ready-slot-entry here fixed rom s))
           (s260-engine-busy-ports-are-binary end fixed)))
 :hints (("Goal" :induct (s260-instruction-history-induct following segment origin (s260-trained-tensors) running)
                :in-theory (union-theories '(s260-instruction-history-induct) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (s260-advancing-to-the-next-complete-slot-keeps-a-ready-entry) :in-theory (theory 'minimal-theory))
    ("Subgoal *1/1" :use (s260-within-the-final-slot-both-engine-busy-bits-are-binary) :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defthmd s260-all-matching-first-run-prefixes-have-binary-engine-busy-bits
  (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                (s260-matching-running-prefix-p segment launched (s260-source-configuration)
                                                origin (s260-trained-tensors) running))
           (s260-engine-busy-ports-are-binary
             (s260-state-after-pins segment launched (s260-source-configuration))
             (s260-source-configuration)))
  :hints (("Goal" :use (s260-first-run-origin-is-a-ready-slot-entry
                        (:instance s260-binary-engine-busy-induction-on-the-entire-first-run
                                    (segment nil) (following segment)))
           :expand ((:free (prior fixed) (s260-state-after-pins nil prior fixed))
                    (:free (edge rom s) (s260-reference-after-pins nil edge rom s))
                    (append nil segment))
           :in-theory (union-theories '((:e true-listp) (:e consp) (:e endp) endp atom)
                                      (theory 'minimal-theory)))))

; At age 7 a fast instruction can retire, but a long instruction is still running.

; Use the program counter to distinguish a long instruction from fast writeback.

(defund s260-iterative-site-p (pc)
  (and (natp pc) (< pc 104)
       (member-eq (car (s260-address-instruction pc)) '(:div :isqrt))))

(defconst *s260-pc-key* '(:var ("core" . "pc") . 1))
(defconst *s260-pc-port-list* '(("core" . "pc")))

(defund s260-busy-core-at-age7-and-site (pc)
  (cons (cons *s260-pc-key* pc) (s260-busy-core-at-age 7)))

(defund s260-iterative-age7-work-is-disabled (pc)
  (s260-exact-integer-ports-p *s260-work-enable-paths* (s260-instrumented-ports)
    (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age7-and-site pc))
    (repeat (len *s260-work-enable-paths*) 0)))

(defun s260-iterative-age7-sites-checked (n)
  (if (zp n) t
    (and (or (not (s260-iterative-site-p (1- n))) (s260-iterative-age7-work-is-disabled (1- n)))
         (s260-iterative-age7-sites-checked (1- n)))))

(defthmd s260-an-iterative-site-in-the-checked-range-has-no-age7-work
  (implies (and (s260-iterative-age7-sites-checked n) (natp pc)
                (s260-iterative-site-p pc) (< pc (nfix n)))
           (s260-iterative-age7-work-is-disabled pc))
  :hints (("Goal" :induct (s260-iterative-age7-sites-checked n)
           :in-theory (union-theories '(s260-iterative-age7-sites-checked natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-iterative-age7-sites-checked natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-all-iterative-sites-disable-the-full-observer-port-list-at-age7
  (implies (s260-iterative-site-p pc)
           (s260-iterative-age7-work-is-disabled pc))
  :hints (("Goal" :use ((:instance s260-an-iterative-site-in-the-checked-range-has-no-age7-work
                                  (n 104)))
           :in-theory (union-theories '(s260-iterative-site-p (:e nfix)
                                       (:e s260-iterative-age7-sites-checked))
                                      (theory 'minimal-theory)))))


; Connect the physical PC equation to the raw saved key.

(defthmd s260-pc-successor-list-is-an-eight-bit-expression
  (b* ((next (car (s260-machine)))
       (key (list *s260-pc-key*))
       (rhs (car (s260-key-rhses key next))))
    (and (s260-key-list-known key next)
         (equal (s260-key-rhses key next) (list (list 'concat 8 (nth 2 rhs) 0)))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-key-list-known) (:e s260-key-rhses)
                          (:e s260-machine) (:e car) (:e cdr) (:e equal) (:e nth))
                                        (theory 'minimal-theory)))))

(defthmd s260-evaluate-an-eight-bit-svex-slice
  (equal (svexlist-eval (list (list 'concat 8 rhs 0)) env)
         (list (4vec-concat 8 (svex-eval rhs env) 0)))
  :hints (("Goal" :expand ((:free (x env) (svex-eval (list 'concat 8 x 0) env)))
           :in-theory (e/d (svexlist-eval svex-apply svex-kind svex-call->fn svex-call->args
                            s260-literal-word-evaluates)
                           (4vec-concat svex-eval)))))

(defund s260-pc-key-is-cropped (prior)
  (let ((pc (car (s260-key-values (list *s260-pc-key*) prior))))
    (equal (4vec-concat 8 pc 0) pc)))

(defthmd s260-next-pc-key-is-cropped
  (s260-pc-key-is-cropped (svex-alist-eval (car (s260-machine)) env))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-pc-successor-list-is-an-eight-bit-expression
                 (:instance s260-key-rhses-denote
                   (keys (list *s260-pc-key*)) (eqs (car (s260-machine)))))
           :in-theory (union-theories '(s260-pc-key-is-cropped s260-evaluate-an-eight-bit-svex-slice
                         s260-cropping-the-same-four-state-width-twice-is-idempotent
                         (:e natp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-instrumented-edge-crops-the-saved-pc
  (s260-pc-key-is-cropped (mv-nth 0 (s260-instrumented-rise prior pins fixed)))
  :hints (("Goal" :in-theory (union-theories '(s260-instrumented-rise s260-next-pc-key-is-cropped
                         mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-pc-cropping-is-preserved-through-any-following-pins
  (implies (s260-pc-key-is-cropped prior)
           (s260-pc-key-is-cropped (s260-state-after-pins pins prior fixed)))
  :hints (("Goal" :induct (s260-state-after-pins pins prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-every-instrumented-edge-crops-the-saved-pc
                         endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-origin-and-every-later-prefix-have-cropped-pc
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (s260-pc-key-is-cropped
             (s260-state-after-pins segment launched (s260-source-configuration))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-every-instrumented-edge-crops-the-saved-pc
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-pc-cropping-is-preserved-through-any-following-pins
                   (prior launched) (pins segment) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory)))))

(defthmd s260-released-pc-port-is-the-saved-key-slice
  (b* ((table (s260-instrumented-ports)) (bindings '(("clk" . 0) ("rst_n" . 1))))
    (and (s260-projected-paths-known-p *s260-pc-port-list* table)
         (s260-internal-keys-p (s260-busy-core-at-age7-and-site 0))
         (equal (s260-specialize-expressions (s260-port-rhses *s260-pc-port-list* table) bindings)
                '((concat 8 (:var ("core" . "pc") . 1) 0)))))
  :hints (("Goal" :in-theory (union-theories '((:e s260-instrumented-ports) (:e s260-projected-paths-known-p)
                         (:e s260-specialize-expressions) (:e s260-port-rhses) (:e s260-busy-core-at-age7-and-site)
                         (:e s260-internal-keys-p) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-the-pc-slice-expression-samples-the-key-width
  (let ((pc (car (s260-key-values (list *s260-pc-key*) env))))
    (equal (svexlist-eval '((concat 8 (:var ("core" . "pc") . 1) 0)) env)
           (list (4vec-concat 8 pc 0))))
  :hints (("Goal" :in-theory (e/d (s260-key-values svexlist-eval svex-eval svex-apply)
                                  (4vec-concat svex-env-lookup)))))

(defthmd s260-released-edge-reads-cropped-pc-from-the-saved-key
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (lo (s260-driving-env prior 0 1 rx fixed)))
    (implies (s260-pc-key-is-cropped lo)
             (equal (s260-port-values *s260-pc-port-list* pre)
                    (s260-key-values (list *s260-pc-key*) lo))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-pc-port-is-the-saved-key-slice
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-port-rhses *s260-pc-port-list* (s260-instrumented-ports)))
                   (bindings '(("clk" . 0) ("rst_n" . 1))) (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-projected-expressions-denote (table (s260-instrumented-ports))
                   (paths *s260-pc-port-list*) (env (s260-driving-env prior 0 1 rx fixed))))
           :in-theory (union-theories '(s260-instrumented-rise s260-pc-key-is-cropped
                         s260-the-pc-slice-expression-samples-the-key-width s260-key-values endp atom
                         mv-nth (:e zp) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-driving-released-pins-preserves-the-pc-key
  (equal (s260-key-values (list *s260-pc-key*) (s260-driving-env prior 0 1 rx fixed))
         (s260-key-values (list *s260-pc-key*) prior))
  :hints (("Goal" :use (s260-released-pc-port-is-the-saved-key-slice
                       (:instance s260-internal-key-sees-prior (key *s260-pc-key*) (level 0) (rst 1)))
           :in-theory (union-theories '(s260-key-values s260-internal-keys-p s260-busy-core-at-age7-and-site
                         s260-busy-core-at-age member-equal
                         (:e consp) (:e svar-p) (:e equal) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-observed-pc-is-the-third-cursor-field
  (equal (s260-port-values *s260-pc-port-list* pre)
         (list (nth 2 (s260-port-values (s260-cursor-outputs t) pre))))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-cursor-outputs nth))))

(defthmd s260-released-edge-samples-the-saved-pc
  (equal (s260-port-values *s260-pc-port-list* (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
         (list (nth 2 (s260-saved-cursor prior fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-observed-pc-is-the-third-cursor-field
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx))))
           :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p)
                         (:e s260-machine) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-matched-running-iterative-operation-is-at-an-iterative-site
  (implies (and (s260-core-matches-running-model prior fixed s rom)
                (member-eq (car (acl2::m5d-inflight rom s)) '(:div :isqrt)))
           (s260-iterative-site-p (nth 2 (s260-saved-cursor prior fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-measured-counters-identify-the-model-instruction (q (s260-saved-cursor prior fixed)))
                 (:instance s260-model-transaction-names-its-instruction-op
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
                   (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
                   (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-iterative-site-p
                         acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-age7-samples-supply-the-three-saved-bindings
  (implies (and (natp pc) (equal (s260-key-values *s260-busy-age-keys* env) '(1 7))
                (equal (s260-key-values (list *s260-pc-key*) env) (list pc)))
           (s260-binding-agrees-p (s260-busy-core-at-age7-and-site pc) env))
  :hints (("Goal" :in-theory (union-theories '(s260-busy-core-at-age s260-busy-core-at-age7-and-site
                          s260-key-values s260-binding-agrees-p natp (:e svar-p) (:e consp)
                          endp atom cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-iterative-age7-with-matching-bindings-has-no-work
  (b* ((p (list 1 rx))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (lo (s260-driving-env prior 0 1 rx fixed)))
    (implies (and (s260-iterative-site-p pc)
                  (s260-binding-agrees-p (s260-busy-core-at-age7-and-site pc) lo))
             (s260-zero-pins-p *s260-work-enable-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-all-iterative-sites-disable-the-full-observer-port-list-at-age7
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-exact-integer-ports-denote
                   (paths *s260-work-enable-paths*) (table (s260-instrumented-ports))
                   (bindings (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age7-and-site pc)))
                   (words (repeat (len *s260-work-enable-paths*) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zero-words-imply-quiet
                   (paths *s260-work-enable-paths*)
                   (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise s260-iterative-age7-work-is-disabled
                         s260-identity-bindings-append (:e true-listp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-on-a-matched-iterative-age7-the-rtl-disables-work
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-instrumented-rise prior p fixed))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (member-eq (car (acl2::m5d-inflight rom s)) '(:div :isqrt))
                  (equal (acl2::tp-get :age s) 7)
                  (s260-busy-age-state-is-cropped prior)
                  (s260-pc-key-is-cropped prior))
             (s260-zero-pins-p *s260-work-enable-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-matched-running-iterative-operation-is-at-an-iterative-site
                 s260-middle-clock-samples-the-live-reference-age
                 s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
                 s260-driving-released-pins-preserves-the-pc-key
                 s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
                 s260-released-edge-reads-cropped-pc-from-the-saved-key
                 s260-released-edge-samples-the-saved-pc
                 (:instance s260-released-age7-samples-supply-the-three-saved-bindings
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-released-iterative-age7-with-matching-bindings-has-no-work
                   (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-iterative-site-p s260-busy-age-state-is-cropped
                         s260-pc-key-is-cropped (:e equal) (:e consp))
                                      (theory 'minimal-theory)))))

; Match the physical record whenever the reference is in an interior clock.

(defthmd s260-matched-released-no-work-clock-is-v2
  (b* ((p (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv ref effects commit) (acl2::tp-cycle p edge rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (not (s260-reference-cancel-p s))
                  (not (equal (acl2::tp-get :age s) 0))
                  (s260-zero-pins-p *s260-work-enable-paths* pre)
                  (s260-engine-busy-ports-are-binary prior fixed)
                  (not effects) (not commit) (not (acl2::tp-get :tx ref))
                  (equal (s260-pin "uart_tx" post) 1))
             (and (equal record '(((:uart-tx . 1)) nil))
                  (acl2::tp-v2-matches (list p) (list record) edge rom s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-middle-clock-samples-the-live-reference-age
                 s260-released-no-work-clock-has-no-program-effects
                 (:instance s260-one-matching-quiet-tx-clock (p (list 1 rx)) (pins nil) (rest nil))
                 stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
                 (:instance s260-quiet-work-and-done-are-the-observer-disable-condition
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "done") (pins (list 1 rx)))
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "rst_n") (pins (list 1 rx)))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx))))
           :expand ((:free (i rom s) (acl2::tp-v2-matches nil nil i rom s)))
           :in-theory (union-theories '(s260-age-and-busy-are-the-two-observed-fields
                         s260-compute-edge-permitted-p s260-engine-busy-ports-are-binary
                         (:e s260-original-name-p) (:e acl2::tp-v2-effects-okp)
                         (:e s260-pin-word) (:e true-listp) (:e equal)
                         (:e bitp) (:e consp) endp atom car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-clock-with-idle-reference-has-idle-tx
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (post (mv-nth 2 (s260-instrumented-rise ending p fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment)
                  (bitp finish-rx)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (not (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle p (+ origin (len segment)) rom model)))))
             (equal (s260-pin "uart_tx" post) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-first-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-read-the-last-running-contacts-after-a-matching-prefix
                   (p (list 1 finish-rx)) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 s260-first-step-running-prefix-leaves-the-serial-state-matched
                 (:instance stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration)
                                                   origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-running-core-contacts-p
                         (:e acl2::tp-tx-pin) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-quiet-running-slot-clock-p (age op)
  (or (s260-quiet-running-clock-age-p age)
      (and (equal age 7) (member-eq op '(:div :isqrt)))))

(defthmd s260-covered-running-age-is-after-issue-and-before-either-final-clock
  (implies (s260-quiet-running-slot-clock-p age op)
           (and (natp age) (< 2 age) (not (equal age (1- (acl2::tp-slot op))))))
  :hints (("Goal" :in-theory (enable s260-quiet-running-slot-clock-p s260-quiet-running-clock-age-p
                                    acl2::tp-slot))))

(defthmd s260-every-covered-quiet-clock-disables-observed-work
  (b* ((age (acl2::tp-get :age s)) (op (car (acl2::m5d-inflight rom s)))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-quiet-running-slot-clock-p age op)
                  (s260-busy-age-state-is-cropped prior)
                  (s260-pc-key-is-cropped prior))
             (s260-zero-pins-p *s260-work-enable-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-released-middle-clock-of-a-busy-core-disables-all-observed-work
                   (age (acl2::tp-get :age s)))
                 s260-middle-clock-samples-the-live-reference-age
                 s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
                 s260-on-a-matched-iterative-age7-the-rtl-disables-work)
           :in-theory (union-theories '(s260-quiet-running-slot-clock-p s260-busy-age-state-is-cropped)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-run-interior-record-has-idle-tx-and-no-effects
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv record &) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment)
                  (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-quiet-running-slot-clock-p (acl2::tp-get :age model)
                                                  (car (acl2::m5d-inflight rom model))))
             (and (equal record '(((:uart-tx . 1)) nil))
                  (acl2::tp-v2-matches (list p) (list record) edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-first-step-clock-with-idle-reference-has-idle-tx
                 s260-first-step-origin-and-every-later-prefix-have-cropped-pc
                 s260-first-step-origin-and-every-later-prefix-have-cropped-busy-and-age
                 s260-all-matching-first-run-prefixes-have-binary-engine-busy-bits
                 (:instance s260-reference-cycle-has-no-effects-on-an-interior-running-clock
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-covered-running-age-is-after-issue-and-before-either-final-clock
                   (age (acl2::tp-get :age (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (op (car (acl2::m5d-inflight (s260-trained-tensors)
                                               (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-every-covered-quiet-clock-disables-observed-work
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-matched-released-no-work-clock-is-v2
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-core-matches-running-model natp posp (:e equal) (:e <) (:e integerp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-interior-first-step-compute-clock-record-matches-the-reference
  (b* ((rom (s260-trained-tensors))
       (first-pin (list 1 rx))
       (p (list 1 finish-rx))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (origin (1+ owner))
       (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle first-pin owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (prefix (append history (cons first-pin segment)))
       (records (s260-observed-from-reset (append prefix (list p)) powerup))
       (last-record (nthcdr edge records)))
    (implies (and (acl2::tp-pins-p history)
                  (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-quiet-running-slot-clock-p (acl2::tp-get :age model)
                                                  (car (acl2::m5d-inflight rom model))))
             (and (equal last-record '((((:uart-tx . 1)) nil)))
                  (acl2::tp-v2-matches (list p) last-record edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-records-after-any-prefix-of-the-physical-history
                   (prefix (append history (cons (list 1 rx) segment)))
                   (suffix (list (list 1 finish-rx))))
                 (:instance s260-first-run-interior-record-has-idle-tx-and-no-effects
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup)
                                                           (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors)
                                                                                (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))
                   (ghost (s260-observer-after-pins (append history (cons (list 1 rx) segment))
                                                   (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (q f seg) (s260-state-after-pins (cons (list 1 rx) seg) q f))
                    (:free (q f i g) (s260-observed-trace (list (list 1 finish-rx)) q f i g))
                    (:free (q f i g) (s260-observed-trace nil q f i g))
                    (len (cons (list 1 rx) segment)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                         acl2::len-of-append associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                         acl2::fold-consts-in-+ (:type-prescription len) (:e binary-+) (:e endp)
                         (:e s260-observed-trace) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-the-first-step-middle-clock-record-matches-the-reference
  (b* ((rom (s260-trained-tensors))
       (first-pin (list 1 rx))
       (p (list 1 finish-rx))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (origin (1+ owner))
       (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle first-pin owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (prefix (append history (cons first-pin segment)))
       (records (s260-observed-from-reset (append prefix (list p)) powerup))
       (last-record (nthcdr edge records)))
    (implies (and (acl2::tp-pins-p history)
                  (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (s260-quiet-running-clock-age-p (acl2::tp-get :age model)))
             (and (equal last-record '((((:uart-tx . 1)) nil)))
                  (acl2::tp-v2-matches (list p) last-record edge rom model))))
  :hints (("Goal"
           :use (stories260k-rtl-every-interior-first-step-compute-clock-record-matches-the-reference)
           :in-theory (union-theories '(s260-quiet-running-slot-clock-p) (theory 'minimal-theory))))
  :rule-classes nil)
