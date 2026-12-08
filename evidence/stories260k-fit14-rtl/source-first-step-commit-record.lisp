(in-package "SV")

(include-book "source-first-step-commit-effects" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-reply-effects" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; Check the work enables on the terminal clock.

(defund s260-terminal-enable (path)
  (if (member-equal path '(("tape_ram" . "CEA") ("core" . "store") ("core" . "done"))) 1 0))

(defun s260-terminal-enable-words (paths)
  (if (endp paths) nil
    (cons (s260-terminal-enable (car paths)) (s260-terminal-enable-words (cdr paths)))))

(defund s260-terminal-work-expected ()
  (s260-terminal-enable-words *s260-work-enable-paths*))

(defund s260-terminal-sample-ports ()
  '("done" "clear" ("core" . "pc") ("core" . "age") ("core" . "fault")
    ("core" . "bad_issue") ("core" . "bad_result")))

(defund s260-terminal-work-test ()
  (b* ((xs (s260-reply-quiet-expressions (s260-terminal-sample-ports) nil)))
    (svex-call 'bitand (list 1 (s260-exact-word-tests xs '(1 0 103 7 0 0 0))))))

(defund s260-terminal-work-check ()
  (svex-rewrite-top (s260-when-words-match (s260-terminal-work-test)
                (s260-reply-quiet-expressions *s260-work-enable-paths* nil)
                (s260-terminal-work-expected))))

(make-event (s260-lrat-equality-event '*s260-terminal-work-enable-lrat* (s260-terminal-work-check) -1))

(defthmd s260-final-certificate-test-follows-the-terminal-ports
  (b* ((ports (s260-terminal-sample-ports)) (table (s260-instrumented-ports)))
    (implies (and (s260-binding-agrees-p '(("clk" . 0) ("rst_n" . 1)) env)
                  (equal (s260-port-values ports (svex-alist-eval table env)) '(1 0 103 7 0 0 0)))
             (equal (svex-eval (s260-terminal-work-test) env) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exact-word-tests-denote
                   (words '(1 0 103 7 0 0 0)) (xs (s260-reply-quiet-expressions (s260-terminal-sample-ports) nil))))
           :in-theory (union-theories '(s260-terminal-work-test s260-reply-quiet-expressions
                           s260-specialized-expressions-denote s260-projected-expressions-denote
                           (:e s260-terminal-sample-ports) (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)
                           s260-literal-word-evaluates svex-apply svex-eval-of-svex-call
                           svexlist-eval-of-cons svexlist-eval-nil (:e 4vec-bitand) (:e fnsym-fix)
                           (:e 4veclist-fix) (:e 4veclist-nth-safe) (:e 4vec-fix) (:e integer-listp)
                           (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-terminal-check-is-certified
  (and (s260-checked-equality-p (s260-terminal-work-check) -1 *s260-terminal-work-enable-lrat*)
       (s260-projected-paths-known-p *s260-work-enable-paths* (s260-instrumented-ports))
       (integer-listp (s260-terminal-work-expected)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-checked-equality-p) (:e s260-terminal-work-check)
                      (:e s260-projected-paths-known-p) (:e s260-instrumented-ports)
                      (:e integer-listp) (:e s260-terminal-work-expected)) (theory 'minimal-theory)))))

(defthmd s260-terminal-ports-suppress-every-other-work-enable
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (equal (s260-port-values (s260-terminal-sample-ports) pre) '(1 0 103 7 0 0 0))
             (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-terminal-check-is-certified
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-final-certificate-test-follows-the-terminal-ports (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-certified-port-values
                   (test (s260-terminal-work-test)) (lhs (s260-reply-quiet-expressions *s260-work-enable-paths* nil))
                   (rhs (s260-terminal-work-expected)) (env (s260-driving-env prior 0 1 rx fixed))
                   (proof *s260-terminal-work-enable-lrat*)))
           :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons
                s260-reply-quiet-expressions s260-specialized-expressions-denote s260-projected-expressions-denote
                s260-terminal-work-check)
                                      (theory 'minimal-theory)))))

; Recover the final scalar and tape rows and exclude other effects.

(defthmd s260-lookup-a-terminal-enable
  (implies (and (member-equal path paths)
                (equal (s260-port-values paths pre) (s260-terminal-enable-words paths)))
           (equal (s260-pin path pre) (s260-terminal-enable path)))
  :hints (("Goal" :induct (len paths)
           :in-theory (enable s260-port-values s260-pin s260-terminal-enable-words))))

(defthmd s260-terminal-selected-enable
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (member-equal path *s260-work-enable-paths*))
           (equal (s260-pin path pre) (s260-terminal-enable path)))
  :hints (("Goal" :use ((:instance s260-lookup-a-terminal-enable (paths *s260-work-enable-paths*)))
           :in-theory (union-theories '(s260-terminal-work-expected) (theory 'minimal-theory)))))

(defund s260-terminal-quiet-paths-p (paths)
  (and (subsetp-equal paths *s260-work-enable-paths*)
       (not (member-equal '("tape_ram" . "CEA") paths))
       (not (member-equal '("core" . "store") paths))
       (not (member-equal '("core" . "done") paths))))

(defthmd s260-list-of-quiet-terminal-ports
  (implies (and (equal (s260-port-values all pre) (s260-terminal-enable-words all))
                (subsetp-equal paths all)
                (not (member-equal '("tape_ram" . "CEA") paths))
                (not (member-equal '("core" . "store") paths))
                (not (member-equal '("core" . "done") paths)))
           (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :induct (len paths)
           :in-theory (enable s260-port-values repeat s260-pin s260-terminal-enable))
          ("Subgoal *1/1" :use ((:instance s260-lookup-a-terminal-enable (paths all) (path (car paths)))))))

(defthmd s260-terminal-quiet-ports-are-zero
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (s260-terminal-quiet-paths-p paths))
           (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-list-of-quiet-terminal-ports (all *s260-work-enable-paths*)))
           :in-theory (union-theories '(s260-terminal-work-expected s260-terminal-quiet-paths-p)
                                      (theory 'minimal-theory)))))

(deftheory s260-terminal-observer-theory
  (union-theories '(s260-terminal-selected-enable s260-terminal-quiet-ports-are-zero
                     (:e s260-terminal-quiet-paths-p) (:e s260-terminal-enable))
                  (theory 's260-observer-low-theory)))

(defthmd s260-terminal-local-rows
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (equal (s260-core-pin "pc" pre) 103))
           (and (not (s260-local-bank-rows *s14-model-banks* nil pre post))
                (equal (s260-local-bank-rows *s14-model-banks* t pre post)
                       (list (list :best '(:best) (s260-pin-word (s260-core-pin "best_q" post) 48 t))))))
  :hints (("Goal" :do-not-induct t
           :in-theory (union-theories '(s260-local-bank-rows s260-scalar-write-gate binary-append s260-append-null-of-list
                 (:e nth) (:e assoc-eq) (:e natp) (:e eql))
                 (theory 's260-terminal-observer-theory)))))

(defthmd s260-terminal-cache-rows
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half) (booleanp writep))
           (not (s260-kv-half-row bank unit half writep pre post)))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1) writep)
           :in-theory (union-theories '(s260-kv-half-row bitp booleanp member-equal)
                                      (theory 's260-terminal-observer-theory)))))

(defthmd s260-terminal-rom-and-tape-do-not-read
  (implies (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
           (and (not (s260-rom-rows pre post)) (not (s260-tape-row nil pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-rom-rows s260-tape-row)
                                            (theory 's260-terminal-observer-theory)))))

(defthmd s260-terminal-source-access-rows
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (equal (s260-core-pin "pc" pre) 103))
           (and (not (s260-source-access-rows nil pre post))
                (equal (s260-source-access-rows t pre post)
                       (cons (list :best '(:best) (s260-pin-word (s260-core-pin "best_q" post) 48 t))
                             (s260-tape-row t pre post)))))
  :hints (("Goal" :use (s260-terminal-rom-and-tape-do-not-read s260-terminal-local-rows)
           :in-theory (union-theories '(s260-source-access-rows s260-terminal-cache-rows
                 booleanp (:e binary-append) (:e booleanp) (:e bitp) (:e member-equal)
                 s260-append-null-of-list s260-tape-row-is-list binary-append endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-terminal-clock-does-not-issue-an-operation
  (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                (equal (s260-port-values (s260-parked-engines) post) '(0 0)))
           (equal (s260-issued-computation pre post) nil))
  :hints (("Goal" :use (s260-parked-engine-end-signals)
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch)
                                      (theory 's260-terminal-observer-theory)))))

; List the effects of the terminal reference clock in order.

(defthmd s260-reference-engine-commit-record-at-the-last-clock
  (b* (((mv & effects commit) (acl2::tp-engine rom s))
       (owner (acl2::tp-get :owner s)) (tape (acl2::tp-get :tape s))
       (tx (s260-reference-inflight-transaction rom s)))
    (implies (and commit (equal (acl2::tp-get :age s) 7))
             (equal effects
                    (list (list :write owner (nth 2 tx) (nth 3 tx))
                          (list :read owner '(:winner) (cadr commit))
                          (list :write owner (list :tape (len tape)) (cadr commit))))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine s260-reference-inflight-transaction
                           mv-nth binary-append (:e nfix) (:e zp) (:e binary-+) (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-cycle-commit-record-at-the-last-clock
  (b* (((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       (owner (acl2::tp-get :owner s)) (tape (acl2::tp-get :tape s))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit (equal (acl2::tp-get :age s) 7))
             (equal effects
                    (list (list :write owner (nth 2 tx) (nth 3 tx))
                          (list :read owner '(:winner) (cadr commit))
                          (list :write owner (list :tape (len tape)) (cadr commit))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-commit-record-at-the-last-clock (s (s260-receiving-reference s rx)))
                 (:instance s260-valid-reference-uses-the-current-transaction (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-reference-engine-commutes-with-serial-fields
                         s260-receiving-keeps-engine-field eq (:e equal)) (theory 'minimal-theory)))))

; Recover the signed reference value from the final physical scalar store.

(defthmd s260-first-commit-is-the-last-clock-of-the-final-maximum
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed)))
       (q (s260-saved-cursor prior fixed)) (tx (acl2::m5d-inflight rom s))
       (commit (mv-nth 2 (acl2::tp-cycle p edge rom s))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)) commit)
             (and (equal (nth 2 q) 103) (equal (nth 3 q) 7)
                  (equal (nth 2 tx) '(:best)) (equal (acl2::tp-slot (car tx)) 8)
                  (equal (acl2::tp-get :age s) 7))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-done-at-pair (p (list 1 rx)))
                 s260-running-edge-retires-a-winner-to-enter-the-finishing-instruction
                 s260-reference-winner-and-finishing-instruction-destinations)
           :in-theory (union-theories '(s260-core-matches-running-model (:e member-equal) (:e equal)
                                        true-listp len (:e true-listp) (:e len) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-progress-domain-cursor-has-zero-fault
  (implies (s14-progress-domain q) (equal (nth 1 q) 0))
  :hints (("Goal" :in-theory (union-theories '(s14-progress-domain eql nth (:e zp) (:e binary-+))
                                             (theory 'minimal-theory)))))

(defthmd s260-terminal-service-sample-reports-all-control-contacts
  (equal (s260-port-values (s260-terminal-sample-ports) pre)
         (list (s260-pin "done" pre) (s260-pin "clear" pre)
               (s260-core-pin "pc" pre) (s260-core-pin "age" pre)
               (s260-core-pin "fault" pre) (s260-core-pin "bad_issue" pre) (s260-core-pin "bad_result" pre)))
  :hints (("Goal" :in-theory (enable s260-terminal-sample-ports s260-port-values s260-pin s260-core-pin))))

(defthmd s260-terminal-service-ports-are-original
  (s260-projected-paths-known-p (s260-terminal-sample-ports) (cadr (s260-machine)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-paths-known-p)
                   (:e s260-terminal-sample-ports) (:e s260-machine) (:e car) (:e cdr))
                   (theory 'minimal-theory)))))

(defthmd s260-permitted-commit-supplies-the-terminal-control-sample
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed)))
       (measured (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (commit (mv-nth 2 (acl2::tp-cycle p edge rom s))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (equal (s260-pin "clear" pre) 0) commit)
             (and (equal (s260-port-values (s260-terminal-sample-ports) measured) '(1 0 103 7 0 0 0))
                  (equal (s260-core-pin "pc" measured) 103)
                  (equal (s260-pin "done" measured) 1))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-is-the-last-clock-of-the-final-maximum s260-running-pre-pins-identify-their-program-point
                 s260-terminal-service-ports-are-original
                 (:instance s260-terminal-service-sample-reports-all-control-contacts
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-terminal-service-sample-reports-all-control-contacts
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-first-run-done-at-pair (p (list 1 rx)))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx)))
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-cursor-busy-fault-and-age-fields-are-the-core-registers
                   (snap (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-a-progress-domain-cursor-has-zero-fault (q (s260-saved-cursor prior fixed)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-terminal-sample-ports)) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-compute-edge-permitted-p
                  true-listp len (:e true-listp) (:e len) (:e binary-+) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-saved-idle-engine-bits-are-observed-low-on-the-completed-edge
  (b* (((mv next & post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (s260-reply-engines-idle-p next fixed)
             (equal (s260-port-values (s260-parked-engines) post) '(0 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-live-unit-busy-on-each-side (engine :root))
                 (:instance s260-live-unit-busy-on-each-side (engine :divider)))
           :in-theory (union-theories '(s260-reply-engines-idle-p s260-port-values s260-pin
                s260-engine-pin s260-arithmetic-prefix (:e s260-parked-engines) (:e member-equal)
                (:e binary-append) (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-observed-best-register-is-the-scalar-sample
  (equal (s260-scalar-sampled-word :best nil pre) (s260-core-pin "best_q" pre))
  :hints (("Goal" :in-theory (enable s260-scalar-sampled-word s260-scalar-output-name s260-scalar-description))))

(defthmd s260-terminal-best-sample-is-the-exact-reference-result
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed)))
       (post (mv-nth 2 (s260-instrumented-rise prior p fixed)))
       (commit (mv-nth 2 (acl2::tp-cycle p edge rom s)))
       (tx (acl2::m5d-inflight rom s)) (v (nth 3 tx)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)) commit
                  (s260-completed-result-agrees pre tx (acl2::tp-get :age s)) (signed-byte-p 48 v))
             (equal (s260-pin-word (s260-core-pin "best_q" post) 48 t) v)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-is-the-last-clock-of-the-final-maximum
                 (:instance stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result
                   (bank :best))
                 (:instance s260-same-command-contact (path '("core" . "best_q")) (pins (list 1 rx)))
                 (:instance s260-retiring-64-bit-word-supplies-the-lower-bits-of-the-destination
                   (width 48) (value (nth 3 (acl2::m5d-inflight rom s))))
                 (:instance s260-interpret-signed-word (w 48) (v (nth 3 (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories '(s260-completed-result-agrees s260-the-observed-best-register-is-the-scalar-sample
                s260-core-pin ifix posp signed-byte-p integer-range-p (:e s260-original-name-p) (:e s260-scalar-width) (:e s260-scalar-key-p)
                (:e <) (:e binary-+) (:e equal) (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-write-before-the-tape-row
  (equal (take (- (len (cons row tape)) (len tape)) (cons row tape))
         (list row))
  :hints (("Goal" :in-theory (enable len take))))

(defthmd s260-the-terminal-core-write-before-the-tape-row
  (implies (equal writes (cons row tape))
           (equal (take (- (len writes) (len tape)) writes) (list row)))
  :hints (("Goal" :in-theory (enable s260-the-write-before-the-tape-row))))

(defthmd s260-observer-with-one-final-store-then-the-winning-tape-write
  (b* (((mv record after-owner) (s260-observe-source-edge pre post edge ghost))
       (owner (car ghost)))
    (implies (and (equal (s260-source-access-rows nil pre post) nil)
                  (equal (s260-issued-computation pre post) nil)
                  (equal (s260-source-access-rows t pre post)
                         (list (list :best '(:best) val) (list :tape (list :tape n) tok)))
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 1)
                  (equal (s260-pin "winner" pre) tok) (unsigned-byte-p 9 tok)
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape n) tok))))
             (and (not after-owner)
                  (equal (cadr record)
                     (list (list :write owner '(:best) val)
                           (list :read owner '(:winner) tok)
                           (list :write owner (list :tape n) tok))))))
  :hints (("Goal" :do-not '(preprocess) :use (s260-literal-tape-data
                 (:instance s260-the-terminal-core-write-before-the-tape-row
                   (writes (s260-source-access-rows t pre post)) (row (list :best '(:best) val))
                   (tape (s260-tape-row t pre post))))
           :in-theory (union-theories '(s260-observe-source-edge s260-reorder-empty s260-effect-rows
                 s260-effect-rows-of-a-tape-store s260-issue-events binary-append take len
                 mv-nth (:e zp) (:e eql) (:e equal) (:e consp) (:e binary-+) (:e unary--)
                 (:e integerp) (:e <) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-terminal-physical-record-has-the-three-ordered-effects
  (b* (((mv record after-owner) (s260-observe-source-edge pre post edge ghost))
       (owner (car ghost))
       (val (s260-pin-word (s260-core-pin "best_q" post) 48 t)))
    (implies (and (equal (s260-port-values *s260-work-enable-paths* pre) (s260-terminal-work-expected))
                  (equal (s260-port-values (s260-parked-engines) post) '(0 0))
                  (equal (s260-core-pin "pc" pre) 103)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 1)
                  (equal (s260-pin "winner" pre) tok) (unsigned-byte-p 9 tok)
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape n) tok))))
             (and (not after-owner)
                  (equal (cadr record)
                     (list (list :write owner '(:best) val)
                           (list :read owner '(:winner) tok)
                           (list :write owner (list :tape n) tok))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-terminal-source-access-rows s260-terminal-clock-does-not-issue-an-operation
                 (:instance s260-observer-with-one-final-store-then-the-winning-tape-write
                    (val (s260-pin-word (s260-core-pin "best_q" post) 48 t))))
           :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-full-effects-agree-on-the-completion-edge
  (b* ((p (list 1 rx))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       (before (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & effects commit) (acl2::tp-cycle p edge rom s))
       ((mv record next-owner) (s260-observe-source-edge pre post edge ghost))
       (n (len (acl2::tp-get :tape s))) (tx (acl2::m5d-inflight rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p before) (not (s260-reference-cancel-p s)) commit
                  (s260-completed-result-agrees before tx (acl2::tp-get :age s)) (signed-byte-p 48 (nth 3 tx))
                  (s260-reply-engines-idle-p next fixed) (s260-running-core-contacts-p p prior fixed edge rom s)
                  (equal (s260-pin "clear" before) 0) (equal (car ghost) (acl2::tp-get :owner s))
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape n) (cadr commit)))))
             (and (not next-owner) (equal (cadr record) effects))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-permitted-commit-supplies-the-terminal-control-sample
                 s260-first-commit-is-the-last-clock-of-the-final-maximum
                 s260-terminal-ports-suppress-every-other-work-enable s260-parked-released-reset-pin
                 s260-saved-idle-engine-bits-are-observed-low-on-the-completed-edge
                 s260-terminal-best-sample-is-the-exact-reference-result s260-reference-cycle-commit-record-at-the-last-clock
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-the-terminal-physical-record-has-the-three-ordered-effects
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (n (len (acl2::tp-get :tape s)))
                   (tok (cadr (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-running-core-contacts-p
                   (:e s260-original-name-p) (:e bitp) car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

; Derive the terminal hypotheses on a run from the accepted first STEP.

(defthmd s260-a-binary-matching-single-clock-has-the-correct-result
  (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))))
    (implies (s260-matching-running-prefix-p (list p) prior fixed edge rom s)
             (s260-completed-result-agrees pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s))))
  :hints (("Goal" :expand ((s260-retired-results-agree (list (list 1 rx)) prior fixed edge rom s))
           :in-theory (union-theories '(s260-matching-running-prefix-p endp atom (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-first-completion-edge-is-reached-with-matched-computation
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (prior (s260-state-after-pins segment launched fixed)) (ref (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-service-rise prior p fixed))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin) (true-listp segment)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running))
             (and (natp origin) (s260-core-matches-running-model prior fixed ref rom)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p ref))
                  (s260-completed-result-agrees pre (acl2::m5d-inflight rom ref) (acl2::tp-get :age ref)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-matches-without-assumed-retirements (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-strict-prefix-ends-in-an-aligned-state
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-binary-matching-single-clock-has-the-correct-result
                   (rx finish-rx) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-ready-slot-entry (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-the-reached-first-commit-best-word-fits-48-bits
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (ref (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment))) (tx (acl2::m5d-inflight rom ref))
       (commit (mv-nth 2 (acl2::tp-cycle p edge rom ref))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin) (true-listp segment)
                  (bitp finish-rx) (s260-uninterrupted-running-input-p whole launched fixed origin rom running) commit)
             (signed-byte-p 48 (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-first-commit-is-the-last-clock-of-the-final-maximum
                   (rx finish-rx) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance stories260k-rtl-all-reached-scalar-reads-and-writes-fit-the-source-registers-exactly (bank :best) (pair nil)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         (:e s260-scalar-width) (:e s260-scalar-key-p) car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-noncancelling-model-commit-starts-a-reply
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit)
             (acl2::tp-get :tx next)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-running-serial-fields s260-reference-cancel-means-the-parser-issued-clear)
           :in-theory (union-theories '(car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-the-first-commit-leaves-the-iterative-engines-idle
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
       (whole (append segment (list p))) (edge (+ origin (len segment)))
       (prior (s260-state-after-pins segment launched fixed)) (ref (s260-reference-after-pins segment origin rom running))
       (commit (mv-nth 2 (acl2::tp-cycle p edge rom ref))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin) (true-listp segment)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running) commit)
             (s260-reply-engines-idle-p (mv-nth 0 (s260-instrumented-rise prior p fixed)) fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-noncancelling-model-commit-starts-a-reply
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-iterative-engines-are-idle-at-the-start-of-the-first-step-reply
                   (segment (append segment (list (list 1 finish-rx))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-exp-state-after-the-appended-pin
                         s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

; Assemble the complete record, including the UART pin.

(defthmd s260-first-step-running-prefix-leaves-the-serial-state-matched
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (ref (s260-reference-after-pins segment origin rom running))
       (g (s260-compute-ghost-after-pins segment launched fixed origin rom running nil)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (s260-matched-serial-state ending fixed ref g)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-running-uart-contacts-agree-throughout
                 (:instance stories260k-rtl-running-uart-history-needs-only-the-core-completion-and-winner-interface
                   (pins segment) (prior launched) (edge origin) (owner nil) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)) (s running) (g nil)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-two-field-record-is-determined-by-its-fields
  (implies (and (true-listp record) (equal (len record) 2))
           (equal (list (car record) (cadr record)) record))
  :hints (("Goal" :expand ((len record) (len (cdr record)))
           :in-theory (enable len true-listp))))

(defthmd s260-the-commit-record-matches-the-reference-from-first-launch
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (p (list 1 finish-rx)) (whole (append segment (list p))) (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv ref effects commit) (acl2::tp-cycle p edge rom model))
       ((mv record g) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (car launch-ghost) (acl2::tp-get :owner running)) commit)
             (and (not g)
                  (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) effects)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-the-reached-first-commit-best-word-fits-48-bits
                 s260-the-first-commit-leaves-the-iterative-engines-idle
                 (:instance s260-first-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-the-commit-edge-has-matching-context-after-an-uninterrupted-prefix
                   (prior launched) (edge origin) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s running) (ghost launch-ghost))
                 (:instance s260-the-uninterrupted-first-step-commit-matches-the-tape-and-its-observed-write (probe 0))
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 s260-first-step-running-prefix-leaves-the-serial-state-matched
                 (:instance s260-running-record-on-one-edge
                   (p (list 1 finish-rx)) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (owner (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration)
                        origin (s260-trained-tensors) running nil))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-full-effects-agree-on-the-completion-edge
                   (rx finish-rx) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (ghost (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-two-field-record-is-determined-by-its-fields
                   (record (mv-nth 0 (s260-observe-source-edge
                     (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (+ origin (len segment))
                     (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost)))))
                 (:instance s260-observed-record-reports-physical-tx
                   (pre (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                  (list 1 finish-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                   (list 1 finish-rx) (s260-source-configuration))))
                   (edge (+ origin (len segment)))
                   (ghost (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e consp) car-cons cdr-cons)
                                    (theory 'minimal-theory)))))

; Select that record from the observer trace starting at reset.

(defthm stories260k-rtl-the-first-step-commit-record-matches-the-reference-in-full
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv ref effects commit) (acl2::tp-cycle p edge rom model))
       (seq (append history (cons (list 1 rx) pins)))
       (record (nth edge (s260-observed-from-reset seq powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running) commit)
             (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx ref)))) effects))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-launch-establishes-the-owner-of-the-reference-plan
                 s260-observed-commit-record-uses-the-owner-established-by-the-launch
                 (:instance s260-read-the-single-record-after-an-observed-prefix
                   (p (list 1 finish-rx)) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (edge (1+ (1+ (len history)))) (ghost (list (1+ (len history)) nil)))
                 (:instance s260-the-commit-record-matches-the-reference-from-first-launch
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))) (launch-ghost (list (1+ (len history)) nil))))
           :in-theory (union-theories '(s260-first-run-origin-p natp (:type-prescription len) (:e integerp)
                                        car-cons cdr-cons) (theory 'minimal-theory))))
  :rule-classes nil)

; Apply the V2 rule and the reference freshness theorem to the commit clock.

(defthmd s260-reference-read-effects-are-a-true-list
  (true-listp (acl2::tp-reads args owner))
  :hints (("Goal" :in-theory (enable acl2::tp-reads))))

(defthmd s260-reference-engine-effects-are-a-true-list
  (true-listp (mv-nth 1 (acl2::tp-engine rom s)))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine s260-reference-read-effects-are-a-true-list
                 true-listp acl2::true-listp-of-append mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-reference-dispatch-effects-are-a-true-list
  (true-listp (mv-nth 1 (acl2::tp-dispatch rom packet edge s)))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-dispatch s260-reference-engine-effects-are-a-true-list
                  true-listp mv-nth (:e zp) (:e equal) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-reference-cycle-effects-are-a-true-list
  (true-listp (mv-nth 1 (acl2::tp-cycle p edge rom s)))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-cycle s260-reference-dispatch-effects-are-a-true-list
                true-listp mv-nth (:e zp) (:e eql) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-fresh-reference-commit-on-the-edge-after-a-prefix
  (b* ((st (s260-reference-after-pins pins edge rom s))
       (commit (mv-nth 2 (acl2::tp-cycle p (+ edge (len pins)) rom st))))
    (implies (and (natp edge)
                  (acl2::m5d-reference-history-commits-fresh-p (append pins (list p)) edge rom s)
                  commit)
             (equal (cadr commit) (acl2::tp-greedy rom (car commit)))))
  :hints (("Goal" :induct (s260-reference-after-pins pins edge rom s)
           :in-theory (union-theories '(s260-reference-after-pins endp atom len) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-advance-prefix-edge (n (len (cdr pins)))))
           :expand ((append pins (list p)) (len pins)
                    (:free (a b e r st) (acl2::m5d-reference-history-commits-fresh-p (cons a b) e r st)))
           :in-theory (union-theories '(s260-reference-after-pins nfix natp (:type-prescription len)
                  s260-advance-prefix-edge endp atom car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :expand ((append pins (list p)) (len pins)
                    (:free (e r st) (acl2::m5d-reference-history-commits-fresh-p (list p) e r st)))
           :in-theory (union-theories '(s260-reference-after-pins s260-advance-prefix-edge
                    endp atom car-cons cdr-cons (:e consp)) (theory 'minimal-theory)))))

(defthmd s260-the-reference-first-step-commits-a-fresh-token
  (b* ((before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner))
       (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) owner rom before)))
       (model (s260-reference-after-pins segment origin rom running))
       (commit (mv-nth 2 (acl2::tp-cycle p (+ origin (len segment)) rom model))))
    (implies commit (equal (cadr commit) (acl2::tp-greedy rom (car commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy
                   (acl2::history (append (append history (cons (list 1 rx) segment)) (list p))) (acl2::rom rom))
                 (:instance s260-fresh-reference-commit-on-the-edge-after-a-prefix
                   (pins (append history (cons (list 1 rx) segment))) (edge 1) (s (acl2::tp-reset)))
                 s260-reference-after-the-launch-and-running-segment)
           :expand ((len (cons (list 1 rx) segment)))
           :in-theory (union-theories '(acl2::len-of-append (:e natp) (:e binary-+)
                   commutativity-of-+ associativity-of-+ acl2::commutativity-2-of-+ car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-one-reference-record-with-its-own-effects-and-fresh-token-matches-v2
  (b* (((mv next effects commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx next)))) effects))
                  (true-listp effects)
                  (implies commit (equal (cadr commit) (acl2::tp-greedy rom (car commit)))))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :expand ((acl2::tp-v2-matches (list p) (list record) edge rom s)
                    (:free (e r st) (acl2::tp-v2-matches nil nil e r st)))
           :in-theory (union-theories '(s260-records-match-their-own-effects true-listp len
                   (:e equal) (:e binary-+) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-first-step-commit-clock-satisfies-v2-and-commits-a-fresh-greedy-token
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv & & commit) (acl2::tp-cycle p edge rom model))
       (record (nth edge (s260-observed-from-reset (append history (cons (list 1 rx) pins)) powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running) commit)
             (and (acl2::tp-v2-matches (list p) (list record) edge rom model)
                  (equal (cadr commit) (acl2::tp-greedy rom (car commit))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-first-step-commit-record-matches-the-reference-in-full
                 (:instance s260-the-reference-first-step-commits-a-fresh-token (p (list 1 finish-rx)) (rom (s260-trained-tensors)))
                 (:instance s260-one-reference-record-with-its-own-effects-and-fresh-token-matches-v2
                   (p (list 1 finish-rx)) (edge (+ (1+ (1+ (len history))) (len segment))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors)
                       (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                   (record (nth (+ (1+ (1+ (len history))) (len segment))
                              (s260-observed-from-reset (append history (cons (list 1 rx)
                                (append segment (list (list 1 finish-rx))))) powerup)))))
           :in-theory (union-theories '(s260-reference-cycle-effects-are-a-true-list)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
