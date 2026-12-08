(in-package "SV")

(include-book "source-first-step-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Connect the observed winner pin to the low nine bits of the scalar register.

(defund s260-winner-port-expressions ()
  (list (svex-lookup (make-svar :name "winner") (cadr (s260-machine)))
        (svex-lookup (make-svar :name '("core" . "winner_q")) (cadr (s260-machine)))))

(defthmd s260-winner-ports-specialize-to-the-stored-word-when-clock-is-low
  (equal (s260-specialize-expressions (s260-winner-port-expressions) '(("clk" . 0)))
         '((concat 9 (:var ("core" . "winner_q") . 1) 0)
           (concat 10 (:var ("core" . "winner_q") . 1) 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-winner-port-expressions)
                                             (:e s260-specialize-expressions) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd s260-evaluated-winner-ports-are-the-snapshot-paths
  (let ((sample (svex-alist-eval (cadr (s260-machine)) env)))
    (equal (svexlist-eval (s260-winner-port-expressions) env)
           (list (s260-pin "winner" sample) (s260-core-pin "winner_q" sample))))
  :hints (("Goal" :in-theory (enable s260-winner-port-expressions s260-pin s260-core-pin
                                    svex-env-lookup-of-svex-alist-eval svexlist-eval))))

(defthmd s260-winner-sample-bits-at-low-clock
  (implies (equal (svex-env-lookup "clk" env) 0)
           (equal (svexlist-eval (s260-winner-port-expressions) env)
                  (list (4vec-concat 9 (svex-env-lookup '(:var ("core" . "winner_q") . 1) env) 0)
                        (4vec-concat 10 (svex-env-lookup '(:var ("core" . "winner_q") . 1) env) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-winner-ports-specialize-to-the-stored-word-when-clock-is-low
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-winner-port-expressions)) (bindings '(("clk" . 0)))))
           :in-theory (e/d (s260-binding-agrees-p svexlist-eval svex-eval svex-apply)
                           (4vec-concat s260-winner-port-expressions)))))

(defthmd s260-nine-winner-bits-are-contained-in-the-ten-bit-scalar
  (equal (4vec-concat 9 (4vec-concat 10 x 0) 0) (4vec-concat 9 x 0))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))
          ("Subgoal 3.2'" :use ((:instance bitops::loghead-of-loghead-1 (m 9) (n 10) (x (car x)))
                                 (:instance bitops::loghead-of-loghead-1 (m 9) (n 10) (x (cdr x)))))))

(defthmd s260-winner-output-truncates-the-stored-scalar
  (let ((sample (svex-alist-eval (cadr (s260-machine)) env)))
    (implies (equal (svex-env-lookup "clk" env) 0)
             (equal (s260-pin "winner" sample)
                    (4vec-concat 9 (s260-core-pin "winner_q" sample) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-evaluated-winner-ports-are-the-snapshot-paths s260-winner-sample-bits-at-low-clock)
           :in-theory (union-theories '(s260-nine-winner-bits-are-contained-in-the-ten-bit-scalar cons-equal)
                                      (theory 'minimal-theory)))))

; Characterize the predecessor of the final maximum instruction.

(fgl::def-fgl-thm s260-finishing-site-is-entered-by-retiring-a-winner-row
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
           (b* ((q (list 1 0 pc age i j k ell pos limit)))
             (implies (s14-progress-domain q)
                      (b* ((row (s14-progress-row q 91))
                           (obs (car row)) (next (cadr row)))
                        (and (implies (eql (nth 4 obs) 1)
                                      (and (equal pc 103) (equal age 7)))
                             (implies (and (eql (nth 2 next) 103) (not (equal pc 103)))
                                      (and (equal pc 102) (equal age 7))))))))
  :rule-classes nil)

; Lift the checked row and the reference destination to the service edge.

(defthmd s260-low-clock-winner-is-the-saved-token-register
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
    (equal (s260-pin "winner" pre) (4vec-concat 9 (s260-physical-scalar-bits :winner prior fixed) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-winner-output-truncates-the-stored-scalar
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-scalar-register-samples-across-an-edge
                   (bank :winner) (operandp nil) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-physical-scalar-bits s260-scalar-sampled-word
                                       (:e s260-scalar-output-name) (:e s260-scalar-key-p)
                                       (:e s260-scalar-width) s260-nine-winner-bits-are-contained-in-the-ten-bit-scalar
                                       s260-service-rise s260-half-from-driving-env s260-driving-lookup-with-pin-priority
                                       car-cons cdr-cons (:e svar-fix)
                                       (:e equal) (:e 4vec-fix) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s260-fault-free-edge-uses-the-progress-row-at-its-saved-cursor
  (b* (((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
       (cursor (s260-saved-cursor prior fixed)) (row (s14-progress-row cursor 91)))
    (implies (and (bitp rx) (s14-progress-domain cursor) (s260-compute-edge-permitted-p pre))
             (and (equal (s260-saved-cursor next fixed) (cadr row))
                  (equal (s260-core-pin "done" pre) (nth 4 (car row)))
                  (equal cursor (s260-running-tuple cursor)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-row-control-and-fault-flags (pins (list 1 rx)))
                 (:instance s260-measured-cursor-is-a-tuple
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-domain-establishes-running-signals
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-bit-pins-are-four-state
                                       (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-running-edge-retires-a-winner-to-enter-the-finishing-instruction
  (b* (((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
       (cursor (s260-saved-cursor prior fixed)) (pc (nth 2 cursor))
       (next-pc (nth 2 (s260-saved-cursor next fixed))))
    (implies (and (bitp rx) (s14-progress-domain cursor) (s260-compute-edge-permitted-p pre))
             (and (implies (equal (s260-core-pin "done" pre) 1)
                           (and (equal pc 103) (equal (nth 3 cursor) 7)))
                  (implies (and (equal next-pc 103) (not (equal pc 103)))
                           (and (equal pc 102) (equal (nth 3 cursor) 7))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-fault-free-edge-uses-the-progress-row-at-its-saved-cursor
                 (:instance s260-domain-contains-typed-counters
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed)))
                   (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed))))
                 (:instance s260-finishing-site-is-entered-by-retiring-a-winner-row
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed)))
                   (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-running-tuple (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-reference-winner-and-finishing-instruction-destinations
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom) (member-equal pc '(102 103)))
             (and (equal (nth 2 tx) (if (equal pc 102) '(:winner) '(:best)))
                  (equal (acl2::tp-slot (car tx)) 8)
                  (equal (acl2::tp-get :age s) (nth 3 q)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
                 (:instance s260-explicit-args-and-final-address-of-transaction
                   (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
                 s260-aligned-transaction-has-the-current-source-operation)
           :in-theory (union-theories '(s260-site-transaction-for-cursor acl2::tp-address acl2::tp-indices
                                       acl2::tp-slot member-equal endp atom car-cons cdr-cons (:e bitp)
                                       (:e s260-address-instruction) (:e equal) (:e car) (:e cdr) (:e consp))
                                      (theory 'minimal-theory)))))

; Retiring the winner establishes agreement before the final maximum.

(defund s260-winning-scalar-agrees-at-finishing-site (prior fixed s)
  (implies (equal (nth 2 (s260-saved-cursor prior fixed)) 103)
           (s260-scalar-word-agrees :winner prior fixed s)))

(defthmd s260-a-correct-winner-retirement-marks-its-store-matched
  (implies (and (s260-writes-this-scratch-key '(:winner) tx age)
                (s260-completed-result-agrees pre tx age))
           (equal (s260-store-at-scalar-key :winner pre tx age) :matched))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-good-retirement-supplies-the-written-storage-bits
                   (addr '(:winner)) (bank :winner) (scalar t)))
           :in-theory (union-theories '(s260-store-at-scalar-key (:e s260-scalar-width) (:e posp)
                                       (:e equal) (:e car))
                                      (theory 'minimal-theory)))))

(defthmd s260-winner-is-correct-after-the-edge-that-enters-or-keeps-the-finishing-site
  (b* (((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-completed-result-agrees pre tx age)
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s))
             (s260-winning-scalar-agrees-at-finishing-site next fixed model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-running-edge-retires-a-winner-to-enter-the-finishing-instruction
                 s260-reference-winner-and-finishing-instruction-destinations
                 (:instance s260-scalar-store-determines-word-agreement (bank :winner))
                 (:instance s260-a-correct-winner-retirement-marks-its-store-matched
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
                   (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))))
           :in-theory (union-theories '(s260-core-matches-running-model
                                       s260-winning-scalar-agrees-at-finishing-site
                                       s260-writes-this-scratch-key s260-store-at-scalar-key
                                       s260-apply-last-store (:e s260-scalar-key-p) member-equal
                                       endp atom (:e equal) (:e binary-+) (:e unary--)
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-finishing-site-winner-agreement-on-one-binary-pin
  (b* (((mv next pre &) (s260-service-rise prior p fixed))
       ((mv model & &) (acl2::tp-cycle p edge rom s))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-completed-result-agrees pre tx age)
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s))
             (s260-winning-scalar-agrees-at-finishing-site next fixed model)))
  :hints (("Goal" :use (s260-binary-pin-is-a-pair
                 (:instance s260-winner-is-correct-after-the-edge-that-enters-or-keeps-the-finishing-site (rx (cadr p))))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-correct-retirements-keep-the-winner-matched-at-the-finishing-site
  (b* ((ending (s260-state-after-pins pins prior fixed))
       (model (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
                  (s260-retired-results-agree pins prior fixed edge rom s)
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s))
             (s260-winning-scalar-agrees-at-finishing-site ending fixed model)))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-finishing-site-winner-agreement-on-one-binary-pin (p (car pins)))
                 (:instance s260-first-run-done-at-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s) (s260-retired-results-agree pins prior fixed edge rom s)
                    (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
                    (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom
                                              (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-state-after-pins pins prior fixed)
                                   (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-first-run-origin-has-not-entered-the-finishing-site
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (s260-winning-scalar-agrees-at-finishing-site launched (s260-source-configuration) running))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
                   (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-winning-scalar-agrees-at-finishing-site
                                       s260-run-nth-cons (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; The final maximum leaves the reference winner intact.

(defthmd s260-reference-commit-reads-the-winner-from-its-resulting-ram
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit)
             (equal (cadr commit) (acl2::tp-read '(:winner) (acl2::tp-get :ram next) nil nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 s260-validated-engine-has-a-plan s260-reference-engine-commutes-with-serial-fields
                 (:instance acl2::m5d-pipeline-numerical-step
                   (s (s260-receiving-reference s rx)) (acl2::rom rom)))
           :in-theory (union-theories '(acl2::tp-read (:e true-listp) (:e eql)
                                       (:e butlast) (:e last) (:e endp) (:e consp)
                                       (:e equal) (:e cdr) (:e car) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-finishing-reference-reads-the-existing-winner
  (b* (((mv & pre &) (s260-service-rise prior (list 1 rx) fixed))
       ((mv & & commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       (ram (acl2::tp-get :ram s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)) commit)
             (equal (cadr commit) (acl2::tp-read '(:winner) ram nil nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-commit-reads-the-winner-from-its-resulting-ram
                 s260-running-edge-retires-a-winner-to-enter-the-finishing-instruction
                 s260-reference-winner-and-finishing-instruction-destinations
                 s260-running-reference-ram-on-every-store
                 (:instance s260-first-run-done-at-pair (p (list 1 rx)))
                 (:instance s260-ram-read-after-transaction-write (addr '(:winner)) (dst '(:best))
                   (rom nil) (tape nil) (ram (acl2::tp-get :ram s))
                   (value (nth 3 (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e true-listp) len (:e len) (:e binary-+)
                                       (:e equal) (:e consp) (:e cdr) (:e car) (:e bitp)
                                       (:e binary-+) (:e unary--) car-cons cdr-cons
                                       member-equal endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-winner-pin-agrees-with-the-nine-commit-bits
  (b* (((mv & pre &) (s260-service-rise prior (list 1 rx) fixed))
       ((mv & & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-winning-scalar-agrees-at-finishing-site prior fixed s)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)) commit)
             (equal (s260-pin "winner" pre) (loghead 9 (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-low-clock-winner-is-the-saved-token-register
                 s260-finishing-reference-reads-the-existing-winner
                 s260-running-edge-retires-a-winner-to-enter-the-finishing-instruction
                 (:instance s260-first-run-done-at-pair (p (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model
                                       s260-winning-scalar-agrees-at-finishing-site s260-scalar-word-agrees
                                       s260-reference-scalar-bits (:e s260-scalar-width) (:e true-listp) len (:e len) (:e binary-+)
                                       (:e equal) (:e consp) (:e cdr) (:e car)
                                       car-cons cdr-cons 4vec-concat 4vec->lower 4vec->upper
                                       2vec-p 2vec->val 2vec 4vec bitops::loghead-of-loghead-1
                                       bitops::logapp-of-j-0 acl2::lifix ifix (:e <) (:e nfix)
                                       (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory)))))

; Join the matching prefix and the commit edge.

(defthmd s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
  (b* ((pins (list (list 1 rx))) (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
    (implies (s260-matching-running-prefix-p pins prior fixed edge rom s)
             (and (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)))))
  :hints (("Goal" :expand ((s260-compute-segment-p (list (list 1 rx)) prior fixed)
                           (s260-model-without-cancel (list (list 1 rx)) edge rom s))
           :in-theory (union-theories '(s260-matching-running-prefix-p endp atom
                                       car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-first-step-winner-agrees-at-any-permitted-commit
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre &) (s260-service-rise ending p fixed))
       ((mv & & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-uninterrupted-running-input-p pins launched fixed origin rom running)
                  commit)
             (equal (s260-pin "winner" pre) (loghead 9 (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-first-run-origin-has-not-entered-the-finishing-site
                 (:instance s260-first-run-matches-without-assumed-retirements
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-strict-prefix-ends-in-an-aligned-state
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-correct-retirements-keep-the-winner-matched-at-the-finishing-site
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-winner-pin-agrees-with-the-nine-commit-bits
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                                       car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-first-step-commit-drives-the-nine-reference-token-bits-on-the-winner-pin
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv & pre &) (s260-service-rise ending p fixed))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (acl2::tp-pins-p pins) (s260-released-before-clear-p pins launched fixed)
                  (s260-model-without-cancel pins origin rom running)
                  (s260-reference-run-active-before-each-pin-p pins origin rom running) commit)
             (equal (s260-pin "winner" pre) (loghead 9 (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-first-step-winner-agrees-at-any-permitted-commit
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The reference commit uses the full plan's nine-bit token.

(defthmd s260-the-full-first-plan-has-a-nine-bit-reference-winner
  (let* ((rom (s260-trained-tensors)) (plan (acl2::tp-plan 0 n))
         (ans (acl2::tp-read '(:winner) (acl2::tp-run-plan plan ram rom tape) nil nil)))
    (implies (natp n) (unsigned-byte-p 9 ans)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance acl2::s14-token-prefix-is-the-real-plan-before-its-final-head (acl2::pos 0) (acl2::n n))
                 (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
                   (acl2::p (acl2::s14-token-prefix-plan n 0)) (acl2::q (acl2::tp-head (+ -1 n)))
                   (acl2::rom (s260-trained-tensors)) (acl2::ram ram) (acl2::tape tape))
                 (:instance acl2::s14-real-trained-head-publishes-the-first-index-attaining-the-maximum-over-all-512-logits
                   (acl2::pos (+ -1 n)) (acl2::tape tape) (acl2::q 0)
                   (acl2::ram (acl2::tp-run-plan (acl2::s14-token-prefix-plan n 0) ram (s260-trained-tensors) tape))))
           :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom
                                       acl2::tp-read (:e integerp) (:e binary-+) unicity-of-0 fix natp
                                       (:e equal) (:e car) (:e last) (:e butlast))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-planned-result-at-index-zero-is-the-full-plan
  (implies (equal (acl2::tp-get :index s) 0)
           (equal (acl2::m5d-final-ram rom s)
                  (acl2::tp-run-plan (acl2::tp-get :plan s) (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))
  :hints (("Goal" :expand ((acl2::tp-run-plan (acl2::tp-get :plan s) (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))
           :in-theory (union-theories '(acl2::m5d-final-ram natp nfix unicity-of-0 fix acl2::commutativity-of-+
                                       (:type-prescription acl2::tp-count) (:e unary--) (:e binary-+) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-serial-receive-preserves-the-reference-planned-result
  (equal (acl2::m5d-final-ram rom (s260-receiving-reference s rx)) (acl2::m5d-final-ram rom s))
  :hints (("Goal" :in-theory (union-theories '(acl2::m5d-final-ram s260-receiving-keeps-engine-field (:e eq))
                                             (theory 'minimal-theory)))))

(defthmd s260-running-pin-preserves-the-planned-reference-result
  (b* (((mv ref & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
             (and (equal (acl2::m5d-final-ram rom ref) (acl2::m5d-final-ram rom s))
                  (implies commit
                           (equal (cadr commit)
                                  (acl2::tp-read '(:winner) (acl2::m5d-final-ram rom s) nil nil))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 s260-validated-engine-has-a-plan s260-reference-engine-commutes-with-serial-fields
                 (:instance acl2::m5d-pipeline-numerical-step
                   (s (s260-receiving-reference s rx)) (acl2::rom rom)))
           :in-theory (union-theories '(acl2::tp-read s260-serial-receive-preserves-the-reference-planned-result
                                       (:e last) (:e butlast) (:e equal) (:e cdr) (:e car) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-binary-running-pin-preserves-the-planned-reference-result
  (b* (((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s)))
             (equal (acl2::m5d-final-ram rom ref) (acl2::m5d-final-ram rom s))))
  :hints (("Goal" :use (s260-binary-pin-is-a-pair
                 (:instance s260-running-pin-preserves-the-planned-reference-result (rx (cadr p))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-correct-running-history-preserves-the-planned-reference-result
  (b* ((model (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
             (equal (acl2::m5d-final-ram rom model) (acl2::m5d-final-ram rom s))))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
           :use ((:instance s260-binary-running-pin-preserves-the-planned-reference-result (p (car pins)))
                 (:instance s260-first-run-done-at-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-reference-after-pins pins edge rom s)
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom
                                              (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-the-planned-first-step-winner-is-nine-bits-at-launch
  (implies (s260-first-run-origin-p history rx powerup launched running origin)
           (unsigned-byte-p 9 (acl2::tp-read '(:winner) (acl2::m5d-final-ram (s260-trained-tensors) running) nil nil)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
                   (rom (s260-trained-tensors)))
                 s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-validated-engine-has-a-plan (s running) (rom (s260-trained-tensors)))
                 (:instance s260-the-planned-result-at-index-zero-is-the-full-plan
                   (s running) (rom (s260-trained-tensors)))
                 (:instance s260-the-full-first-plan-has-a-nine-bit-reference-winner
                   (n (len (acl2::tp-get :tape
                                (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (ram (acl2::tp-get :ram running)) (tape (acl2::tp-get :tape running))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-reference-coordinate
                                       s260-ready-slot-entry s260-core-matches-running-model
                                       (:type-prescription len) natp nfix cons-equal (:e equal))
                                      (theory 'minimal-theory)))))

; At commit the physical winner equals the entire reference token.

(defthmd s260-an-uninterrupted-first-step-commits-a-nine-bit-vocabulary-index
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-uninterrupted-running-input-p pins launched fixed origin rom running)
                  commit)
             (unsigned-byte-p 9 (cadr commit))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry s260-the-planned-first-step-winner-is-nine-bits-at-launch
                 (:instance s260-first-run-matches-without-assumed-retirements
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-strict-prefix-ends-in-an-aligned-state
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-correct-running-history-preserves-the-planned-reference-result
                   (pins segment) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-single-matching-compute-pin-has-permission-and-no-reference-cancel
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-running-pin-preserves-the-planned-reference-result
                   (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                                       s260-core-matches-running-model car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-on-an-uninterrupted-first-step-the-physical-winner-equals-the-reference-commit-token
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv & pre &) (s260-service-rise ending p fixed))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (acl2::tp-pins-p pins) (s260-released-before-clear-p pins launched fixed)
                  (s260-model-without-cancel pins origin rom running)
                  (s260-reference-run-active-before-each-pin-p pins origin rom running) commit)
             (and (unsigned-byte-p 9 (cadr commit)) (equal (s260-pin "winner" pre) (cadr commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-first-step-commit-drives-the-nine-reference-token-bits-on-the-winner-pin
                 (:instance s260-an-uninterrupted-first-step-commits-a-nine-bit-vocabulary-index
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p acl2::loghead-identity)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
