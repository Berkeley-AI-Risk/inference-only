(in-package "SV")

(include-book "source-scalar-defined-before-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-nth-of-evaluated-wire-list
 (implies (and (natp n) (< n (len xs))) (equal (nth n (svexlist-eval xs env)) (svex-eval (nth n xs) env)))
 :hints (("Goal" :induct (nth n xs) :in-theory (enable nth svexlist-eval len))))
(defthmd s260-last-position-wire-denotes
 (implies (unsigned-byte-p 7 (svex-env-lookup "last_q" env))
    (equal (svex-eval '(concat 7 "last_q" 0) env) (svex-env-lookup "last_q" env)))
 :hints (("Goal" :expand ((svex-eval '(concat 7 "last_q" 0) env))
    :in-theory (e/d (svexlist-eval svex-apply svex-kind svex-call->fn svex-call->args s260-string-wire-denotes s260-literal-word-evaluates
          4vec-concat 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec 2vec) (svex-eval svex-env-lookup)))))
(defthmd s260-last-position-from-specialized-row
 (implies (unsigned-byte-p 7 (svex-env-lookup "last_q" env))
    (equal (nth 14 (svexlist-eval (s260-good-row-specialized) env)) (svex-env-lookup "last_q" env)))
 :hints (("Goal" :use ((:instance s260-nth-of-evaluated-wire-list (n 14) (xs (s260-good-row-specialized))))
   :in-theory (union-theories '(s260-last-position-wire-denotes (:e s260-good-row-specialized) (:e len) (:e nth) (:e natp) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-last-position-at-input
 (equal (svex-env-lookup "last_q" (s260-source-advance-env pre)) (nth 9 (s260-port-values (s260-cursor-outputs t) pre)))
 :hints (("Goal" :in-theory (enable s260-source-advance-env s260-port-values s260-advance-paths s260-cursor-outputs svex-env-lookup))))
(defthmd s260-select-final-position-port
 (equal (nth 14 (append (s260-port-values (take 5 (s260-cursor-outputs nil)) pre) tail)) (nth 9 tail))
 :hints (("Goal" :in-theory (enable s260-cursor-outputs s260-port-values nth))))
(defthmd s260-cursor-position-width
 (implies (s14-progress-domain q) (unsigned-byte-p 7 (nth 9 q)))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain s260-progress-vector-fields) (theory 'minimal-theory)))))
(defthmd s260-project-position-from-measured-row
 (implies (equal (append (s260-port-values (take 5 (s260-cursor-outputs nil)) pre) tail) row)
    (equal (nth 9 tail) (nth 14 row)))
 :hints (("Goal" :use (s260-select-final-position-port) :in-theory (theory 'minimal-theory))))
(defthmd s260-a-live-clock-preserves-the-last-position
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (q (s260-saved-cursor prior fixed)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
     (equal (nth 9 (s260-saved-cursor next fixed)) (nth 9 q))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
     (:instance s260-running-row-from-rtl (pins (list 1 rx)))
     (:instance s260-running-sample-agrees-with-the-controller (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
     (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
     (:instance s260-cursor-position-width (q (s260-saved-cursor prior fixed)))
     (:instance s260-project-position-from-measured-row (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (tail (s260-port-values (s260-cursor-outputs t) (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed)))) (row (svexlist-eval (s260-good-core-row) (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
     (:instance s260-specialized-expressions-denote (xs (s260-good-core-row)) (bindings *s260-running-bindings*) (env (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
     (:instance s260-last-position-from-specialized-row (env (s260-source-advance-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
  :in-theory (union-theories '(s260-good-row-specialized s260-last-position-at-input s260-core-matches-running-model
       s260-select-final-position-port s260-bit-pins-are-four-state (:e 4vec-p) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-last-position-agrees-with-tape (prior fixed s)
 (equal (len (acl2::tp-get :tape s)) (+ 1 (nth 9 (s260-saved-cursor prior fixed)))))
(defthmd s260-last-position-agrees-at-first-launch
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
            (s260-last-position-agrees-with-tape launched fixed running)))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count s260-first-launch-context-from-reset
    (:instance s260-reference-launch-tape-and-serial-prefix (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))))
   :in-theory (union-theories '(s260-last-position-agrees-with-tape s260-saved-cursor s260-command-invariant s260-run-nth-cons
       eql car-cons cdr-cons (:e binary-+) (:e zp) (:type-prescription len) commutativity-of-+ associativity-of-+ unicity-of-0 fix (:e unary--)) (theory 'minimal-theory)))))
(defthmd s260-tape-extent-on-running-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) ((mv model & commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
       (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
       (s260-last-position-agrees-with-tape prior fixed s))
   (and (equal (s260-core-pin "done" pre) (if commit 1 0)) (iff commit (not (consp (acl2::tp-get :plan model))))
        (implies (not commit) (and (s260-core-matches-running-model next fixed model rom) (s260-last-position-agrees-with-tape next fixed model))))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair s260-first-run-done-at-pair
     (:instance s260-running-reference-effects-and-storage (rx (cadr p))) (:instance s260-a-live-clock-preserves-the-last-position (rx (cadr p)))
     (:instance s260-serial-engine-transaction-cursor (rx (cadr p))))
   :in-theory (union-theories '(s260-last-position-agrees-with-tape s260-core-matches-running-model (:e bitp) eql) (theory 'minimal-theory)))))
(defthmd s260-tape-extent-through-any-running-prefix
 (b* ((ending (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)))
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom) (s260-last-position-agrees-with-tape prior fixed s)
        (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s) (consp (acl2::tp-get :plan model)))
    (and (s260-core-matches-running-model ending fixed model rom) (s260-last-position-agrees-with-tape ending fixed model))))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
   :in-theory (union-theories '(s260-compute-model-induct s260-state-after-pins s260-ordinary-state-successor s260-reference-after-pins
       s260-model-without-cancel acl2::tp-pins-p s260-compute-segment-p endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use ((:instance s260-tape-extent-on-running-pin-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
     (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
     (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
     (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
   :in-theory (union-theories '(s260-ordinary-state-successor endp atom car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory)))))

(include-book "stage-47/reference-fitted-scalar-widths/reference-fitted-scalar-widths" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s260-reference-shadow-runs-the-same-pin-history
 (equal (car (acl2::m5d-reference-cache-shadows-through history edge rom s shadow dirty)) (s260-reference-after-pins history edge rom s))
 :hints (("Goal" :induct (acl2::m5d-reference-cache-shadows-through history edge rom s shadow dirty)
  :in-theory (union-theories '(acl2::m5d-reference-cache-shadows-through s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-physical-pins-join
 (implies (natp edge)
  (equal (s260-reference-after-pins (append a b) edge rom s)
    (s260-reference-after-pins b (+ edge (len a)) rom (s260-reference-after-pins a edge rom s))))
 :hints (("Goal" :induct (s260-reference-after-pins a edge rom s)
   :in-theory (e/d (s260-reference-after-pins binary-append len endp natp nfix) (acl2::tp-cycle)))))
(defthmd s260-reached-scalar-lane-widths-are-the-source-widths
 (implies (s260-scalar-key-p bank) (equal (acl2::m5d-original-scalar-width bank) (s260-scalar-width bank)))
 :hints (("Goal" :in-theory (enable s260-scalar-key-p acl2::m5d-original-scalar-width s260-scalar-width s260-scalar-description member-equal assoc-equal))))
(defthmd s260-trained-tensors-are-the-original-trained-rom
 (equal (s260-trained-tensors) (acl2::stories260k-fixed-rom))
 :hints (("Goal" :in-theory (union-theories '(s260-trained-tensors acl2::stories260k-fixed-rom) (theory 'minimal-theory)))))
(defthmd s260-canonical-logical-cursor-in-a-running-state
 (implies (s14-progress-domain q)
  (equal (acl2::m5d-logical-cursor (list 1 0 (nth 2 q) (nth 3 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (nth 9 q))) (acl2::m5d-logical-cursor q)))
 :hints (("Goal" :use (s260-source-legal-registers-identify-live-coordinates)
    :in-theory (union-theories '(acl2::m5d-logical-cursor s260-run-nth-cons (:e nth) (:e binary-+) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-coordinate-refines-the-original-scalar-contract
 (b* ((rom (s260-trained-tensors)) (ref (s260-reference-after-pins pins edge rom (acl2::tp-reset))))
  (implies (and (s14-progress-domain q) (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor q))
                (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 q))))
      (acl2::m5d-original-scalar-transaction-fits (acl2::m5d-inflight rom ref))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-canonical-logical-cursor-in-a-running-state s260-source-legal-registers-identify-live-coordinates
     (:instance acl2::m5d-every-reached-original-transaction-fits-the-scalar-lanes (acl2::history pins) (acl2::edge edge) (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q))))
    :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom s260-reference-shadow-runs-the-same-pin-history) (theory 'minimal-theory)))))

(defthmd s260-selected-scalar-argument-fits-the-source
 (implies (and (acl2::m5d-original-scalar-arguments-fit args) (member-equal pair args))
      (acl2::m5d-original-scalar-value-fits (car pair) (cadr pair)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len acl2::m5d-original-scalar-arguments-fit member-equal endp atom
       (:e consp) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-scalar-value-fits-its-port
 (implies (s260-scalar-key-p bank)
   (equal (acl2::m5d-original-scalar-value-fits (list bank) value) (signed-byte-p (s260-scalar-width bank) value)))
 :hints (("Goal" :use (s260-scalar-row-properties)
    :in-theory (union-theories '(acl2::m5d-original-scalar-value-fits s260-reached-scalar-lane-widths-are-the-source-widths
       posp (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-fitted-transaction-fits-the-source-scalar-fields
 (implies (and (acl2::m5d-original-scalar-transaction-fits tx) (s260-scalar-key-p bank))
   (and (implies (and (member-equal pair (cadr tx)) (equal (car pair) (list bank))) (signed-byte-p (s260-scalar-width bank) (cadr pair)))
        (implies (equal (nth 2 tx) (list bank)) (signed-byte-p (s260-scalar-width bank) (nth 3 tx)))))
 :hints (("Goal" :use ((:instance s260-selected-scalar-argument-fits-the-source (args (cadr tx)))
      (:instance s260-source-scalar-value-fits-its-port (value (cadr pair))) (:instance s260-source-scalar-value-fits-its-port (value (nth 3 tx))))
   :in-theory (union-theories '(acl2::m5d-original-scalar-transaction-fits) (theory 'minimal-theory)))))
(defthmd s260-selected-scalar-is-the-instrumented-register
 (b* (((mv & pre post) (s260-service-rise prior pins fixed)) ((mv & pres posts) (s260-instrumented-rise prior pins fixed)))
  (implies (s260-scalar-key-p bank)
   (and (equal (s260-scalar-sampled-word bank operandp pres) (s260-scalar-sampled-word bank operandp pre))
        (equal (s260-scalar-sampled-word bank operandp posts) (s260-scalar-sampled-word bank operandp post)))))
 :hints (("Goal" :use (s260-scalar-register-paths-carry (:instance s260-original-groups-on-both-edges (paths (s260-scalar-paths bank operandp))))
   :in-theory (union-theories '(s260-high-regs-preserved-p s260-scalar-port-at-one-path cons-equal) (theory 'minimal-theory)))))
(defthmd s260-observing-a-signed-word-restores-its-exact-value
 (implies (and (posp width) (signed-byte-p width value))
    (equal (s260-pin-word (loghead width value) width t) value))
 :hints (("Goal" :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
      4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec))))

(defthmd s260-reference-after-the-launch-and-running-segment
 (equal (s260-reference-after-pins (append history (cons (list 1 rx) segment)) 1 rom (acl2::tp-reset))
   (s260-reference-after-pins segment (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))
 :hints (("Goal" :use ((:instance s260-reference-physical-pins-join (a history) (b (cons (list 1 rx) segment)) (edge 1) (s (acl2::tp-reset))))
  :expand ((:free (edge s) (s260-reference-after-pins (cons (list 1 rx) segment) edge rom s)))
  :in-theory (union-theories '(natp nfix endp atom (:e natp) (:e <) (:type-prescription len) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-scalar-contract-after-first-step
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
    (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
    ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
    (model (s260-reference-after-pins segment (1+ owner) rom running)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
    (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model)))
    (acl2::m5d-original-scalar-transaction-fits (acl2::m5d-inflight rom model))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
    (:instance s260-last-position-agrees-at-first-launch (rom (s260-trained-tensors))) (:instance s260-tape-extent-through-any-running-prefix (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
    (:instance s260-source-coordinate-refines-the-original-scalar-contract (pins (append history (cons (list 1 rx) segment))) (edge 1) (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
   :in-theory (union-theories '(s260-reference-after-the-launch-and-running-segment s260-last-position-agrees-with-tape s260-core-matches-running-model eql)
    (theory 'minimal-theory)))))

(defthm stories260k-rtl-all-reached-scalar-reads-and-writes-fit-the-source-registers-exactly
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (owner (1+ (len history))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
      (model (s260-reference-after-pins segment (1+ owner) rom running)) (tx (acl2::m5d-inflight rom model)) (width (s260-scalar-width bank)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (s260-scalar-key-p bank))
     (and (implies (and (equal (car pair) (list bank)) (member-equal pair (cadr tx))) (signed-byte-p width (cadr pair)))
          (implies (equal (nth 2 tx) (list bank)) (signed-byte-p width (nth 3 tx))))))
 :hints (("Goal" :use (s260-running-scalar-contract-after-first-step
     (:instance s260-fitted-transaction-fits-the-source-scalar-fields (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
   :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthm stories260k-rtl-a-matching-latest-scalar-store-delivers-the-exact-signed-operand-at-the-observer
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (owner (1+ (len history))) (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
      (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))
      (tx (acl2::m5d-inflight rom model)) (status (s260-last-scalar-store bank segment launched fixed (1+ owner) rom running))
      (pre (mv-nth 1 (s260-service-rise ending (list 1 fetch-rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise ending (list 1 fetch-rx) fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (bitp fetch-rx) (s260-compute-edge-permitted-p pre) (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
       (s260-scalar-key-p bank) (equal (car pair) (list bank)) (member-equal pair (cadr tx)))
      (and status (implies (eq status :matched) (equal (s260-pin-word (s260-scalar-sampled-word bank t post) (s260-scalar-width bank) t) (cadr pair))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-every-named-scalar-fetch-after-first-step-has-a-preceding-store-and-returns-its-latest-result-bits (rom (s260-trained-tensors)))
     stories260k-rtl-all-reached-scalar-reads-and-writes-fit-the-source-registers-exactly s260-scalar-row-properties
     (:instance s260-selected-scalar-is-the-instrumented-register (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (pins (list 1 fetch-rx)) (operandp t))
     (:instance s260-observing-a-signed-word-restores-its-exact-value (width (s260-scalar-width bank)) (value (cadr pair))))
   :in-theory (union-theories '(eq) (theory 'minimal-theory)))) :rule-classes nil)
