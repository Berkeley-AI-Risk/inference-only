(in-package "SV")

(include-book "source-cached-step-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-stored-payloads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Use the trained transaction to decode stored operands without truncation.

(defthmd s260-all-reached-stored-arguments-fit-their-source-widths
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history edge rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (bank (car (s260-source-operand-template pc index)))
       (tx (acl2::m5d-inflight rom ref))
       (pair (nth index (cadr tx))))
    (implies (and (s260-core-matches-running-model prior fixed ref rom)
                  (s260-last-position-agrees-with-tape prior fixed ref)
                  (s260-stored-argument-position-p pc index))
             (signed-byte-p (s260-stored-operand-width bank) (cadr pair))))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((s260-scalar-key-p (car (s260-source-operand-template
                                            (nth 2 (s260-saved-cursor prior fixed)) index))))
              :use (s260-an-aligned-scratch-argument-position-fits-its-source-width
                 (:instance s260-stored-position-selects-a-register
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-stored-operand-paths-span-the-scalar-and-ordinary-read-registers
                   (snapshot nil)
                   (bank (car (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) index))))
                 (:instance s260-source-coordinate-refines-the-original-scalar-contract
                   (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance s260-fitted-transaction-fits-the-source-scalar-fields
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset))))
                   (bank (car (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) index)))
                   (pair (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                  (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset)))))))
                 (:instance s260-named-or-scratch-argument-of-the-current-instruction-identifies-the-reference-pair
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history edge (s260-trained-tensors) (acl2::tp-reset)))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         (:e binary-+) commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-step-issues-the-exact-immediate-or-stored-argument
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (s260-encodable-immediate-p pc index) (s260-stored-argument-position-p pc index))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (s260-fast-bus-denotes (nth index (s260-port-values (s260-operand-outputs) issue)) pair)))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((s260-encodable-immediate-p (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)) index))
           :use ((:instance s260-current-immediate-is-on-the-issue-bus-after-two-intake-clocks
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))))
                 (:instance stories260k-rtl-a-cached-step-issues-scalar-and-scratch-operands-from-their-correct-stores
                   (rom (s260-trained-tensors)))
                 (:instance s260-all-reached-stored-arguments-fit-their-source-widths
                   (prior (s260-state-after-pins prefix initial fixed)) (edge 1))
                 (:instance s260-stored-operand-fits-the-issue-bus-width
                   (bank (car (s260-source-operand-template
                               (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)) index))))
                 (:instance s260-stored-word-encoding-is-numeric
                   (width (s260-stored-operand-width (car (s260-source-operand-template
                               (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)) index))))
                   (v (cadr (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors)
                              (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
           :in-theory (union-theories '(s260-fast-bus-denotes s260-stored-position-selects-a-register
                         s260-64-bit-bus-decodes-the-signed-register-value s260-signed-word-already-fits
                         (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-step-issues-the-exact-ordinary-argument
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (pair (nth index (cadr (acl2::m5d-inflight rom model))))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-exact-argument-position-p pc index pair)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (s260-fast-bus-denotes (nth index (s260-port-values (s260-operand-outputs) issue)) pair)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-step-issues-the-exact-immediate-or-stored-argument)
           :in-theory (union-theories '(s260-exact-argument-position-p) (theory 'minimal-theory)))))

; A short slot samples only its selected operands on the issue clock.

(defthmd s260-a-cached-local-fast-operation-reads-its-exact-operands
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (post-fetch (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-ordinary-fast-input-domain pc tx)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (s260-fast-source-operands-match tx
               (s260-core-pin "arg0" post-fetch) (s260-core-pin "arg1" post-fetch)
               (s260-core-pin "arg2" post-fetch) (s260-core-pin "arg3" post-fetch)
               (s260-core-pin "weight_q" post-fetch) (s260-core-pin "exp_value" post-fetch))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 0) )
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 1) )
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 2) )
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 3) )
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise
                     (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                 (list 1 fetch-rx) fixed))
                     (list 1 wait-rx) fixed))) (pins (list 1 issue-rx)))
                 (:instance s260-four-selected-positions-supply-the-ordinary-fast-operands
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (words (s260-port-values (s260-operand-outputs)
                     (mv-nth 1 (s260-service-rise
                       (mv-nth 0 (s260-service-rise
                         (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                     (list 1 fetch-rx) fixed))
                         (list 1 wait-rx) fixed))
                       (list 1 issue-rx) fixed))))
                   (weight (s260-core-pin "weight_q"
                     (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise
                         (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                     (list 1 fetch-rx) fixed))
                         (list 1 wait-rx) fixed))
                       (list 1 issue-rx) fixed))))
                   (exp (s260-core-pin "exp_value"
                     (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise
                         (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                     (list 1 fetch-rx) fixed))
                         (list 1 wait-rx) fixed))
                       (list 1 issue-rx) fixed))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-released-triple-supplies-the-local-fast-operands
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
)
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-ordinary-fast-input-domain pc tx)
                  (acl2::tp-pins-p (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail))
                  (s260-released-before-clear-p (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail) prior fixed)
                  (s260-model-without-cancel (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail) edge rom model))
             (s260-fast-third-clock-p (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail) prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-local-fast-operation-reads-its-exact-operands
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))))
                 (:instance s260-positive-fast-register-arity-means-an-ordinary-alu-operation
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))
           :in-theory (union-theories '(s260-fast-third-clock-p s260-short-issue-status-p
                         atom eq (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-ordinary-fast-slot-supplies-the-third-clock-operands
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-ordinary-fast-input-domain pc tx)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-fast-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs
                   (prior (s260-state-after-pins prefix initial fixed))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial fixed)))
                 (:instance s260-the-released-triple-supplies-the-local-fast-operands
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-cached-fast-slots-with-local-operands-retire-correctly
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (end (s260-state-after-pins slot prior fixed))
       (ref (s260-reference-after-pins slot edge rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (s260-scalar-and-immediate-fast-site-p pc)
                      (s260-ordinary-fast-input-domain pc tx))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx end fixed rom ref)
                  (implies (<= 3 (len slot))
                           (equal (s260-saved-simple-result end fixed)
                                  (loghead 64 (nth 3 tx)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-ordinary-fast-slot-supplies-the-third-clock-operands
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)))
                 (:instance s260-scalar-fast-sites-satisfy-the-argument-domain
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-positive-fast-register-arity-means-an-ordinary-alu-operation
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
                   (pins slot)
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

; Classify the reached ordinary ALU sites by their operand sources.

(defund s260-local-fast-position-p (pc index)
  (or (s260-encodable-immediate-p pc index) (s260-stored-argument-position-p pc index)))

(defund s260-local-fast-site-p (pc)
  (let ((n (s260-fast-register-arity (car (s260-address-instruction pc)))))
    (and (< 0 n) (s260-local-fast-position-p pc 0)
         (or (< n 2) (s260-local-fast-position-p pc 1))
         (or (< n 3) (s260-local-fast-position-p pc 2))
         (or (< n 4) (s260-local-fast-position-p pc 3)))))

(defun s260-uncovered-local-fast-sites (n)
  (if (zp n) nil
    (let ((pc (1- n)))
      (if (and (< 0 (s260-fast-register-arity (car (s260-address-instruction pc))))
               (not (s260-local-fast-site-p pc)))
          (cons pc (s260-uncovered-local-fast-sites pc))
        (s260-uncovered-local-fast-sites pc)))))

(defthmd s260-reached-local-fast-position-fits-the-physical-register
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom ref)))
    (implies (and (s260-core-matches-running-model prior fixed ref rom)
                  (s260-last-position-agrees-with-tape prior fixed ref)
                  (s260-local-fast-position-p pc index))
             (s260-exact-argument-position-p pc index (nth index (cadr tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-all-reached-stored-arguments-fit-their-source-widths (edge 1)))
           :in-theory (union-theories '(s260-local-fast-position-p s260-exact-argument-position-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-local-fast-site-has-its-reference-operand-domain
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom ref)))
    (implies (and (s260-core-matches-running-model prior fixed ref rom)
                  (s260-last-position-agrees-with-tape prior fixed ref)
                  (s260-local-fast-site-p pc))
             (s260-ordinary-fast-input-domain pc tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-transaction-has-the-current-source-operation
                   (rom (s260-trained-tensors)) (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reached-local-fast-position-fits-the-physical-register (index 0))
                 (:instance s260-reached-local-fast-position-fits-the-physical-register (index 1))
                 (:instance s260-reached-local-fast-position-fits-the-physical-register (index 2))
                 (:instance s260-reached-local-fast-position-fits-the-physical-register (index 3)))
           :in-theory (union-theories '(s260-local-fast-site-p s260-ordinary-fast-input-domain)
                                      (theory 'minimal-theory)))))

(defthmd s260-find-each-uncovered-local-fast-site
  (implies (and (natp pc) (< pc (nfix n))
                (< 0 (s260-fast-register-arity (car (s260-address-instruction pc))))
                (not (s260-local-fast-site-p pc)))
           (member-equal pc (s260-uncovered-local-fast-sites n)))
  :hints (("Goal" :induct (s260-uncovered-local-fast-sites n)
           :in-theory (union-theories '(s260-uncovered-local-fast-sites natp nfix zp
                         (:e equal) (:e not) member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/3" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-uncovered-local-fast-sites natp nfix zp
                         (:e equal) (:e not) member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-uncovered-local-fast-sites natp nfix zp
                         (:e equal) (:e not) member-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-token-copy-is-the-only-ordinary-alu-site-with-a-nonlocal-read
  (implies (and (natp pc) (< pc 104)
                (< 0 (s260-fast-register-arity (car (s260-address-instruction pc))))
                (not (equal pc 0)))
           (s260-local-fast-site-p pc))
  :hints (("Goal" :use ((:instance s260-find-each-uncovered-local-fast-site (n 104)))
           :in-theory (union-theories '((:e s260-uncovered-local-fast-sites)
                         (:e nfix) member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-alu-slot-with-local-operands-retires-correctly
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (end (s260-state-after-pins slot prior fixed))
       (ref (s260-reference-after-pins slot edge rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (< 0 (s260-fast-register-arity (car tx))) (not (equal pc 0))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx end fixed rom ref)
                  (implies (<= 3 (len slot))
                           (equal (s260-saved-simple-result end fixed)
                                  (loghead 64 (nth 3 tx)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-cached-fast-slots-with-local-operands-retire-correctly
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)))
                 (:instance s260-running-register-limits-for-bank-strobes
                   (q (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                 (:instance s260-the-token-copy-is-the-only-ordinary-alu-site-with-a-nonlocal-read
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed))))
                 (:instance s260-an-aligned-local-fast-site-has-its-reference-operand-domain
                   (prior (s260-state-after-pins prefix initial fixed))))
           :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory))))
  :rule-classes nil)

; The multiplier receives local operands or the exact addressed cache word.

(defthmd s260-a-cached-local-product-has-its-reference-buses
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (edge (+ origin (len prefix)))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))) )
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (s260-product-stored-input-domain pc tx))
             (s260-product-operands sample (s260-product-code tx)
               (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 0)
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 1)
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 2)
                   (fixed (s260-source-configuration)))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx))
                   (fixed (s260-source-configuration)))
                 (:instance s260-stored-product-positions-encode-the-selected-words
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration)) (s260-source-configuration))))
                   (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (sample (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-attention-product-has-its-reference-buses
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (edge (+ origin (len prefix)))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model)))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (s260-attention-product-input-domain pc tx)
                  (signed-byte-p 16 (cadr (nth 2 (cadr tx))))
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                  (s260-cached-prefix-agrees-p initial s))
             (s260-product-operands sample (s260-product-code tx)
               (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 0)
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 1)
                   (fixed (s260-source-configuration)))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-a-cached-step-issues-the-signed-reference-attention-cache-word
                   (rom (s260-trained-tensors)))
                 (:instance s260-attention-product-operands-from-the-three-observed-buses
                   (buses (s260-port-values (s260-operand-outputs) (mv-nth 1 (s260-service-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))
                   (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (sample (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-attention-product-input-domain member-equal (:e equal) (:e member-equal)) (theory 'minimal-theory)))))

(defthmd s260-the-released-triple-supplies-the-cached-product-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (start (nfix (acl2::tp-get :cached s)))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (s260-product-stored-input-domain pc tx)
                      (and (s260-attention-product-input-domain pc tx)
                           (signed-byte-p 16 (cadr (nth 2 (cadr tx))))
                           (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                           (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                           (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                           (s260-cached-prefix-agrees-p initial s)))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-local-product-has-its-reference-buses
                 s260-a-cached-attention-product-has-its-reference-buses
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (edge (+ origin (len prefix)))))
           :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p
                         atom (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-product-slot-supplies-its-third-clock-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (s260-product-stored-input-domain pc tx)
                      (and (s260-attention-product-input-domain pc tx)
                           (signed-byte-p 16 (cadr (nth 2 (cadr tx))))
                           (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                           (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                           (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                           (s260-cached-prefix-agrees-p initial s)))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-product-inputs
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-the-released-triple-supplies-the-cached-product-operands
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-cached-product-with-local-or-cache-inputs-retires-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (s260-product-stored-input-domain pc tx)
                      (and (s260-attention-product-input-domain pc tx)
                           (signed-byte-p 16 (cadr (nth 2 (cadr tx))))
                           (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                           (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                           (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                           (s260-cached-prefix-agrees-p initial s)))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) 8) (s260-product-input-widths-p tx))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-product-slot-supplies-its-third-clock-operands
                 (:instance stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))) (pins slot)))
           :in-theory (union-theories '(s260-product-stored-input-domain s260-attention-product-input-domain
                         s260-product-transaction-p member-equal (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; For these sites the trained execution supplies the multiplier bounds.

(defund s260-local-product-site-p (pc)
  (or (s260-nine-product-site-p pc) (member-equal pc '(3 60 91)) (equal pc 44)))

(defthmd s260-the-reached-local-product-fits-the-source-multiplier
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-local-product-site-p pc))
             (and (s260-product-stored-input-domain pc tx) (s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance s260-the-live-square-accumulation-satisfies-the-stored-product-domain
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-the-reached-score-product-fits-its-multiplier-and-operand-buses
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-every-reached-scalar-or-gate-product-fits-its-source-inputs
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         s260-local-product-site-p (:e equal) (:e binary-+) commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-thirteen-cached-products-with-local-operands-retire-correctly
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-local-product-site-p pc)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-a-cached-product-with-local-or-cache-inputs-retires-the-reference-word
                   (count 0))
                 (:instance s260-the-reached-local-product-fits-the-source-multiplier
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthmd s260-the-reached-attention-product-fits-the-source-multiplier
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (or (equal pc 43) (equal pc 51)))
             (and (s260-attention-product-input-domain pc tx)
                  (s260-product-input-widths-p tx)
                  (signed-byte-p 16 (cadr (nth 2 (cadr tx)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance s260-the-live-score-transaction-has-exact-attention-product-inputs
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-the-live-value-transaction-has-exact-attention-product-inputs
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         member-equal (:e member-equal) (:e equal) (:e binary-+)
                         commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-both-cached-attention-products-retire-their-reference-results
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 43) (equal pc 51))
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                  (s260-cached-prefix-agrees-p initial s)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model) (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-a-cached-product-with-local-or-cache-inputs-retires-the-reference-word
                 (:instance s260-the-reached-attention-product-fits-the-source-multiplier
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
