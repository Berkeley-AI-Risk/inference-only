(in-package "SV")

(include-book "source-cached-step-issue-observation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags
    :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

; Relate the two preceding fetch clocks to the physical issue sample.

(defthmd s260-cached-slot-recovers-reference-and-physical-entry-facts
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (at (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx)
                  (s260-reference-running-input-p (append prefix (list (list 1 fetch-rx))) origin rom running))
             (and (s260-core-matches-running-model launched fixed running rom)
                  (s260-core-matches-running-model at fixed s rom)
                  (s260-matching-running-prefix-p prefix launched fixed origin rom running)
                  (s260-cold-service-cursor running nil)
                  (equal s (s260-reference-after-pins (append history prefix) 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape at fixed s)
                  (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
                  (s260-known-tape-word-p (nth 8 (s260-saved-cursor at fixed)) at s)
                  (not (s260-reference-cancel-p s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor (segment prefix)
                     (finish-rx fetch-rx))
                 (:instance s260-the-cached-fetch-tape-has-only-nine-bit-tokens (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-the-cached-fetch-tape-word-agrees (segment prefix) (finish-rx fetch-rx)))
           :in-theory (union-theories '(s260-cached-step-origin-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-released-cached-slot-suffix-meets-the-old-slot-input-predicates
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (at (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running))
       (edge (+ origin (len prefix))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix)
                  (s260-reference-running-input-p (append prefix slot) origin rom running))
             (and (acl2::tp-pins-p slot) (s260-released-before-clear-p slot at fixed)
                  (s260-model-without-cancel slot edge rom s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-needs-only-reference-running-inputs (pins (append prefix slot)))
                 (:instance s260-uninterrupted-running-input-splits
                   (a prefix) (b slot) (prior launched) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-released-triple-uses-the-same-physical-state-in-both-notations
  (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx))
       (at (s260-state-after-pins prefix prior fixed))
       (after (s260-state-after-pins (append (append prefix (list p0)) (list p1)) prior fixed))
       ((mv s1 & &) (s260-service-rise at p0 fixed))
       ((mv s2 & &) (s260-service-rise s1 p1 fixed)))
    (equal after s2))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-state-after-the-appended-pin (p (list 1 fetch-rx)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix (append prefix (list (list 1 fetch-rx)))) (p (list 1 wait-rx))))
           :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))

; Immediate, scalar and ordinary memory operands.

(defthmd s260-a-signed-issue-bus-is-decoded-as-its-reference-operand
  (implies (s260-fast-bus-denotes wire pair)
           (equal (s260-pin-word wire 64 t) (cadr pair)))
  :hints (("Goal" :in-theory (enable s260-fast-bus-denotes s260-pin-word
                                     4vec-part-select 4vec-rsh 4vec-zero-ext
                                     4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))))

(defthmd s260-cached-issue-samples-the-local-operand-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (issue (mv-nth 1 (s260-instrumented-rise
                          (s260-state-after-pins after-wait launched fixed) (list 1 issue-rx) fixed)))
       (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix launched fixed) fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p after-wait origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (or (s260-encodable-immediate-p pc index)
                      (s260-stored-argument-position-p pc index)))
             (equal (s260-pin-word wire 64 t) (cadr (nth index (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior launched) (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix (append prefix (list (list 1 fetch-rx)))) (prior launched) (fixed (s260-source-configuration)) (p
                       (list 1 wait-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-cached-step-issues-the-exact-immediate-or-stored-argument
                   (history (append history prefix)) (fixed (s260-source-configuration)) (initial launched) (s running))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (pins (list 1 issue-rx))
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-a-signed-issue-bus-is-decoded-as-its-reference-operand
                   (pair (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))))
                   (wire (nth index (s260-port-values (s260-operand-outputs)
                                      (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins (append (append prefix (list
                                    (list 1 fetch-rx))) (list (list 1 wait-rx))) launched (s260-source-configuration))
                                    (list 1 issue-rx) (s260-source-configuration))))))))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape
                         s260-cached-step-origin-p s260-same-service-state
                         acl2::true-listp-of-append
                         acl2::commutativity-of-+ (:e equal) (:e true-listp) (:e bitp)
                         (:e s260-projected-paths-known-p) (:e s260-operand-outputs) (:e s260-machine)
                         (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-reached-cached-issue-has-its-exact-local-operand
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before p fixed)))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (arg (nth index (cadr (acl2::m5d-inflight rom s))))
       (wire (nth index (s260-port-values (s260-operand-outputs) pre))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (or (s260-encodable-immediate-p pc index)
                      (s260-stored-argument-position-p pc index)))
             (equal (s260-pin-word wire 64 t) (cadr arg))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                 (:instance s260-cached-issue-samples-the-local-operand-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx)))
           :in-theory (theory 'minimal-theory))))

; Explicit weights and rotary coefficients.

(defthmd s260-cached-issue-samples-the-rotary-word-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (issue (mv-nth 1 (s260-instrumented-rise
                          (s260-state-after-pins after-wait launched fixed) (list 1 issue-rx) fixed)))
       (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix launched fixed) fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (index (s260-rotary-argument-position pc))
       (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p after-wait origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (s260-rotary-product-site-p pc))
             (equal (s260-pin-word wire 64 t) (cadr (nth index (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior launched) (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix (append prefix (list (list 1 fetch-rx)))) (prior launched) (fixed (s260-source-configuration)) (p
                       (list 1 wait-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance stories260k-rtl-all-eight-rotary-products-receive-the-reference-coefficient-on-clock-three
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (s
                       (s260-reference-after-pins prefix origin (s260-trained-tensors) running)) (edge (+ origin
                       (len prefix))))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (pins (list 1 issue-rx))
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-a-signed-issue-bus-is-decoded-as-its-reference-operand
                   (pair (nth (s260-rotary-argument-position (nth 2 (s260-saved-cursor (s260-state-after-pins prefix launched
                       (s260-source-configuration)) (s260-source-configuration)))) (cadr (acl2::m5d-inflight
                       (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) running)))))
                   (wire (nth (s260-rotary-argument-position (nth 2 (s260-saved-cursor (s260-state-after-pins prefix launched
                       (s260-source-configuration)) (s260-source-configuration)))) (s260-port-values (s260-operand-outputs)
                           (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins (append (append prefix (list
                               (list 1 fetch-rx))) (list (list 1 wait-rx))) launched (s260-source-configuration))
                               (list 1 issue-rx) (s260-source-configuration))))))))
           :in-theory (union-theories '(s260-same-service-state acl2::true-listp-of-append
                                        (:e equal) (:e true-listp) (:e bitp) (:e s260-projected-paths-known-p)
                                    (:e s260-operand-outputs) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-trained-ten-bit-value-denotes-a-signed-64-bit-issue-argument
  (implies (signed-byte-p 10 (cadr pair))
           (s260-fast-bus-denotes (loghead 64 (cadr pair)) pair))
  :hints (("Goal" :use ((:instance s260-a-signed-64-bit-integer-round-trips-through-the-bus
                         (v (cadr pair))))
           :in-theory (enable s260-fast-bus-denotes signed-byte-p))))

(defthmd s260-cached-issue-samples-the-explicit-trained-weight-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (issue (mv-nth 1 (s260-instrumented-rise
                          (s260-state-after-pins after-wait launched fixed) (list 1 issue-rx) fixed)))
       (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix launched fixed) fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (index 1)
       (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p after-wait origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (s260-explicit-trained-weight-site-p pc))
             (equal (s260-pin-word wire 64 t) (cadr (nth index (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior launched) (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix (append prefix (list (list 1 fetch-rx)))) (prior launched) (fixed (s260-source-configuration)) (p
                       (list 1 wait-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-an-aligned-explicit-weight-product-issues-its-reference-weight
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (model
                       (s260-reference-after-pins prefix origin (s260-trained-tensors) running)) (edge (+ origin
                       (len prefix))))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (pins (list 1 issue-rx)) (fixed
                       (s260-source-configuration)))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (pins (list 1 issue-rx))
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-a-trained-ten-bit-value-denotes-a-signed-64-bit-issue-argument
                   (pair (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running))))))
                 (:instance s260-a-signed-issue-bus-is-decoded-as-its-reference-operand
                   (pair (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))))
                   (wire (nth 1 (s260-port-values (s260-operand-outputs)
                           (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins (append (append prefix (list
                               (list 1 fetch-rx))) (list (list 1 wait-rx))) launched (s260-source-configuration))
                               (list 1 issue-rx) (s260-source-configuration))))))))
           :in-theory (union-theories '(s260-same-service-state acl2::true-listp-of-append
                                        (:e equal) (:e true-listp) (:e bitp) nth (:e signed-byte-p) default-cdr default-car
                                    (:e s260-projected-paths-known-p) (:e s260-operand-outputs) (:e s260-machine) (:e car)
                                    (:e cdr) car-cons cdr-cons s260-run-nth-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s260-every-reached-cached-issue-has-its-exact-trained-or-rotary-operand
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before p fixed)))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (arg (nth index (cadr (acl2::m5d-inflight rom s))))
       (wire (nth index (s260-port-values (s260-operand-outputs) pre))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (or (and (s260-explicit-trained-weight-site-p pc) (equal index 1))
                      (and (s260-rotary-product-site-p pc)
                           (equal index (s260-rotary-argument-position pc)))))
             (equal (s260-pin-word wire 64 t) (cadr arg))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                 (:instance s260-cached-issue-samples-the-explicit-trained-weight-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx))
                 (:instance s260-cached-issue-samples-the-rotary-word-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx)))
           :in-theory (theory 'minimal-theory))))

; Attention-cache operands and the input token.

(defthmd s260-a-signed-sixteen-bit-value-is-decoded-from-its-issue-bus-encoding
  (implies (signed-byte-p 16 (cadr pair))
           (equal (s260-pin-word (loghead 64 (cadr pair)) 64 t) (cadr pair)))
  :hints (("Goal"
           :use ((:instance s260-a-signed-64-bit-integer-round-trips-through-the-bus
                   (v (cadr pair)))
                 (:instance s260-a-signed-issue-bus-is-decoded-as-its-reference-operand
                   (wire (loghead 64 (cadr pair)))))
           :in-theory (enable s260-fast-bus-denotes signed-byte-p))))

(defthmd s260-the-live-cached-attention-transaction-has-a-signed-sixteen-bit-operand
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (q (s260-saved-cursor (s260-state-after-pins prefix launched fixed) fixed))
       (s (s260-reference-after-pins prefix origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx)
                  (s260-reference-running-input-p (append prefix (list (list 1 fetch-rx))) origin rom running)
                  (member-equal (nth 2 q) '(43 51)))
             (signed-byte-p 16 (cadr (nth 2 (cadr (acl2::m5d-inflight rom s)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                   (q (s260-saved-cursor (s260-state-after-pins prefix launched (s260-source-configuration))
                       (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-cached-issue-samples-the-attention-cache-word-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (before (s260-state-after-pins prefix launched fixed))
       (issue (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins after-wait launched fixed) (list 1 issue-rx) fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (arg (nth 2 (cadr (acl2::m5d-inflight rom s))))
       (pc (nth 2 (s260-saved-cursor before fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p after-wait origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (member-equal pc '(43 51)))
             (equal (s260-pin-word (nth 2 (s260-port-values (s260-operand-outputs) issue)) 64 t) (cadr arg))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock)
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 s260-cached-slot-recovers-reference-and-physical-entry-facts
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior launched) (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-the-released-triple-uses-the-same-physical-state-in-both-notations
                   (prior launched) (fixed (s260-source-configuration)))
                 s260-the-live-cached-attention-transaction-has-a-signed-sixteen-bit-operand
                 (:instance stories260k-rtl-a-cached-step-issues-the-signed-reference-attention-cache-word
                   (initial launched) (rom (s260-trained-tensors)) (s running)
                   (count (- (len (acl2::tp-get :tape running)) (nfix (acl2::tp-get :cached running)))))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (pins (list 1 issue-rx))
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-a-signed-sixteen-bit-value-is-decoded-from-its-issue-bus-encoding
                   (pair (nth 2 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-same-service-state
                         acl2::true-listp-of-append posp natp member-equal endp atom (:e consp)
                         (:e s260-projected-paths-known-p) (:e s260-operand-outputs) (:e s260-machine)
                         (:e true-listp) (:e bitp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-nine-bit-issue-word-decodes-to-its-own-value
  (implies (unsigned-byte-p 9 word)
           (equal (s260-pin-word word 64 t) word))
  :hints (("Goal" :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-zero-ext
                                     4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec
                                     unsigned-byte-p))))

(defthmd s260-cached-issue-samples-the-token-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx)) (issue-pin (list 1 issue-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (before (s260-state-after-pins prefix launched fixed))
       (issue (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins after-wait launched fixed) issue-pin fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (wire (nth 0 (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p (append after-wait (list issue-pin)) origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (equal (nth 2 (s260-saved-cursor before fixed)) 0))
             (equal (s260-pin-word wire 64 t) (cadar (cadr tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append (append prefix (list (list 1 fetch-rx))) (list (list 1 wait-rx))))
                       (b (list (list 1 issue-rx))))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 s260-cached-slot-recovers-reference-and-physical-entry-facts
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment (append prefix (list (list 1 fetch-rx)))) (finish-rx wait-rx))
                 (:instance s260-a-cached-running-clock-has-clear-low
                   (segment (append (append prefix (list (list 1 fetch-rx))) (list (list 1 wait-rx)))) (finish-rx issue-rx))
                 (:instance s260-the-released-triple-uses-the-same-physical-state-in-both-notations
                   (prior launched) (fixed (s260-source-configuration)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prior launched) (fixed (s260-source-configuration)) (p (list 1 fetch-rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (p (list 1 fetch-rx)) (edge origin) (rom (s260-trained-tensors)) (s running))
                 (:instance s260-a-matched-token-copy-uses-the-current-reference-tape-position
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (s
                       (s260-reference-after-pins prefix origin (s260-trained-tensors) running)) (rom (s260-trained-tensors))
                       (fixed (s260-source-configuration)))
                 (:instance s260-the-running-token-copy-feeds-the-current-tape-word-to-issue
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (s
                       (s260-reference-after-pins prefix origin (s260-trained-tensors) running)) (rom (s260-trained-tensors))
                       (edge (+ origin (len prefix))))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (pins (list 1 issue-rx)) (fixed
                       (s260-source-configuration)))
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-operand-outputs)) (pins (list 1 issue-rx))
                   (prior (s260-state-after-pins (append (append prefix (list (list 1 fetch-rx))) (list
                       (list 1 wait-rx))) launched (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-a-nine-bit-issue-word-decodes-to-its-own-value
                   (word (nth (nth 8 (s260-saved-cursor (s260-state-after-pins prefix launched (s260-source-configuration))
                       (s260-source-configuration))) (acl2::tp-get :tape (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape s260-same-service-state
                         acl2::true-listp-of-append acl2::commutativity-of-+ s260-run-nth-cons
                         (:e s260-projected-paths-known-p) (:e s260-operand-outputs) (:e s260-machine)
                         (:e true-listp) (:e bitp) (:e equal) (:e zp) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; The additional synchronous ROM response for embedding or exponential lookup.

(defthmd s260-narrow-unsigned-issue-bus-is-inside-its-sampled-word
  (implies (and (posp width) (unsigned-byte-p width wire))
           (equal (s260-pin-word wire width signedp)
                  (if signedp (logext width wire) wire)))
  :hints (("Goal"
           :use ((:instance s260-zeroextend-and-concat-an-integer-word (x wire)))
           :do-not-induct t
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh
                              4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))))


(defund s260-indexed-issue-word (op pre)
  (case op
    (:embed (s260-pin-word (s260-core-pin "weight_q" pre) 10 t))
    (:lut (s260-pin-word (s260-core-pin "exp_value" pre) 31 nil))
    (otherwise :unobserved)))

(defthmd s260-the-fast-third-clock-samples-the-indexed-reference-word
  (b* ((pins (list p0 p1 p2))
       ((mv st1 & &) (s260-service-rise prior p0 fixed))
       ((mv st2 & &) (s260-service-rise st1 p1 fixed))
       (pre (mv-nth 1 (s260-instrumented-rise st2 p2 fixed)))
       (op (car tx)))
    (implies (and (s260-fast-third-clock-p pins prior fixed tx)
                  (member-equal op '(:embed :lut)))
             (equal (s260-indexed-issue-word op pre) (cadar (last (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-narrow-unsigned-issue-bus-is-inside-its-sampled-word
                   (width 10) (signedp t) (wire (s260-core-pin "weight_q"
                     (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior p0 fixed)) p1 fixed)) p2 fixed)))))
                 (:instance s260-narrow-unsigned-issue-bus-is-inside-its-sampled-word
                   (width 31) (signedp nil) (wire (s260-core-pin "exp_value"
                     (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior p0 fixed)) p1 fixed)) p2 fixed))))))
           :in-theory (union-theories '(s260-fast-third-clock-p s260-fast-source-operands-match
                         s260-indexed-issue-word member-equal eql (:e eql) (:e equal)
                         (:e consp) (:e car) (:e cdr) (:e posp) atom endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-issue-samples-the-indexed-rom-response-after-its-two-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (fetch-pin (list 1 fetch-rx)) (wait-pin (list 1 wait-rx)) (issue-pin (list 1 issue-rx))
       (after-fetch (append prefix (list fetch-pin)))
       (after-wait (append after-fetch (list wait-pin)))
       (pre (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins after-wait launched fixed) issue-pin fixed)))
       (s (s260-reference-after-pins prefix origin rom running))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-reference-running-input-p (append after-wait (list issue-pin)) origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (member-equal (car tx) '(:embed :lut)))
             (equal (s260-indexed-issue-word (car tx) pre) (cadar (last (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append (append prefix (list (list 1 fetch-rx))) (list (list 1 wait-rx))))
                       (b (list (list 1 issue-rx))))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a (append prefix (list (list 1 fetch-rx)))) (b (list (list 1 wait-rx))))
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a prefix) (b (list (list 1 fetch-rx))))
                 s260-cached-slot-recovers-reference-and-physical-entry-facts
                 (:instance stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                   (segment prefix) (next-rx fetch-rx))
                 (:instance s260-a-released-cached-slot-suffix-meets-the-old-slot-input-predicates (slot (list
                     (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx))))
                 (:instance s260-the-released-triple-uses-the-same-physical-state-in-both-notations
                   (prior launched) (fixed (s260-source-configuration)))
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (fixed
                       (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))
                 (:instance s260-progress-domain-at-an-aligned-source-clock
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))) (fixed
                       (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins prefix origin
                       (s260-trained-tensors) running)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor
                     (s260-state-after-pins prefix launched (s260-source-configuration)) (s260-source-configuration))))
                 s260-only-checked-embedding-site-is-pc-one
                 (:instance s260-embedding-site-check-covers-every-checked-pc (n 104) (pc (nth 2 (s260-saved-cursor
                     (s260-state-after-pins prefix launched (s260-source-configuration)) (s260-source-configuration)))))
                 (:instance s260-only-two-source-instructions-are-exponential-lookups (pc (nth 2 (s260-saved-cursor
                     (s260-state-after-pins prefix launched (s260-source-configuration)) (s260-source-configuration)))))
                 (:instance s260-a-cached-embedding-prefix-supplies-its-third-clock-coefficient
                   (initial launched) (s running) (history (append history prefix)) (slot (list (list 1 fetch-rx)
                       (list 1 wait-rx) (list 1 issue-rx))))
                 (:instance s260-a-cached-exponential-prefix-supplies-its-third-clock-response
                   (initial launched) (s running) (history (append history prefix)) (slot (list (list 1 fetch-rx)
                       (list 1 wait-rx) (list 1 issue-rx))))
                 (:instance s260-the-fast-third-clock-samples-the-indexed-reference-word
                   (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx)) (prior
                       (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors)
                       (s260-reference-after-pins prefix origin (s260-trained-tensors) running)))))
           :in-theory (union-theories '(acl2::associativity-of-append binary-append
                         (:e binary-append) (:e true-listp) acl2::true-listp-of-append (:e nfix)
                         member-equal endp atom (:e consp) (:e equal) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Every direct operand in the compiled source has a checked data path.

; Each direct ALU operand has an existing data-delivery proof for its bank.

(defund s260-direct-issue-operand-covered-p (pc index)
  (or (s260-encodable-immediate-p pc index)
      (s260-stored-argument-position-p pc index)
      (and (equal pc 0) (equal index 0))
      (and (s260-explicit-trained-weight-site-p pc) (equal index 1))
      (and (s260-rotary-product-site-p pc) (equal index (s260-rotary-argument-position pc)))
      (and (member-equal pc '(43 51)) (equal index 2))))

(defun s260-all-direct-operands-at-site-are-covered (n pc)
  (if (zp n) t
    (and (s260-direct-issue-operand-covered-p pc (1- n))
         (s260-all-direct-operands-at-site-are-covered (1- n) pc))))

(defun s260-direct-operand-coverage (n)
  (if (zp n) t
    (let* ((pc (1- n)) (op (car (s260-address-instruction pc))))
      (and (s260-all-direct-operands-at-site-are-covered (s260-operation-arity op) pc)
           (s260-direct-operand-coverage pc)))))

(defthmd s260-coverage-includes-the-bounded-operand-index
  (implies (and (natp index) (< index (nfix n))
                (s260-all-direct-operands-at-site-are-covered n pc))
           (s260-direct-issue-operand-covered-p pc index))
  :hints (("Goal" :induct (s260-all-direct-operands-at-site-are-covered n pc)
           :in-theory (disable s260-direct-issue-operand-covered-p))))

(defthmd s260-coverage-includes-the-bounded-program-counter
  (implies (and (natp pc) (< pc (nfix n)) (s260-direct-operand-coverage n))
           (s260-all-direct-operands-at-site-are-covered
             (s260-operation-arity (car (s260-address-instruction pc))) pc))
  :hints (("Goal" :induct (s260-direct-operand-coverage n)
           :in-theory (disable s260-all-direct-operands-at-site-are-covered
                               s260-operation-arity s260-address-instruction))))

(defthmd s260-all-real-direct-operands-have-a-checked-source
  (implies (and (natp pc) (< pc 104) (natp index)
                (< index (s260-operation-arity (car (s260-address-instruction pc)))))
           (s260-direct-issue-operand-covered-p pc index))
  :hints (("Goal"
           :use ((:instance s260-coverage-includes-the-bounded-program-counter (n 104))
                 (:instance s260-coverage-includes-the-bounded-operand-index
                   (n (s260-operation-arity (car (s260-address-instruction pc))))))
           :in-theory (union-theories '(s260-operation-arity (:e s260-direct-operand-coverage)
                                        (:e nfix) eq eql)
                                      (theory 'minimal-theory)))))

(defthmd s260-each-real-direct-bus-samples-the-exact-cached-reference-argument
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pre (mv-nth 1 (s260-instrumented-rise before p fixed)))
       (tx (acl2::m5d-inflight rom s))
       (word (nth index (s260-port-values (s260-operand-outputs) pre))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2)
                  (natp index) (< index (s260-operation-arity (car tx))))
             (equal (s260-pin-word word 64 t) (cadr (nth index (cadr tx))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                 s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed
                       (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running)))
                 (:instance s260-progress-domain-at-an-aligned-source-clock
                   (prior (s260-state-after-pins segment launched (s260-source-configuration))) (fixed
                       (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin
                       (s260-trained-tensors) running)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor
                     (s260-state-after-pins segment launched (s260-source-configuration)) (s260-source-configuration))))
                 (:instance s260-all-real-direct-operands-have-a-checked-source (pc (nth 2 (s260-saved-cursor
                     (s260-state-after-pins segment launched (s260-source-configuration)) (s260-source-configuration)))))
                 s260-every-reached-cached-issue-has-its-exact-local-operand
                 s260-every-reached-cached-issue-has-its-exact-trained-or-rotary-operand
                 (:instance s260-cached-issue-samples-the-attention-cache-word-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx))
                 (:instance s260-cached-issue-samples-the-token-after-its-two-fetches
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment)))) (issue-rx finish-rx)))
           :in-theory (union-theories '(s260-direct-issue-operand-covered-p member-equal atom endp
                                        (:e consp) (:e equal) (:e bitp) s260-run-nth-cons
                                        (:e zp) (:e binary-+) acl2::nth-when-zp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
