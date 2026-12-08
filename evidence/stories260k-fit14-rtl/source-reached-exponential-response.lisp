(in-package "SV")

(include-book "source-exponential-transactions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Tie the reference lookup value and the measured ROM response to the same
; reached slot, from the age-zero fetch through the age-two issue sample.

(defthmd s260-the-reference-exponential-read-only-depends-on-rom
  (equal (acl2::tp-read (list :rom :exp 0 0 idx) ram rom tape)
         (acl2::tp-read (list :rom :exp 0 0 idx) nil rom nil))
  :hints (("Goal" :in-theory (enable acl2::tp-read))))

(defthmd s260-a-logical-exponential-lookup-records-the-reference-word
  (b* ((tx (acl2::tp-transaction (list (list :lut dst '(:a)) env) ram rom tape))
       (entry (acl2::tp-read (list :rom :exp 0 0
                             (max 0 (min 4096 (cadr (nth 0 (cadr tx))))))
                           nil rom nil)))
    (and (equal (car tx) :lut)
         (equal (cadar (last (cadr tx))) entry)
         (equal (nth 3 tx) entry)))
  :hints (("Goal"
           :use ((:instance s260-the-reference-exponential-read-only-depends-on-rom
                    (idx (max 0 (min 4096 (acl2::tp-read '(:a) ram rom tape))))))
           :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-address
                              acl2::tp-indices)
                  (acl2::tp-read acl2::tp-value min max))
           :do-not-induct t)))

(defthmd s260-the-lookup-sites-have-one-reference-operand-a
  (implies (or (equal pc 48) (equal pc 76))
           (equal (s260-address-instruction pc)
                  (list :lut (cadr (s260-address-instruction pc)) '(:a))))
  :hints (("Goal" :cases ((equal pc 48))
           :in-theory (union-theories '((:e s260-address-instruction) (:e equal) (:e car) (:e cdr))
                                     (theory 'minimal-theory)))))

(defthmd s260-the-model-lookup-sites-append-the-reference-rom-entry
  (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape))
       (entry (acl2::tp-read (list :rom :exp 0 0
                             (max 0 (min 4096 (cadr (nth 0 (cadr tx))))))
                           nil rom nil)))
    (implies (or (equal pc 48) (equal pc 76))
             (and (equal (car tx) :lut)
                  (equal (cadar (last (cadr tx))) entry)
                  (equal (nth 3 tx) entry))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-lookup-sites-have-one-reference-operand-a
                 (:instance s260-a-logical-exponential-lookup-records-the-reference-word
                   (dst (cadr (s260-address-instruction pc)))
                   (env (s260-reference-index-env i j k ell pos))))
           :in-theory (union-theories '(s260-model-transaction-at-source-site)
                                     (theory 'minimal-theory)))))

(defthmd s260-the-reached-lookup-result-is-the-trained-rom-word-at-its-clamped-scalar
  (b* ((tx (acl2::m5d-inflight (s260-trained-tensors) s))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (idx (max 0 (min 4096 (cadr (nth 0 (cadr tx))))))
       (entry (acl2::tp-read (list :rom :exp 0 0 idx) nil (s260-trained-tensors) nil)))
    (implies (and (s260-core-matches-running-model prior fixed s (s260-trained-tensors))
                  (or (equal pc 48) (equal pc 76)))
             (and (equal (car tx) :lut)
                  (equal (cadar (last (cadr tx))) entry)
                  (equal (nth 3 tx) entry))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0) (rom (s260-trained-tensors)))
                 (:instance s260-the-model-lookup-sites-append-the-reference-rom-entry
                   (pc (nth 2 (s260-saved-cursor prior fixed)))
                   (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (rom (s260-trained-tensors)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor (:e bitp))
                                     (theory 'minimal-theory)))))

(defthmd s260-an-integer-lookup-index-clamps-to-a-valid-address
  (implies (integerp scalar)
           (and (natp (max 0 (min 4096 scalar)))
                (<= (max 0 (min 4096 scalar)) 4096))))

(defthmd s260-a-reached-exponential-site-requests-on-the-second-clock
  (b* ((pc (nth 2 (s260-saved-cursor prior fixed)))
       ((mv next pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       (pre1 (mv-nth 1 (s260-service-rise next (list 1 wait-rx) fixed)))
       (sample (mv-nth 1 (s260-instrumented-rise next (list 1 wait-rx) fixed))))
    (implies (and (bitp fetch-rx) (bitp wait-rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p s))
                  (or (equal pc 48) (equal pc 76)))
             (and (s260-compute-edge-permitted-p pre0)
                  (equal (s260-port-values (s260-exp-paths *s260-exp-request-port-signals*) sample)
                         '(1 1 0)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                 (:instance s260-synchronized-intake-clock (rx fetch-rx))
                 (:instance s260-a-matched-age-one-lookup-asserts-the-released-exponential-request
                   (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))
                   (rx wait-rx)))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-signed64-scalars-are-integerp
  (implies (signed-byte-p 64 x) (integerp x)))

(defthm s260-first-step-lookup-sites-send-a-released-request-on-clock-two
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       ((mv after-fetch pre0 &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       (pre1 (mv-nth 1 (s260-service-rise after-fetch (list 1 wait-rx) fixed)))
       (sample (mv-nth 1 (s260-instrumented-rise after-fetch (list 1 wait-rx) fixed))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 48) (equal pc 76))
                  (bitp fetch-rx) (bitp wait-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)))
             (and (s260-compute-edge-permitted-p pre0)
                  (equal (s260-pin '("core" "exponential" . "request_valid_i") sample) 1)
                  (equal (s260-pin '("core" "exponential" . "rst_n") sample) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") sample) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix
                   (rom (s260-trained-tensors)))
                 (:instance s260-a-reached-exponential-site-requests-on-the-second-clock
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-port-values s260-pin
                                      (:e s260-exp-paths) (:e equal) (:e car) (:e cdr)
                                      car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm s260-first-step-lookup-sites-send-the-legal-clamped-reference-index
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv after-fetch pre0 &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise after-fetch (list 1 wait-rx) fixed))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 48) (equal pc 76))
                  (bitp fetch-rx) (bitp wait-rx)
                  (s260-compute-edge-permitted-p pre0)
                  (not (s260-reference-cancel-p model)))
             (and (natp (s260-pin '("core" "exponential" . "index_i") sample))
                  (<= (s260-pin '("core" "exponential" . "index_i") sample) 4096)
                  (equal (s260-pin '("core" "exponential" . "index_i") sample)
                         (max 0 (min 4096 (cadr (nth 0 (cadr tx)))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (
                 stories260k-rtl-both-reached-exponential-lookups-request-the-clamped-reference-index
                 s260-first-step-exponential-sites-supply-the-signed-reference-scalar-on-clock-two
                 (:instance s260-signed64-scalars-are-integerp (x (cadr (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))))
                 (:instance s260-an-integer-lookup-index-clamps-to-a-valid-address (scalar (cadr (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))))))
           :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-both-first-step-lookup-sites-supply-the-trained-response-at-issue
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv after-fetch pre0 &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       ((mv after-wait pre1 &) (s260-service-rise after-fetch (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-instrumented-rise after-wait (list 1 issue-rx) fixed))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 48) (equal pc 76))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)))
             (and (equal (car tx) :lut)
                  (equal (s260-core-pin "exp_valid" issue) 1)
                  (equal (s260-core-pin "exp_fault" issue) 0)
                  (unsigned-byte-p 31 (s260-core-pin "exp_value" issue))
                  (equal (s260-core-pin "exp_value" issue) (cadar (last (cadr tx))))
                  (equal (s260-core-pin "exp_value" issue) (nth 3 tx)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix
                   (rom (s260-trained-tensors)))
                 s260-first-step-lookup-sites-send-a-released-request-on-clock-two
                 s260-first-step-lookup-sites-send-the-legal-clamped-reference-index
                 (:instance stories260k-rtl-a-released-exponential-request-delivers-the-reference-value-to-the-core-next-clock
                    (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration)))) (request-rx wait-rx) (response-rx issue-rx)
                    (ram nil) (tape nil))
                 (:instance s260-the-reached-lookup-result-is-the-trained-rom-word-at-its-clamped-scalar
                    (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-same-service-state
                                      (:e equal) (:e consp) (:e car) (:e cdr)
                                      car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
