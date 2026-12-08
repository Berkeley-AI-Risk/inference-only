(in-package "SV")

(include-book "source-reached-token-copy" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-embedding-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; PC one reads the token from its most recent defining write. The next
; edge uses that token and the running embedding coordinate to read the
; trained ROM. The captured signed coefficient supplies the issue edge.

(defthmd s260-pc-one-embedding-coordinate-is-six-bits
  (implies (acl2::m5d-live-coordinate-p 1 age i j k ell pos limit)
           (unsigned-byte-p 6 i))
  :hints (("Goal" :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
                                   acl2::m5d-pc-dim acl2::m5d-source-block acl2::m5d-local-blocks
                                   acl2::m5d-region-blocks acl2::m5d-source-region acl2::m5d-layout
                                   acl2::tp-position acl2::tp-block)
                                  (acl2::m5d-pc-slot acl2::tp-layers acl2::tp-head))
           :do-not-induct t)))

(defthmd s260-pc1-reference-token-fits-a-trained-embedding-row
  (b* ((rom (s260-trained-tensors)) (ref (s260-reference-after-pins pins edge rom (acl2::tp-reset))))
    (implies (and (s14-progress-domain q) (equal (nth 2 q) 1)
                  (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor q))
                  (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 q))))
             (unsigned-byte-p 9 (acl2::tp-read '(:token) (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-legal-registers-identify-live-coordinates s260-canonical-logical-cursor-in-a-running-state
                 (:instance acl2::m5d-original-reached-pc1-embedding-token-read-fits-unsigned9
                   (acl2::history pins) (acl2::edge edge) (acl2::age (nth 3 q))
                   (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q))
                   (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q))))
           :in-theory (union-theories '(s260-trained-tensors-are-the-original-trained-rom
                                       s260-reference-shadow-runs-the-same-pin-history (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-embedding-transaction-at-source-site
  (implies (unsigned-byte-p 6 i)
           (equal (s260-model-transaction-at-source-site 1 i j k ell pos ram (s260-trained-tensors) tape)
                  (s260-embedding-transaction
                    (acl2::tp-read '(:token) ram (s260-trained-tensors) tape) i)))
  :hints (("Goal" :in-theory (e/d (s260-embedding-transaction s260-embedding-args s260-embedding-address
                                   s260-embedding-rom-independent-of-mutable-ram
                                   s260-model-transaction-at-source-site s260-reference-index-env
                                   s260-address-instruction acl2::tp-transaction acl2::tp-args acl2::tp-address
                                   acl2::tp-index acl2::tp-indices)
                                  (acl2::tp-read acl2::tp-write s260-trained-tensors (:e s260-trained-tensors)
                                    s260-embedding-coefficient))
           :do-not-induct t)))

(defthmd s260-token-first-operand-is-the-captured-embedding-index
  (and (s260-stored-argument-position-p 1 0)
       (equal (car (s260-source-operand-template 1 0)) :token)
       (s260-stored-operand-bank-p :token) (s260-scalar-key-p :token)
       (equal (s260-stored-operand-width :token) 10)
       (equal (s260-stored-operand-pin :token sample) (s260-core-pin "token_operand" sample)))
  :hints (("Goal" :in-theory (enable s260-stored-argument-position-p s260-source-operand-template s260-stored-operand-pin
                                    s260-stored-operand-bank-p s260-stored-operand-width s260-address-instruction
                                    s260-scalar-key-p s260-scalar-width))))

(defthmd s260-a-nine-bit-token-is-its-own-embedding-operand-word
  (implies (unsigned-byte-p 9 token)
           (equal (loghead 10 token) token))
  :hints (("Goal" :use ((:instance s260-first-token-is-unsigned-in-register))
           :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd s260-embedding-transaction-first-operand-is-the-token
  (b* ((tx (s260-embedding-transaction token i)))
    (and (equal (car tx) :embed) (equal (caaadr tx) '(:token))
         (equal (cadar (cadr tx)) token)))
  :hints (("Goal" :in-theory (enable s260-embedding-transaction s260-embedding-args))))

(defthmd s260-measured-embedding-coordinate-comes-from-the-cursor
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (equal (s260-core-pin "ii" pre) (nth 4 (s260-saved-cursor prior fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx)))
                 (:instance s260-saved-cursor-identifies-index
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p)
                                       (:e s260-machine) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-matched-embedding-wait-loads-its-trained-coefficient
  (b* ((fixed (s260-source-configuration))
       (pins (list 1 rx))
       ((mv next pre &) (s260-instrumented-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed))
       (q (s260-saved-cursor prior fixed))
       (token (s260-core-pin "token_operand" pre))
       (i (nth 4 q)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (nth 2 q) 1) (equal (acl2::tp-get :age s) 1)
                  (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
             (equal (nth 3 (s260-embed-registers next fixed))
                    (loghead 10 (s260-embedding-coefficient token i)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-copy-control-follows-the-matched-running-cursor (fixed (s260-source-configuration)))
                 (:instance s260-embedding-gates-and-registers (age 1) (fixed (s260-source-configuration)))
                 (:instance s260-embed-register-fields (fixed (s260-source-configuration)))
                 (:instance s260-measured-embedding-coordinate-comes-from-the-cursor (fixed (s260-source-configuration)))
                 (:instance s260-copy-pin-lists
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
                 (:instance s260-embedding-rom-after-a-read
                   (i (nth 4 (s260-saved-cursor prior (s260-source-configuration))))
                   (token (s260-core-pin "token_operand"
                          (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))))
           :in-theory (union-theories '(cons-equal (:e unsigned-byte-p) eql (:e eql)
                                       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-captured-token-reaches-the-wait-sample
  (b* ((fixed (s260-source-configuration))
       ((mv n & post) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & pre &) (s260-instrumented-rise n (list 1 wait-rx) fixed)))
    (equal (s260-core-pin "token_operand" pre) (s260-core-pin "token_operand" post)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-stored-operand-register-carries-between-samples
                   (pins (list 1 fetch-rx)) (bank :token) (fixed (s260-source-configuration)))
                 (:instance s260-stored-operand-register-carries-between-samples
                   (pins (list 1 wait-rx)) (bank :token) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))))
                 (:instance s260-token-first-operand-is-the-captured-embedding-index
                   (sample (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))))
                 (:instance s260-token-first-operand-is-the-captured-embedding-index
                   (sample (mv-nth 1 (s260-instrumented-rise
                            (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-same-service-state (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-embedding-weight-carries-from-the-wait-edge-to-the-issue-sample
  (b* ((fixed (s260-source-configuration))
       ((mv n & post) (s260-instrumented-rise prior (list 1 wait-rx) fixed))
       ((mv & pre &) (s260-instrumented-rise n (list 1 issue-rx) fixed)))
    (equal (s260-core-pin "weight_q" pre) (s260-core-pin "weight_q" post)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-embed-register-fields (rx wait-rx) (fixed (s260-source-configuration)))
                 (:instance s260-embed-register-fields (rx issue-rx) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 wait-rx) (s260-source-configuration))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-known-embedding-token-and-coordinate-deliver-the-weight-to-issue
  (b* ((fixed (s260-source-configuration))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       ((mv s1 & fetched) (s260-instrumented-rise prior p0 fixed))
       ((mv & pre0 &) (s260-service-rise prior p0 fixed))
       ((mv s2 & &) (s260-instrumented-rise s1 p1 fixed))
       ((mv & pre1 &) (s260-service-rise s1 p1 fixed))
       ((mv & issue &) (s260-instrumented-rise s2 p2 fixed))
       (i (nth 4 (s260-saved-cursor prior fixed))))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0)
                  (equal (nth 2 (s260-saved-cursor prior fixed)) 1)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p s))
                  (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
                  (equal (s260-core-pin "token_operand" fetched) token))
             (equal (s260-core-pin "weight_q" issue) (loghead 10 (s260-embedding-coefficient token i)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (fixed (s260-source-configuration)))
                 (:instance s260-synchronized-intake-clock (fixed (s260-source-configuration)) (rx fetch-rx))
                 s260-captured-token-reaches-the-wait-sample
                 (:instance s260-matched-embedding-wait-loads-its-trained-coefficient
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))) (rx wait-rx))
                 (:instance s260-embed-register-fields (rx issue-rx) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise
                            (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-same-service-state (:e natp) (:e <) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-reached-embedding-reference-selects-a-legal-trained-row
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (q (s260-saved-cursor ending fixed)) (i (nth 4 q))
       (token (acl2::tp-read '(:token) (acl2::tp-get :ram model) rom (acl2::tp-get :tape model))))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
           (equal (nth 2 q) 1))
      (and (s260-core-matches-running-model ending fixed model rom)
           (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
           (equal (acl2::m5d-inflight rom model) (s260-embedding-transaction token i)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-last-position-agrees-at-first-launch (rom (s260-trained-tensors)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                 (:instance s260-pc-one-embedding-coordinate-is-six-bits
                   (age (nth 3 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (i (nth 4 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (j (nth 5 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (k (nth 6 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                   (ell (nth 7 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (pos (nth 8 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (limit (nth 9 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
                 (:instance s260-pc1-reference-token-fits-a-trained-embedding-row
                   (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (edge 1) (pins (append history (cons (list 1 rx) segment))))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
                 (:instance s260-reference-embedding-transaction-at-source-site
                   (i (nth 4 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (j (nth 5 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (k (nth 6 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (ell (nth 7 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))
                   (pos (nth 8 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (ram (acl2::tp-get :ram (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                       s260-site-transaction-for-cursor s260-reference-after-the-launch-and-running-segment
                                       (:e bitp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reached-embedding-captures-the-reference-token-on-its-fetch-edge
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (q (s260-saved-cursor ending fixed))
       (token (acl2::tp-read '(:token) (acl2::tp-get :ram model) rom (acl2::tp-get :tape model)))
       ((mv & pre &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       ((mv & & post) (s260-instrumented-rise ending (list 1 fetch-rx) fixed)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
           (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
           (equal (nth 2 q) 1) (equal (acl2::tp-get :age model) 0)
           (bitp fetch-rx) (s260-compute-edge-permitted-p pre))
      (equal (s260-core-pin "token_operand" post) token)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-reached-embedding-reference-selects-a-legal-trained-row
                 (:instance s260-token-first-operand-is-the-captured-embedding-index (sample (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration)))))
                 (:instance s260-embedding-transaction-first-operand-is-the-token (i (nth 4 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
                 (:instance s260-a-nine-bit-token-is-its-own-embedding-operand-word (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
                 (:instance s260-reached-stored-argument-has-a-defining-write-and-its-fetched-bits (index 0))
                 (:instance s260-correct-retirements-exclude-a-mismatching-last-store
                   (addr '(:token)) (scalar t) (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
           :in-theory (union-theories '(s260-most-recent-operand-store (:e s260-scalar-width)
                                       nth (:e nth) (:e zp) (:e eql) (:e consp) (:e car) (:e cdr) (:e posp) (:e <)
                                       (:e equal) (:e binary-+) car-cons cdr-cons eq eql)
                                      (theory 'minimal-theory)))))

(defthmd s260-trained-weight-word-denotes-the-embedding-fast-operand
  (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i))
           (s260-fast-source-operands-match
             (s260-embedding-transaction token i) a b c d
             (loghead 10 (s260-embedding-coefficient token i)) exp))
  :hints (("Goal" :use (s260-embedding-rom-word)
           :in-theory (e/d (s260-fast-source-operands-match s260-embedding-transaction s260-embedding-args)
                            (s260-embedding-coefficient))
           :do-not-induct t)))

(defthmd s260-a-trained-embedding-weight-supplies-the-fast-issue-sample
  (b* ((fixed (s260-source-configuration))
       (pins (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail))
       ((mv s1 & &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 & &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       ((mv & sample &) (s260-instrumented-rise s2 (list 1 issue-rx) fixed)))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
                  (equal (s260-core-pin "weight_q" sample)
                         (loghead 10 (s260-embedding-coefficient token i))))
             (s260-fast-third-clock-p pins prior fixed (s260-embedding-transaction token i))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-embedding-transaction-first-operand-is-the-token
                 (:instance s260-trained-weight-word-denotes-the-embedding-fast-operand
                   (a (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))
                       (list 1 issue-rx) (s260-source-configuration)))))
                   (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))
                       (list 1 issue-rx) (s260-source-configuration)))))
                   (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))
                       (list 1 issue-rx) (s260-source-configuration)))))
                   (d (s260-core-pin "arg3" (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))
                       (list 1 issue-rx) (s260-source-configuration)))))
                   (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise
                       (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))
                       (list 1 issue-rx) (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-same-service-state s260-fast-third-clock-p s260-short-issue-status-p
                                       atom eq (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reached-embedding-supplies-the-trained-weight-at-issue
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (q (s260-saved-cursor ending fixed))
       (edge (+ (len segment) (1+ owner)))
       (tx (acl2::m5d-inflight rom model))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
           (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
           (equal (nth 2 q) 1) (equal (acl2::tp-get :age model) 0)
           (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed)
           (s260-model-without-cancel slot edge rom model))
      (s260-fast-third-clock-p slot ending fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-reached-embedding-reference-selects-a-legal-trained-row
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 s260-a-reached-embedding-captures-the-reference-token-on-its-fetch-edge
                 (:instance s260-known-embedding-token-and-coordinate-deliver-the-weight-to-issue
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
                 (:instance s260-a-trained-embedding-weight-supplies-the-fast-issue-sample
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))) (i (nth 4 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))

(defthmd s260-each-prefix-of-a-reached-embedding-has-the-trained-issue-input
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (equal pc 1)) (s260-fast-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-a-reached-embedding-supplies-the-trained-weight-at-issue (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-reached-embedding-retires-the-trained-coefficient-at-every-first-step-position
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (equal pc 1)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
         (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-each-prefix-of-a-reached-embedding-has-the-trained-issue-input
   s260-the-reached-embedding-reference-selects-a-legal-trained-row
   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
     (pins slot) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history)))))))
   :in-theory (union-theories '(s260-embedding-transaction (:e s260-fast-op-p) (:e cons) (:e car) (:e equal) car-cons) (theory 'minimal-theory)))) :rule-classes nil)
