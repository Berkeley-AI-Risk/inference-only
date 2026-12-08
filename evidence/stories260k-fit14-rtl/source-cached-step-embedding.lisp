(in-package "SV")

(include-book "source-cached-step-local-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-embedding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover the exact tape token from its defining store in this STEP.

(defthmd s260-an-aligned-live-embedding-uses-a-legal-trained-row
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (i (nth 4 q))
       (token (acl2::tp-read '(:token) (acl2::tp-get :ram model) rom (acl2::tp-get :tape model))))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (nth 2 q) 1))
             (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
                  (equal (acl2::m5d-inflight rom model) (s260-embedding-transaction token i)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
                 (:instance s260-pc-one-embedding-coordinate-is-six-bits
                   (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
                   (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
                   (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (limit (nth 9 (s260-saved-cursor prior fixed))))
                 (:instance s260-pc1-reference-token-fits-a-trained-embedding-row
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-reference-embedding-transaction-at-source-site
                   (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (ram (acl2::tp-get :ram (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))
                   (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                        s260-site-transaction-for-cursor (:e bitp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-embedding-fetch-captures-the-reference-token
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (q (s260-saved-cursor prior fixed))
       (token (acl2::tp-read '(:token) (acl2::tp-get :ram model) rom (acl2::tp-get :tape model)))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 fetch-rx) fixed)))
       (post (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) fixed))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (equal (nth 2 q) 1)
                  (bitp fetch-rx) (s260-compute-edge-permitted-p pre))
             (equal (s260-core-pin "token_operand" post) token)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-an-aligned-live-embedding-uses-a-legal-trained-row
                   (prior (s260-state-after-pins prefix initial fixed)))
                 (:instance s260-token-first-operand-is-the-captured-embedding-index
                   (sample (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins prefix initial fixed)
                                                            (list 1 fetch-rx) fixed))))
                 (:instance s260-embedding-transaction-first-operand-is-the-token
                   (i (nth 4 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (token (acl2::tp-read '(:token)
                           (acl2::tp-get :ram (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                           (s260-trained-tensors)
                           (acl2::tp-get :tape (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))
                 (:instance s260-named-or-scratch-argument-of-the-current-instruction-identifies-the-reference-pair
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)) (index 0))
                 (:instance s260-a-matched-cold-safe-prefix-supplies-the-latest-stored-operand
                   (rom (s260-trained-tensors)) (rx fetch-rx)
                   (pair (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                       (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))))
           :in-theory (union-theories '(s260-zero-index-is-the-first-list-element
                                        s260-a-nine-bit-token-is-its-own-embedding-operand-word)
                                      (theory 'minimal-theory)))))

; The token and coordinate address the trained embedding ROM.

(defthmd s260-the-released-triple-supplies-the-cached-embedding-coefficient
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (equal pc 1)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-fast-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-embedding-fetch-captures-the-reference-token
                   (fixed (s260-source-configuration)))
                 (:instance s260-an-aligned-live-embedding-uses-a-legal-trained-row
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (edge (+ origin (len prefix))))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (edge (+ origin (len prefix))))
                 (:instance s260-known-embedding-token-and-coordinate-deliver-the-weight-to-issue
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors))
                   (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                           (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))
                 (:instance s260-a-trained-embedding-weight-supplies-the-fast-issue-sample
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (i (nth 4 (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration)) (s260-source-configuration))))
                   (token (acl2::tp-read '(:token) (acl2::tp-get :ram (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                           (s260-trained-tensors) (acl2::tp-get :tape (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))))
           :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))

(defthmd s260-a-cached-embedding-prefix-supplies-its-third-clock-coefficient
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
                  (equal pc 1)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-fast-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance s260-the-released-triple-supplies-the-cached-embedding-coefficient
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-embedding-slot-retires-the-trained-coefficient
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
                  (equal pc 1)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-embedding-prefix-supplies-its-third-clock-coefficient
                 (:instance s260-an-aligned-live-embedding-uses-a-legal-trained-row
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))) (pins slot)))
           :in-theory (union-theories '(s260-embedding-transaction (:e s260-fast-op-p) (:e car) (:e equal) car-cons) (theory 'minimal-theory))))
  :rule-classes nil)
