(in-package "SV")

(include-book "source-cached-step-tape-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-cache-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-rotary-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Find the preceding fetch clock from a live cached instruction history.

(defthmd s260-cached-running-history-with-positive-age-is-nonempty
  (b* ((rom (s260-trained-tensors))
       (s (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (not (equal (acl2::tp-get :age s) 0)))
             (consp segment)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-exp-reference-after-an-empty-segment
                   (pins segment) (edge origin) (rom (s260-trained-tensors)) (s running)))
           :in-theory (union-theories '(s260-cached-ready-slot-entry s260-ready-slot-entry)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-nonempty-running-history-ends-in-a-released-pin
  (b* ((prefix (s260-exp-prefix-before-final-pin segment))
       (p (car (last segment))))
    (implies (and (consp segment) (natp origin)
                  (s260-reference-running-input-p segment origin rom running))
             (and (true-listp prefix)
                  (equal (append prefix (list (list 1 (cadr p)))) segment)
                  (bitp (cadr p)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix (pins segment))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix
                   (pins (s260-exp-prefix-before-final-pin segment)))
                 (:instance s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin (pins segment))
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a (s260-exp-prefix-before-final-pin segment)) (b (list (car (last segment))))
                   (edge origin) (s running))
                 (:instance s260-last-reference-running-pin-is-released-and-does-not-cancel
                   (p (car (last segment))) (edge (+ origin (len (s260-exp-prefix-before-final-pin segment))))
                   (s (s260-reference-after-pins (s260-exp-prefix-before-final-pin segment) origin rom running))))
           :in-theory (union-theories '(s260-reference-running-input-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-running-reference-prefix-may-discard-one-suffix
  (implies (and (natp origin) (true-listp a)
                (s260-reference-running-input-p (append a b) origin rom running))
           (s260-reference-running-input-p a origin rom running))
  :hints (("Goal" :use ((:instance s260-reference-running-input-splits-into-prefix-and-suffix
                         (edge origin) (s running)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-cached-positive-age-context-includes-its-previous-pin
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (s (s260-reference-after-pins segment origin rom running))
       (prefix (s260-exp-prefix-before-final-pin segment))
       (fetch-rx (cadr (car (last segment))))
       (p (list 1 fetch-rx))
       (prior (s260-state-after-pins prefix launched fixed))
       (prev (s260-reference-after-pins prefix origin rom running))
       (edge (+ origin (len prefix))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list (list 1 finish-rx))) origin rom running)
                  (not (equal (acl2::tp-get :age s) 0)))
             (and (true-listp prefix) (bitp fetch-rx)
                  (equal (append prefix (list p)) segment)
                  (s260-reference-running-input-p (append prefix (list p)) origin rom running)
                  (equal s (mv-nth 0 (acl2::tp-cycle p edge rom prev)))
                  (equal (s260-state-after-pins segment launched fixed)
                         (mv-nth 0 (s260-service-rise prior p fixed))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-cached-running-history-with-positive-age-is-nonempty
                 (:instance s260-running-reference-prefix-may-discard-one-suffix
                   (rom (s260-trained-tensors)) (a segment) (b (list (list 1 finish-rx))))
                 (:instance s260-a-nonempty-running-history-ends-in-a-released-pin
                   (rom (s260-trained-tensors)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix (s260-exp-prefix-before-final-pin segment)) (prior launched)
                   (fixed (s260-source-configuration)) (p (list 1 (cadr (car (last segment))))))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix (s260-exp-prefix-before-final-pin segment)) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (p (list 1 (cadr (car (last segment)))))))
           :in-theory (union-theories '(s260-same-service-state)
                                      (theory 'minimal-theory)))))

; Decode the trained weight port for an explicit operand.

(defun s260-explicit-weight-source-reads-checked-p (n)
  (if (zp n)
      t
    (let ((pc (1- n)))
      (and (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :weights)
                (s260-explicit-trained-weight-site-p pc))
           (s260-explicit-weight-source-reads-checked-p pc)))))

(defthmd s260-explicit-weight-reads-are-at-the-checked-product-sites
  (s260-explicit-weight-source-reads-checked-p 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-explicit-weight-source-reads-checked-p))
                                             (theory 'minimal-theory)))))

(defthmd s260-explicit-weight-source-read-check-applies-to-a-selected-pc
  (implies (and (s260-explicit-weight-source-reads-checked-p n) (natp pc) (< pc (nfix n)))
           (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :weights)
                (s260-explicit-trained-weight-site-p pc)))
  :hints (("Goal" :induct (s260-explicit-weight-source-reads-checked-p n)
           :in-theory (union-theories '(s260-explicit-weight-source-reads-checked-p natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-explicit-weight-source-reads-checked-p natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-weight-fetch-gate-is-the-explicit-or-indexed-reference-read
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (service (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-core-pin "weight_read" pre)
                    (if (or (and (equal age 0) (s260-explicit-trained-weight-site-p pc))
                            (and (equal age 1) (equal (car tx) :embed)))
                        1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-weight-enable-follows-the-running-site-and-age
                 s260-explicit-weight-reads-are-at-the-checked-product-sites
                 s260-aligned-transaction-has-the-current-source-operation
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-explicit-weight-source-read-check-applies-to-a-selected-pc
                   (n 104) (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model s14-b eq (:e nfix) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-valid-weight-key-decodes-to-itself
  (implies (s260-weight-key-p key)
           (equal (s260-address-from-pins :weights (s14-flat-address key)) key))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-weight-key-is-a-five-field-rom-address
                 (:instance s260-the-flat-weight-index-decodes-to-the-same-logical-address
                   (bank (cadr key)) (ell (caddr key)) (row (cadddr key)) (col (nth 4 key))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-aligned-explicit-weight-fetch-uses-the-reference-address-and-word
  (b* ((rom (s260-trained-tensors))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s)) (pair (nth 1 (cadr tx))) (key (car pair))
       (addr (s14-flat-address key))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-explicit-trained-weight-site-p pc))
             (and (natp addr) (< addr 260032)
                  (equal (s260-core-pin "weight_addr" pre) addr)
                  (equal (s260-address-from-pins :weights addr) key)
                  (equal (s260-model-at-bus-address :weights addr) (cadr pair)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-aligned-trained-transaction-addresses-the-weight-from-the-live-row-and-column
                   (rom (s260-trained-tensors)))
                 (:instance s260-selected-weight-address-comes-from-resolving-its-source-position
                   (rom (s260-trained-tensors)) (index 1))
                 (:instance s260-a-valid-weight-key-decodes-to-itself
                   (key (car (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) s))))))
                 (:instance s260-a-weight-key-has-the-checked-released-coefficient
                   (key (car (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
                 (:instance s260-all-rom-observer-addresses-select-the-model
                   (bank :weights)
                   (i (s14-flat-address (car (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
                 (:instance s260-the-running-weight-address-is-the-flat-index-of-the-reference-key
                   (rom (s260-trained-tensors))
                   (key (car (nth 1 (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
           :in-theory (union-theories '(eq car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-explicit-weight-rows-match-the-reference-when-there-is-no-embedding-read
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (pair (nth 1 (cadr tx))) (addr (s260-core-pin "weight_addr" pre))
       (en (s260-core-pin "weight_read" pre)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (not (and (equal age 1) (equal (car tx) :embed))))
             (equal (s260-observed-lane en :weights (s260-address-from-pins :weights addr)
                      (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
                    (and (equal age 0) (s260-explicit-trained-weight-site-p pc)
                         (list (list :weights (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-weight-fetch-gate-is-the-explicit-or-indexed-reference-read
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-aligned-explicit-weight-fetch-uses-the-reference-address-and-word
                   (fixed (s260-source-configuration)))
                 (:instance s260-weights-observed-rom-row (pins (list 1 rx))))
           :in-theory (union-theories '(s260-reference-rom-row s260-bit-pins-are-four-state
                                        (:e bitp) (:e 4vec-p) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Use the cold scratch invariant to justify the values captured by the fetch.

(defthmd s260-a-cached-step-launch-starts-with-no-scratch-definition-marks
  (implies (s260-cached-step-origin-p history launched running origin)
           (s260-cold-service-cursor running nil))
  :hints (("Goal" :in-theory (union-theories '(s260-cached-step-origin-p)
                                             (theory 'minimal-theory)))))

; Trace the token through the indexed embedding read.

(defun s260-embedding-site-check-p (n)
  (if (zp n)
      t
    (let ((pc (1- n)))
      (and (iff (equal (car (s260-address-instruction pc)) :embed) (equal pc 1))
           (s260-embedding-site-check-p pc)))))

(defthmd s260-only-checked-embedding-site-is-pc-one
  (s260-embedding-site-check-p 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-embedding-site-check-p))
                                             (theory 'minimal-theory)))))

(defthmd s260-embedding-site-check-covers-every-checked-pc
  (implies (and (s260-embedding-site-check-p n) (natp pc) (< pc (nfix n)))
           (iff (equal (car (s260-address-instruction pc)) :embed) (equal pc 1)))
  :hints (("Goal" :induct (s260-embedding-site-check-p n)
           :in-theory (union-theories '(s260-embedding-site-check-p natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-embedding-site-check-p natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-embedding-transaction-runs-at-pc-one
  (implies (s260-core-matches-running-model prior fixed s rom)
           (iff (equal (car (acl2::m5d-inflight rom s)) :embed)
                (equal (nth 2 (s260-saved-cursor prior fixed)) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-only-checked-embedding-site-is-pc-one
                 s260-aligned-transaction-has-the-current-source-operation
                 s260-progress-domain-at-an-aligned-source-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-embedding-site-check-covers-every-checked-pc
                   (n 104) (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '((:e nfix)) (theory 'minimal-theory)))))

(defthmd s260-the-fetch-precedes-the-matched-age-one-transaction
  (b* ((p (list 1 rx))
       ((mv next sample &) (s260-service-rise prior p fixed))
       ((mv model & &) (acl2::tp-cycle p edge rom s))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p sample) (not (s260-reference-cancel-p s))
                  (equal (acl2::tp-get :age model) 1))
             (and (equal (acl2::tp-get :age s) 0)
                  (equal (nth 2 (s260-saved-cursor next fixed)) (nth 2 q))
                  (equal (nth 4 (s260-saved-cursor next fixed)) (nth 4 q))
                  (equal (acl2::m5d-inflight rom model) (acl2::m5d-inflight rom s))
                  (s260-core-matches-running-model next fixed model rom))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-running-reference-reaches-age-one-only-from-age-zero
                 s260-synchronized-intake-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
           :in-theory (union-theories '(s260-core-matches-running-model
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-embedding-read-row-uses-the-token-latched-for-this-slot
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (q (s260-saved-cursor prior fixed)) (i (nth 4 q))
       (addr (s260-core-pin "weight_addr" pre))
       (tx (acl2::m5d-inflight rom s)) (pair (nth 2 (cadr tx))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (equal (acl2::tp-get :age s) 1)
                  (equal (car tx) :embed)
                  (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
                  (equal (s260-core-pin "token_operand" pre) token)
                  (equal tx (s260-embedding-transaction token i)))
             (equal (s260-observed-lane (s260-core-pin "weight_read" pre) :weights
                      (s260-address-from-pins :weights addr)
                      (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
                    (list (list :weights (car pair) (cadr pair))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-embedding-transaction-runs-at-pc-one
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-aligned-weight-fetch-gate-is-the-explicit-or-indexed-reference-read
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-copy-control-follows-the-matched-running-cursor
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-measured-embedding-coordinate-comes-from-the-cursor
                   (fixed (s260-source-configuration)))
                 (:instance s260-physical-embedding-address (fixed (s260-source-configuration)))
                 (:instance s260-embedding-rom-after-a-read (i (nth 4 (s260-saved-cursor prior (s260-source-configuration)))))
                 (:instance s260-embedding-address-tuple (i (nth 4 (s260-saved-cursor prior (s260-source-configuration)))))
                 (:instance s260-observed-embedding-word-widths (i (nth 4 (s260-saved-cursor prior (s260-source-configuration))))))
           :in-theory (union-theories '(s260-observed-lane s260-embedding-transaction s260-embedding-args
                                        s260-copy-pin-lists s260-run-nth-cons
                                        (:e bitp) (:e equal) (:e binary-+) (:e zp) (:e consp)
                                        nth car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-embedding-wait-keeps-the-reference-token-and-coordinate
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 fetch-rx))
       (prior (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running))
       ((mv next & &) (s260-service-rise prior p fixed))
       ((mv model & &) (acl2::tp-cycle p (+ origin (len prefix)) rom s))
       (tx (acl2::m5d-inflight rom model))
       (token (cadr (nth 0 (cadr tx))))
       (i (nth 4 (s260-saved-cursor next fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise next (list 1 wait-rx) fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx)
                  (s260-reference-running-input-p (append prefix (list p)) origin rom running)
                  (equal (acl2::tp-get :age model) 1) (equal (car tx) :embed))
             (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 i)
                  (equal (s260-core-pin "token_operand" pre) token)
                  (equal tx (s260-embedding-transaction token i)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx))
                 s260-a-cached-step-launch-starts-with-no-scratch-definition-marks
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-the-fetch-precedes-the-matched-age-one-transaction
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                   (edge (+ origin (len prefix))) (rx fetch-rx))
                 (:instance s260-aligned-embedding-transaction-runs-at-pc-one
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-live-embedding-uses-a-legal-trained-row
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (history (append history prefix)))
                 (:instance s260-a-cached-embedding-fetch-captures-the-reference-token
                   (initial launched) (s running) (fixed (s260-source-configuration))
                   (history (append history prefix)))
                 (:instance s260-captured-token-reaches-the-wait-sample
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration))))
                 (:instance s260-embedding-transaction-first-operand-is-the-token
                   (i (nth 4 (s260-saved-cursor
                               (s260-state-after-pins prefix launched (s260-source-configuration))
                               (s260-source-configuration))))
                   (token (acl2::tp-read '(:token)
                            (acl2::tp-get :ram (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                            (s260-trained-tensors)
                            (acl2::tp-get :tape (s260-reference-after-pins prefix origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape s260-same-service-state
                                        s260-zero-index-is-the-first-list-element)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-embedding-fetch-matches-its-reference-read
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s)) (pair (nth 2 (cadr tx)))
       (addr (s260-core-pin "weight_addr" pre)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 1) (equal (car tx) :embed))
             (equal (s260-observed-lane (s260-core-pin "weight_read" pre) :weights
                      (s260-address-from-pins :weights addr)
                      (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
                    (list (list :weights (car pair) (cadr pair))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-cached-positive-age-context-includes-its-previous-pin
                 (:instance s260-the-cached-embedding-wait-keeps-the-reference-token-and-coordinate
                   (prefix (s260-exp-prefix-before-final-pin segment))
                   (fetch-rx (cadr (car (last segment)))) (wait-rx finish-rx))
                 (:instance s260-an-aligned-embedding-read-row-uses-the-token-latched-for-this-slot
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (token (cadr (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))))
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-weight-read-row-matches-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (indexed (and (equal age 1) (equal (car tx) :embed)))
       (explicit (and (equal age 0) (s260-explicit-trained-weight-site-p pc)))
       (pair (nth (if indexed 2 1) (cadr tx)))
       (addr (s260-core-pin "weight_addr" pre)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (equal (s260-observed-lane (s260-core-pin "weight_read" pre) :weights
                      (s260-address-from-pins :weights addr)
                      (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
                    (and (or indexed explicit) (list (list :weights (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-embedding-fetch-matches-its-reference-read
                 (:instance s260-aligned-explicit-weight-rows-match-the-reference-when-there-is-no-embedding-read
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)

; Relate the measured lookup index to the reference scalar on clock two.

(defthmd s260-a-cached-age-one-lookup-uses-the-previous-fetch-to-select-a-legal-index
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix launched fixed))
       (s (s260-reference-after-pins prefix origin rom running))
       (fetch-pin (list 1 fetch-rx))
       (whole (append prefix (list fetch-pin)))
       ((mv next & &) (s260-service-rise prior fetch-pin fixed))
       ((mv model & &) (acl2::tp-cycle fetch-pin (+ origin (len prefix)) rom s))
       (sample (mv-nth 1 (s260-instrumented-rise next (list 1 wait-rx) fixed)))
       (tx (acl2::m5d-inflight rom model))
       (idx (s260-pin '("core" "exponential" . "index_i") sample)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp prefix) (bitp fetch-rx) (bitp wait-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (acl2::tp-get :age model) 1)
                  (equal (car tx) :lut))
             (and (natp idx) (<= idx 4096)
                  (equal idx (max 0 (min 4096 (cadr (nth 0 (cadr tx)))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment prefix) (finish-rx fetch-rx))
                 s260-a-cached-step-launch-starts-with-no-scratch-definition-marks
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                   (segment prefix) (finish-rx fetch-rx))
                 (:instance s260-matched-clock-before-an-age-one-lookup-was-the-fetch-site
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                   (edge (+ origin (len prefix))))
                 (:instance s260-synchronized-intake-clock
                   (prior (s260-state-after-pins prefix launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) running))
                   (edge (+ origin (len prefix))) (rx fetch-rx))
                 (:instance s260-a-cached-lookup-clamps-the-reference-scalar-on-clock-two
                   (initial launched) (s running) (fixed (s260-source-configuration))
                   (history (append history prefix))))
           :in-theory (set-difference-theories
                        (union-theories '(s260-last-position-agrees-with-tape (:e natp) (:e <))
                                        (theory 'minimal-theory))
                        '((:e acl2::force))))))

(defthmd s260-the-observed-age-one-cached-exponential-index-is-the-legal-reference-clamp
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (sample (mv-nth 1 (s260-instrumented-rise before p fixed)))
       (tx (acl2::m5d-inflight rom model))
       (idx (s260-pin '("core" "exponential" . "index_i") sample)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age model) 1) (equal (car tx) :lut))
             (and (natp idx) (<= idx 4096)
                  (equal idx (max 0 (min 4096 (cadr (nth 0 (cadr tx)))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cached-positive-age-context-includes-its-previous-pin
                 (:instance s260-a-cached-age-one-lookup-uses-the-previous-fetch-to-select-a-legal-index
                   (prefix (s260-exp-prefix-before-final-pin segment))
                   (fetch-rx (cadr (car (last segment)))) (wait-rx finish-rx)))
           :in-theory (set-difference-theories
                        (union-theories '((:e equal)) (theory 'minimal-theory))
                        '((:e acl2::force))))))

; Recover the exponential read row from the physical request and response.

(defthmd s260-a-logical-exp-transaction-ends-in-its-clamped-rom-pair
  (b* ((tx (acl2::tp-transaction (list (list :lut dst '(:a)) env) ram rom tape))
       (a (cadar (cadr tx)))
       (key (list :rom :exp 0 0 (max 0 (min 4096 a)))))
    (equal (car (last (cadr tx)))
           (list key (acl2::tp-read key nil rom nil))))
  :hints (("Goal" :use ((:instance s260-the-reference-exponential-read-only-depends-on-rom
                          (idx (max 0 (min 4096 (acl2::tp-read '(:a) ram rom tape))))))
           :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices)
                           (acl2::tp-read acl2::tp-value min max))
           :do-not-induct t)))

(defthmd s260-an-aligned-exp-transaction-ends-in-its-clamped-rom-pair
  (b* ((tx (acl2::m5d-inflight rom s))
       (key (list :rom :exp 0 0 (max 0 (min 4096 (cadar (cadr tx)))))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal (car tx) :lut))
             (equal (car (last (cadr tx)))
                    (list key (acl2::tp-read key nil rom nil)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-transaction-has-the-current-source-operation
                 s260-progress-domain-at-an-aligned-source-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-two-source-instructions-are-exponential-lookups
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-the-lookup-sites-have-one-reference-operand-a
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 1))
                 (:instance s260-a-logical-exp-transaction-ends-in-its-clamped-rom-pair
                   (dst (cadr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))))
                   (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed))
                          (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed))
                          (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor s260-model-transaction-at-source-site
                                        (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-exp-lookup-reports-the-reference-row-when-the-index-is-correct
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)) (pair (car (last (cadr tx))))
       (fetchp (and (equal (acl2::tp-get :age s) 1) (equal (car tx) :lut)))
       (idx (s260-pin '("core" "exponential" . "index_i") pre))
       (en (s260-pin '("core" "exponential" . "request_valid_i") pre)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (implies fetchp
                    (and (natp idx) (<= idx 4096) (equal idx (max 0 (min 4096 (cadar (cadr tx))))))))
             (equal (s260-observed-lane en :exp
                      (s260-address-from-pins :exp idx)
                      (s260-pin-word (s260-pin '("core" "exponential" . "value_o") post) 31 nil))
                    (and fetchp (list (list :exp (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-the-running-exponential-request-is-exactly-the-age-one-lookup
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-an-aligned-exp-transaction-ends-in-its-clamped-rom-pair
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-sampled-exponential-control-ports-are-the-three-pins
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
                 (:instance s260-exp-observed-rom-row (pins (list 1 rx))))
           :in-theory (union-theories '(s260-reference-rom-row s260-model-at-bus-address
                                        s260-address-from-pins s260-bit-pins-are-four-state
                                        (:e bitp) (:e 4vec-p) (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; Collect the exact ROM rows of the active reference transaction.

(defthm stories260k-rtl-every-cached-exponential-read-row-matches-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s)) (pair (car (last (cadr tx))))
       (fetchp (and (equal (acl2::tp-get :age s) 1) (equal (car tx) :lut)))
       (idx (s260-pin '("core" "exponential" . "index_i") pre))
       (en (s260-pin '("core" "exponential" . "request_valid_i") pre)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (equal (s260-observed-lane en :exp
                      (s260-address-from-pins :exp idx)
                      (s260-pin-word (s260-pin '("core" "exponential" . "value_o") post) 31 nil))
                    (and fetchp (list (list :exp (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-observed-age-one-cached-exponential-index-is-the-legal-reference-clamp
                 (:instance s260-aligned-exp-lookup-reports-the-reference-row-when-the-index-is-correct
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (set-difference-theories
                        (union-theories '(s260-zero-index-is-the-first-list-element)
                                        (theory 'minimal-theory))
                        '((:e acl2::force)))))
  :rule-classes nil)

(defund s260-reference-rom-fetch-rows (pc age tx)
  (b* ((op (car tx)) (args (cadr tx))
       (indexed-weight (and (equal age 1) (equal op :embed)))
       (explicit-weight (and (equal age 0) (s260-explicit-trained-weight-site-p pc)))
       (weight-pair (nth (if indexed-weight 2 1) args))
       (rotary-pair (nth (s260-rotary-argument-position pc) args))
       (exp-pair (car (last args))))
    (append (and (or indexed-weight explicit-weight)
                 (list (list :weights (car weight-pair) (cadr weight-pair))))
            (and (equal age 0) (s260-rotary-product-site-p pc)
                 (list (list :rotary (car rotary-pair) (cadr rotary-pair))))
            (and (equal age 1) (equal op :lut)
                 (list (list :exp (car exp-pair) (cadr exp-pair)))))))

(defthm stories260k-rtl-all-cached-rom-reads-match-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor before fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (equal (s260-rom-rows pre post)
                    (s260-reference-rom-fetch-rows pc (acl2::tp-get :age s)
                                                 (acl2::m5d-inflight rom s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-every-cached-weight-read-row-matches-the-reference
                 stories260k-rtl-every-cached-rotary-read-row-matches-the-reference
                 stories260k-rtl-every-cached-exponential-read-row-matches-the-reference)
           :in-theory (union-theories '(s260-rom-rows s260-reference-rom-fetch-rows)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Collect all observed reads in physical port order.

(defund s260-reference-read-port-rows (pc age tx)
  (append (s260-reference-local-read-rows *s14-model-banks* tx age)
          (s260-reference-cache-bank-read-rows :kc age tx)
          (s260-reference-cache-bank-read-rows :vc age tx)
          (s260-reference-tape-read-rows tx age)
          (s260-reference-rom-fetch-rows pc age tx)))

(defthmd s260-source-read-port-rows-group-the-two-halves-of-each-cache-bank
  (equal (s260-source-access-rows nil pre post)
         (append (s260-local-bank-rows *s14-model-banks* nil pre post)
                 (append (s260-kv-half-row :kc "kc_mem_bank" 0 nil pre post)
                         (s260-kv-half-row :kc "kc_mem_bank" 1 nil pre post))
                 (append (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                         (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post))
                 (s260-tape-row nil pre post)
                 (s260-rom-rows pre post)))
  :hints (("Goal" :in-theory (union-theories '(s260-source-access-rows acl2::associativity-of-append)
                                             (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pc (nth 2 (s260-saved-cursor before fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (equal (s260-source-access-rows nil pre post)
                    (s260-reference-read-port-rows pc (acl2::tp-get :age s) (acl2::m5d-inflight rom s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-every-cached-local-read-row-matches-the-reference
                   (banks *s14-model-banks*))
                 (:instance stories260k-rtl-all-cached-cache-bank-reads-match-the-reference (bank :kc))
                 (:instance stories260k-rtl-all-cached-cache-bank-reads-match-the-reference (bank :vc))
                 stories260k-rtl-every-cached-tape-read-row-matches-the-reference
                 stories260k-rtl-all-cached-rom-reads-match-the-reference
                 (:instance s260-source-read-port-rows-group-the-two-halves-of-each-cache-bank
                   (pre (mv-nth 1 (s260-instrumented-rise
                                     (s260-state-after-pins segment launched (s260-source-configuration))
                                     (list 1 finish-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise
                                      (s260-state-after-pins segment launched (s260-source-configuration))
                                      (list 1 finish-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-reference-read-port-rows (:e subsetp-equal) (:e member-equal)
                                        (:e s260-kv-memory-unit))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
