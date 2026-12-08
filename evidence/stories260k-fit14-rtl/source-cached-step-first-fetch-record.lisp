(in-package "SV")

(include-book "source-cached-step-second-fetch-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Check the first fetch at every source instruction. Operands and indices remain symbolic.

(defund s260-first-fetch-v2-condition-p (pc tx owner)
  (b* ((roles (cadr (nth pc *s260-mux-roles*)))
       (rows (s260-reference-read-port-rows pc 0 tx)))
    (and (alistp rows) (s260-observed-read-rows-p rows)
         (no-duplicatesp-equal (strip-cars rows))
         (subsetp-equal (strip-cars rows) roles)
         (equal (s260-transaction-effects tx 0 owner)
                (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))))))

(deftheory s260-first-fetch-site-reduction
  (union-theories
    '(s260-first-fetch-v2-condition-p s260-reference-read-port-rows
      s260-reference-local-read-rows s260-reference-cache-bank-read-rows
      s260-reference-tape-read-rows s260-reference-rom-fetch-rows
      s260-explicit-trained-weight-site-p s260-rotary-product-site-p s260-rotary-argument-position
      s260-direct-read-addresses s260-before-last-read s260-first-ordinary-read
      s260-observed-read-rows-p s260-observed-read-row-p s260-observed-read-bank-for-address
      s260-read-rows-at-each-role s260-effect-rows s260-transaction-effects
      s260-model-transaction-at-source-site s14-read-bank
      acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-reads
      alistp no-duplicatesp-equal strip-cars subsetp-equal member-equal assoc-equal
      binary-append nth last butlast take len eq eql endp atom nfix zp
      car-cons cdr-cons cons-equal
      (:e s260-address-instruction) (:e nth) (:e consp) (:e equal)
      (:e not) (:e car) (:e cdr) (:e cons) (:e binary-+) (:e binary--)
      (:e len) (:e nfix) (:e integerp) (:e zp))
    (theory 'minimal-theory)))

(defun s260-first-fetch-site-theorem-name (pc)
  (acl2::packn-pos (list 's260-first-fetch-v2-condition-at- pc) 's260-first-fetch-site-theorem-name))

(defun s260-first-fetch-site-proof-event (pc)
  `(defthmd ,(s260-first-fetch-site-theorem-name pc)
       (s260-first-fetch-v2-condition-p
         ,pc (s260-model-transaction-at-source-site ,pc i j k ell pos ram rom tape) owner)
       :hints (("Goal" :do-not '(preprocess)
                :in-theory (theory 's260-first-fetch-site-reduction)))))

(defun s260-first-fetch-site-proof-events (pcs)
  (if (endp pcs)
      nil
    (cons (s260-first-fetch-site-proof-event (car pcs))
          (s260-first-fetch-site-proof-events (cdr pcs)))))

(defun s260-first-fetch-site-theorem-names (pcs)
  (if (endp pcs)
      nil
    (cons (s260-first-fetch-site-theorem-name (car pcs))
          (s260-first-fetch-site-theorem-names (cdr pcs)))))

(defun s260-program-counters-below (n)
  (if (zp n)
      nil
    (cons (1- n) (s260-program-counters-below (1- n)))))

(defthmd s260-each-in-range-natural-is-a-program-counter-below-the-limit
  (implies (and (natp pc) (< pc (nfix n)))
           (member-equal pc (s260-program-counters-below n)))
  :hints (("Goal" :induct (s260-program-counters-below n)
           :in-theory (union-theories '(s260-program-counters-below member-equal nfix natp zp
                                        endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(make-event
  (cons 'progn (s260-first-fetch-site-proof-events (s260-program-counters-below 104))))

(make-event
  (let* ((pcs (s260-program-counters-below 104))
         (lemmas (s260-first-fetch-site-theorem-names pcs)))
    `(defthmd s260-first-fetch-v2-condition-at-any-program-site
       (implies (and (natp pc) (< pc 104))
                (s260-first-fetch-v2-condition-p
                  pc (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape) owner))
       :hints (("Goal" :do-not '(preprocess)
                :use ((:instance s260-each-in-range-natural-is-a-program-counter-below-the-limit (n 104)))
                :in-theory (union-theories '(,@lemmas member-equal
                                             (:e s260-program-counters-below) (:e nfix)
                                             (:e consp) (:e equal) endp atom car-cons cdr-cons)
                                           (theory 'minimal-theory)))))))

; Apply the checked operand order and multiplicities to the physical clock.

(defthmd s260-an-aligned-transaction-satisfies-the-first-fetch-v2-conditions
  (b* ((q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (s260-first-fetch-v2-condition-p pc tx owner)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-progress-domain-at-an-aligned-source-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 0))
                 (:instance s260-first-fetch-v2-condition-at-any-program-site
                   (pc (nth 2 (s260-saved-cursor prior fixed)))
                   (i (nth 4 (s260-saved-cursor prior fixed)))
                   (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed)))
                   (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor (:e bitp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-first-fetch-clock-satisfies-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 0)
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-fetch-clock-has-only-read-effects
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-an-aligned-transaction-satisfies-the-first-fetch-v2-conditions
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (owner (car ghost))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-running-register-limits-for-bank-strobes
                   (q (s260-saved-cursor
                        (s260-state-after-pins segment
                          (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                          (s260-source-configuration))
                        (s260-source-configuration))))
                 (:instance s260-the-instrumented-program-counter-is-the-saved-cursor
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx))
                 (:instance stories260k-rtl-read-only-observer-edge-matches-v2-with-complete-source-reads
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (pins (list 1 finish-rx))
                   (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (ref (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-first-fetch-v2-condition-p member-equal (:e member-equal)
                                        (:e equal) (:e s260-pin-word) (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
