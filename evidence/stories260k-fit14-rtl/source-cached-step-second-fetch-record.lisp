(in-package "SV")

(include-book "source-cached-step-read-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-fetch-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A second fetch clock has either one indexed ROM read or no reads.

(defthmd s260-reference-local-read-rows-are-empty-after-clock-zero
  (implies (not (equal age 0))
           (equal (s260-reference-local-read-rows banks tx age) nil))
  :hints (("Goal" :induct (len banks)
           :in-theory (union-theories '(len s260-reference-local-read-rows endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-port-rows-at-age-one-are-only-indexed-rom-reads
  (equal (s260-reference-read-port-rows pc 1 tx)
         (b* ((op (car tx))
              (pair (if (equal op :embed)
                        (nth 2 (cadr tx))
                        (car (last (cadr tx))))))
           (and (member-eq op '(:embed :lut))
                (list (list (if (equal op :embed) :weights :exp) (car pair) (cadr pair))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-reference-local-read-rows-are-empty-after-clock-zero
                   (banks *s14-model-banks*) (age 1)))
           :in-theory (union-theories '(s260-reference-read-port-rows s260-reference-cache-bank-read-rows
                                        s260-reference-tape-read-rows s260-reference-rom-fetch-rows
                                        member-equal eq (:e not) (:e equal) (:e binary-append)
                                        binary-append endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-no-physical-read-rows-at-any-role-when-all-ports-are-idle
  (equal (s260-read-rows-at-each-role roles nil) nil)
  :hints (("Goal" :induct (len roles)
           :in-theory (union-theories '(len s260-read-rows-at-each-role assoc-equal endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-exponential-transaction-runs-at-a-lookup-site
  (implies (and (s260-core-matches-running-model prior fixed s rom)
                (equal (car (acl2::m5d-inflight rom s)) :lut))
           (member-equal (nth 2 (s260-saved-cursor prior fixed)) '(48 76)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-transaction-has-the-current-source-operation
                 s260-progress-domain-at-an-aligned-source-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-two-source-instructions-are-exponential-lookups
                   (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-the-indexed-fetch-roles-are-the-token-coordinate-and-rom-or-the-scalar-and-rom
  (and (equal (cadr (nth 1 *s260-mux-roles*)) '(:token :immediate :weights))
       (equal (cadr (nth 48 *s260-mux-roles*)) '(:a :exp))
       (equal (cadr (nth 76 *s260-mux-roles*)) '(:a :exp)))
  :hints (("Goal" :in-theory (union-theories '((:e nth) (:e cdr) (:e car))
                                             (theory 'minimal-theory)))))

(defthmd s260-a-cached-embedding-transaction-has-a-single-indexed-read-pair
  (b* ((rom (s260-trained-tensors))
       (p (list 1 finish-rx))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s)) (pair (nth 2 (cadr tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (car tx) :embed))
             (and (equal (last (cadr tx)) (list pair))
                  (s260-observed-read-row-p (list :weights (car pair) (cadr pair))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-fetch-has-its-original-history-and-measured-cursor
                 (:instance s260-aligned-embedding-transaction-runs-at-pc-one
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-live-embedding-uses-a-legal-trained-row
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (history (append history segment))))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape s260-embedding-transaction
                                        s260-embedding-args s260-embedding-address s260-observed-read-row-p
                                        s260-observed-read-bank-for-address s14-read-bank
                                        s260-run-nth-cons last nth atom endp eq member-equal
                                        (:e equal) (:e cons) (:e consp) (:e zp) (:e binary-+) (:e member-equal)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-logical-exp-transaction-has-a-single-indexed-read-pair
  (b* ((tx (acl2::tp-transaction (list (list :lut dst '(:a)) env) ram rom tape)))
    (equal (last (cadr tx)) (list (car (last (cadr tx))))))
  :hints (("Goal" :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices)
                                  (acl2::tp-read acl2::tp-value min max))
           :do-not-induct t)))

(defthmd s260-an-aligned-exp-transaction-has-a-single-indexed-read-pair
  (b* ((tx (acl2::m5d-inflight rom s)) (pair (car (last (cadr tx)))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal (car tx) :lut))
             (and (equal (last (cadr tx)) (list pair))
                  (s260-observed-read-row-p (list :exp (car pair) (cadr pair))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-an-aligned-exponential-transaction-runs-at-a-lookup-site
                 s260-an-aligned-exp-transaction-ends-in-its-clamped-rom-pair
                 (:instance s260-the-lookup-sites-have-one-reference-operand-a
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx 1))
                 (:instance s260-a-logical-exp-transaction-has-a-single-indexed-read-pair
                   (dst (cadr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))))
                   (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed))
                          (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed))
                          (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor s260-model-transaction-at-source-site
                                        s260-observed-read-row-p s260-observed-read-bank-for-address
                                        member-equal eq (:e bitp) (:e equal) (:e consp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-reference-age-one-port-row-satisfies-the-v2-read-conditions
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (pc (nth 2 (s260-saved-cursor before fixed)))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (rows (s260-reference-read-port-rows pc 1 tx)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (and (alistp rows) (s260-observed-read-rows-p rows)
                  (no-duplicatesp-equal (strip-cars rows))
                  (subsetp-equal (strip-cars rows) roles)
                  (equal (s260-transaction-effects tx 1 owner)
                         (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-a-cached-embedding-transaction-has-a-single-indexed-read-pair
                 s260-the-indexed-fetch-roles-are-the-token-coordinate-and-rom-or-the-scalar-and-rom
                 (:instance s260-reference-port-rows-at-age-one-are-only-indexed-rom-reads
                   (pc (nth 2 (s260-saved-cursor
                                  (s260-state-after-pins segment launched (s260-source-configuration))
                                  (s260-source-configuration))))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-aligned-embedding-transaction-runs-at-pc-one
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-exponential-transaction-runs-at-a-lookup-site
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-exp-transaction-has-a-single-indexed-read-pair
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-no-physical-read-rows-at-any-role-when-all-ports-are-idle
                                        s260-observed-read-rows-p s260-observed-read-row-p
                                        s260-read-rows-at-each-role s260-effect-rows s260-transaction-effects
                                        acl2::tp-reads acl2::tp-slot member-equal eq eql assoc-equal endp atom
                                        alistp no-duplicatesp-equal subsetp-equal strip-cars
                                        (:e member-equal) (:e consp) (:e cons) (:e equal) (:e zp)
                                        (:e binary-+) (:e nth) (:e car) (:e cdr)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-instrumented-program-counter-is-the-saved-cursor
  (b* ((p (list 1 rx))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed))))
    (implies (bitp rx)
             (equal (s260-core-pin "pc" pre) (nth 2 (s260-saved-cursor prior fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-running-pre-pins-identify-their-program-point
                 (:instance s260-same-command-contact (path '("core" . "pc")) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-pin (:e s260-original-name-p) (:e cons))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-second-fetch-clock-satisfies-v2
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
                  (equal (acl2::tp-get :age s) 1)
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-fetch-clock-has-only-read-effects
                 (:instance stories260k-rtl-the-cached-source-observer-reads-exactly-the-reference-port-rows
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-reference-age-one-port-row-satisfies-the-v2-read-conditions
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))))
                   (owner (car ghost)))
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
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal)
                                        (:e s260-pin-word) (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
