(in-package "SV")

(include-book "source-first-step-commit-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-tape-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Link the observer enable to the measured instruction's tape request.

(defthmd s260-tape-read-observer-enable-wire-is-checked
  (s260-projected-circuit-okp
    '(("tape_ram" . "CEB")) '(("core" . "tape_read")) '("gate") '("gate")
    (s260-instrumented-ports) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp)
                                              (:e s260-instrumented-ports))
                                             (theory 'minimal-theory)))))

(defthmd s260-source-tape-read-enable-reaches-the-observer
  (b* (((mv & pre &) (s260-instrumented-rise prior pins fixed)))
    (equal (s260-pin '("tape_ram" . "CEB") pre) (s260-core-pin "tape_read" pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-tape-read-observer-enable-wire-is-checked
                 (:instance s260-instrumented-combinational-ports
                   (outputs '(("tape_ram" . "CEB"))) (inputs '(("core" . "tape_read")))
                   (locals '("gate")) (exprs '("gate"))))
           :in-theory (e/d (s260-core-pin s260-pin s260-port-values pairlis$ svexlist-eval svex-apply
                            s260-string-wire-denotes svex-env-lookup)
                           (s260-instrumented-rise)))))

(defthmd s260-third-entry-of-appended-strobe-suffix
  (equal (nth (+ 2 (len xs)) (append xs ys)) (caddr ys))
  :hints (("Goal" :in-theory (enable acl2::nth-of-append nth) :do-not-induct t)))

(defthmd s260-the-third-special-bank-enable-follows-the-ordinary-bank-list
  (equal (nth (+ 2 (len (s260-access-bank-names banks)))
              (s260-real-bank-flags banks
                (append (s14-expected-bank-flags banks args dst readp writep) tail)))
         (caddr tail))
  :hints (("Goal" :use (s260-special-flag-suffix-is-preserved s260-ordinary-bank-flag-count
                        (:instance s260-third-entry-of-appended-strobe-suffix
                          (xs (s260-real-bank-flags banks (s14-expected-bank-flags banks args dst readp writep)))
                          (ys tail)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-third-special-enable-is-the-explicit-tape-fetch
  (equal (nth 43 (s260-instruction-bank-strobes ins age store))
         (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :tape))))
  :hints (("Goal" :use ((:instance s260-the-third-special-bank-enable-follows-the-ordinary-bank-list
                         (banks *s14-model-banks*) (args (cddr ins)) (dst (caadr ins))
                         (readp (equal age 0)) (writep (equal store 1))
                         (tail (list (s14-b (or (and (equal age 0) (s14-uses-bank (cddr ins) :weights))
                                                (and (equal age 1) (eq (car ins) :embed))))
                                     (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :rotary)))
                                     (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :tape)))
                                     (s14-b (and (equal age 1) (eq (car ins) :lut)))))))
           :in-theory (union-theories '(s260-instruction-bank-strobes s14-b eq eql
                          (:e s260-access-bank-names) (:e len) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-tape-read-pin-is-the-third-special-bank-enable
  (equal (nth 43 (s260-port-values (s260-access-outputs) pre))
         (s260-core-pin "tape_read" pre))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin nth))))

(defun s260-program-only-loads-tape-at-pc-zero-p (n)
  (if (zp n)
      t
    (and (iff (s14-uses-bank (cddr (s260-address-instruction (1- n))) :tape) (equal (1- n) 0))
         (s260-program-only-loads-tape-at-pc-zero-p (1- n)))))

(defthmd s260-one-tape-request-site-in-the-checked-prefix
  (implies (and (s260-program-only-loads-tape-at-pc-zero-p n) (natp pc) (< pc (nfix n)))
           (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :tape) (equal pc 0)))
  :hints (("Goal" :induct (s260-program-only-loads-tape-at-pc-zero-p n)
           :in-theory (union-theories '(s260-program-only-loads-tape-at-pc-zero-p natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-program-only-loads-tape-at-pc-zero-p natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-only-the-token-copy-site-reads-the-tape
  (implies (and (natp pc) (< pc 104))
           (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :tape) (equal pc 0)))
  :hints (("Goal" :use ((:instance s260-one-tape-request-site-in-the-checked-prefix (n 104)))
           :in-theory (union-theories '((:e s260-program-only-loads-tape-at-pc-zero-p) (:e nfix))
                                      (theory 'minimal-theory)))))

(defthmd s260-tape-read-observer-gate-follows-the-aligned-copy-site
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-pin '("tape_ram" . "CEB") pre)
                    (if (and (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0)) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-strobes-for-the-actual-program-counters
                 (:instance s260-measured-counters-identify-the-model-instruction (q (s260-saved-cursor prior fixed)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-the-token-copy-site-reads-the-tape (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-source-tape-read-enable-reaches-the-observer (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path '("core" . "tape_read")) (pins (list 1 rx)))
                 (:instance s260-tape-read-pin-is-the-third-special-bank-enable
                   (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                 (:instance s260-the-third-special-enable-is-the-explicit-tape-fetch
                   (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))
                   (age (nth 3 (s260-saved-cursor prior fixed)))
                   (store (if (equal (nth 3 (s260-saved-cursor prior fixed))
                                    (1- (acl2::tp-slot (car (s260-address-instruction
                                                              (nth 2 (s260-saved-cursor prior fixed)))))))
                              1 0))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-measured-strobes
                         s260-core-pin s14-b (:e s260-original-name-p) (:e equal)
                         cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; A permitted copy reads the pre-edge tape word at the current position.

(defthmd s260-disabled-tape-read-has-no-observer-row
  (implies (equal (s260-pin '("tape_ram" . "CEB") pre) 0)
           (equal (s260-tape-row nil pre post) nil))
  :hints (("Goal" :in-theory (enable s260-tape-row s260-observed-lane))))

(defthmd s260-an-aligned-tape-row-observes-the-reference-tape
  (b* ((fixed (s260-source-configuration))
       (pins (list 1 rx))
       ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (service (mv-nth 1 (s260-service-rise prior pins fixed)))
       (q (s260-saved-cursor prior fixed))
       (pos (nth 8 q))
       (word (nth pos (acl2::tp-get :tape s)))
       (fetchp (and (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (implies fetchp
                    (and (s260-last-position-agrees-with-tape prior fixed s)
                         (s260-known-tape-word-p pos prior s) (integerp word))))
             (equal (s260-tape-row nil pre post)
                    (if fetchp (list (list :tape (list :tape pos) word)) nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-tape-read-observer-gate-follows-the-aligned-copy-site
                   (fixed (s260-source-configuration)))
                 s260-a-permitted-running-copy-fetch-loads-the-current-word
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor prior (s260-source-configuration)))
                   (n (len (acl2::tp-get :tape s))))
                 (:instance s260-tape-read-record-on-a-rise
                   (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-disabled-tape-read-has-no-observer-row
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-core-matches-running-model
                         s260-last-position-agrees-with-tape (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-tape-fetch-row-equals-its-reference-word
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pins (list 1 fetch-rx))
       ((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (q (s260-saved-cursor prior fixed))
       (pos (nth 8 q))
       (word (nth pos (acl2::tp-get :tape s)))
       (fetchp (and (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list pins)) origin rom running))
             (and (equal (s260-tape-row nil pre post)
                         (if fetchp (list (list :tape (list :tape pos) word)) nil))
                  (implies fetchp
                    (equal (acl2::m5d-inflight rom s)
                           (list :copy (list (list (list :tape pos) word)) '(:token) word))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation
                   (finish-rx fetch-rx))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-an-aligned-tape-row-observes-the-reference-tape
                   (rx fetch-rx)
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 s260-the-token-copy-site-of-the-first-step-has-its-tape-operand)
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         unsigned-byte-p integer-range-p (:e expt) (:e integerp))
                                      (theory 'minimal-theory)))))

; Derive the same read row from the independent model transaction.

(defthmd s260-direct-addresses-select-the-tape-operand
  (iff (s260-first-ordinary-read :tape (strip-cars (acl2::tp-args args idx ram rom tape)))
       (s14-uses-bank args :tape))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories '(len s260-first-ordinary-read s14-uses-bank s14-read-bank
                         s260-destination-address-bank-survives-resolution acl2::tp-args strip-cars
                         atom eq endp acl2::tp-address (:e car) (:e cdr) (:e strip-cars) (:e consp)
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-transaction-tape-read-occurs-at-copy
  (b* ((q (s260-saved-cursor prior fixed))
       (tx (acl2::m5d-inflight rom s)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (iff (s260-first-ordinary-read :tape (s260-direct-read-addresses tx))
                  (equal (nth 2 q) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-the-token-copy-site-reads-the-tape (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-running-transaction-original-read-list
                   (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor
                         s260-site-explicit-arguments s260-direct-addresses-select-the-tape-operand (:e bitp))
                                      (theory 'minimal-theory)))))

(defund s260-reference-tape-read-rows (tx age)
  (let ((addr (s260-first-ordinary-read :tape (s260-direct-read-addresses tx))))
    (if (and (equal age 0) addr)
        (list (list :tape addr (cadr (assoc-equal addr (cadr tx)))))
      nil)))

(defthmd s260-reference-tape-row-for-copy
  (equal (s260-reference-tape-read-rows
           (list :copy (list (list (list :tape pos) word)) '(:token) word)
           age)
         (if (equal age 0) (list (list :tape (list :tape pos) word)) nil))
  :hints (("Goal" :in-theory (enable s260-reference-tape-read-rows s260-first-ordinary-read
                                     s260-direct-read-addresses assoc-equal strip-cars))))

(defthm stories260k-rtl-first-step-tape-observations-match-the-reference-transaction
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (prior (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (pins (list 1 fetch-rx))
       ((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp fetch-rx)
                  (s260-reference-running-input-p (append segment (list pins)) origin rom running))
             (equal (s260-tape-row nil pre post)
                    (s260-reference-tape-read-rows (acl2::m5d-inflight rom s)
                                                  (acl2::tp-get :age s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 fetch-rx)))))
                 (:instance s260-the-first-completion-edge-is-reached-with-matched-computation
                   (finish-rx fetch-rx))
                 (:instance s260-aligned-transaction-tape-read-occurs-at-copy
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 s260-first-step-tape-fetch-row-equals-its-reference-word
                 (:instance s260-reference-tape-row-for-copy
                   (age (acl2::tp-get :age
                          (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (pos (nth 8 (s260-saved-cursor
                                  (s260-state-after-pins segment launched (s260-source-configuration))
                                  (s260-source-configuration))))
                   (word (nth (nth 8 (s260-saved-cursor
                                       (s260-state-after-pins segment launched (s260-source-configuration))
                                       (s260-source-configuration)))
                              (acl2::tp-get :tape
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
           :in-theory (union-theories '(s260-reference-tape-read-rows (:e equal) (:e not) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
